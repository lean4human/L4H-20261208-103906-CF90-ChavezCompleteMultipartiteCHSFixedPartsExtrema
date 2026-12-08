-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Combinatorics.Graph.MultipartiteCHS.Result

open scoped BigOperators
open D5.S3.Combinatorics.Graph.MultipartiteCHS.Defs
open D5.S3.Combinatorics.Graph.MultipartiteCHS.Recurrence
open D5.S3.Combinatorics.Graph.MultipartiteCHS.Spectral

private theorem multipartiteChsNorm_eq {r : ℕ} (a : Fin r → ℕ) (d : ℕ) :
    multipartiteChsNorm a d = chsNorm a d := rfl

private theorem multipartiteChsNorm_sameParts {r : ℕ} {a b : Fin r → ℕ}
    (h : multipartiteSameParts a b) (d : ℕ) :
    multipartiteChsNorm a d = multipartiteChsNorm b d := by
  obtain ⟨σ, rfl⟩ := h
  have hmultiset (a : Fin r → ℕ) (j : ℕ) :
      esymmParts a j = ((Finset.univ : Finset (Fin r)).val.map a).esymm j :=
    (Finset.esymm_map_val a Finset.univ j).symm
  have hesymm (j : ℕ) : esymmParts (b ∘ σ) j = esymmParts b j := by
    simp only [hmultiset]
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  have hrec (k : ℕ) : recH (b ∘ σ) k = recH b k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k = 0
      · simp [hk, recH_zero]
      rw [recH_eq (b ∘ σ) (d := k) (by omega), recH_eq b (d := k) (by omega)]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [hesymm, ih (k - j) (by omega)]
  simp only [multipartiteChsNorm_eq, chsNorm, chs_eq_recH, hrec]

private theorem multipartiteConcentrated_admissible {r n : ℕ}
    (hr : 0 < r) (hrn : r ≤ n) : multipartiteAdmissible n (multipartiteConcentrated r n) := by
  constructor
  · intro i
    simp only [multipartiteConcentrated]
    split_ifs <;> omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    rw [Fin.sum_univ_succ]
    simp [multipartiteConcentrated]
    omega

private theorem multipartiteBalanced_admissible {r n : ℕ}
    (hr : 0 < r) (hrn : r ≤ n) : multipartiteAdmissible n (multipartiteBalanced r n) := by
  constructor
  · intro i
    have hdiv : 1 ≤ n / r :=
      (Nat.le_div_iff_mul_le hr).2 (by simpa using hrn)
    simp only [multipartiteBalanced]
    omega
  · simp only [multipartiteBalanced, Finset.sum_add_distrib]
    rw [← Finset.card_filter, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.mod_lt n hr).le]
    simpa [Nat.mul_comm] using Nat.div_add_mod n r

theorem wishpool_solution : wishpool_target_prop := by
  intro r n m hr hrn hm
  dsimp only
  refine ⟨multipartiteConcentrated_admissible (by omega) hrn,
    multipartiteBalanced_admissible (by omega) hrn, ?_⟩
  intro a ha
  have h := D5.S3.Combinatorics.Graph.MultipartiteCHS.Result.result r n m hr hrn hm a ha.1 ha.2
  change (chsNorm (minParts r n) (2 * m) ≤ chsNorm a (2 * m) ∧
      (chsNorm a (2 * m) = chsNorm (minParts r n) (2 * m) ↔
        multipartiteSameParts a (multipartiteConcentrated r n))) ∧
    (chsNorm a (2 * m) ≤ chsNorm (balancedParts r n) (2 * m) ∧
      (chsNorm a (2 * m) = chsNorm (balancedParts r n) (2 * m) ↔
        multipartiteSameParts a (multipartiteBalanced r n)))
  exact ⟨⟨h.1.1, ⟨h.1.2, fun hp => multipartiteChsNorm_sameParts hp _⟩⟩,
    ⟨h.2.1, ⟨h.2.2, fun hp => multipartiteChsNorm_sameParts hp _⟩⟩⟩
