import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

abbrev MultipartiteVertex {r : ℕ} (a : Fin r → ℕ) := Σ i : Fin r, Fin (a i)

def multipartiteAdjacency {r : ℕ} (a : Fin r → ℕ) :
    Matrix (MultipartiteVertex a) (MultipartiteVertex a) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then 0 else 1

private theorem multipartiteAdjacency_isHermitian {r : ℕ} (a : Fin r → ℕ) :
    (multipartiteAdjacency a).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro x y
  simp [multipartiteAdjacency, eq_comm]

noncomputable def multipartiteChsNorm {r : ℕ} (a : Fin r → ℕ) (d : ℕ) : ℝ :=
  (MvPolynomial.eval (multipartiteAdjacency_isHermitian a).eigenvalues
    (MvPolynomial.hsymm (MultipartiteVertex a) ℝ d)) ^ ((1 : ℝ) / d)

def multipartiteConcentrated (r n : ℕ) : Fin r → ℕ :=
  fun i => if (i : ℕ) = 0 then n - r + 1 else 1

def multipartiteBalanced (r n : ℕ) : Fin r → ℕ :=
  fun i => n / r + if (i : ℕ) < n % r then 1 else 0

def multipartiteAdmissible {r : ℕ} (n : ℕ) (a : Fin r → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∑ i, a i = n

def multipartiteSameParts {r : ℕ} (a b : Fin r → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), a = b ∘ σ

def wishpool_target_prop : Prop :=
  ∀ (r n m : ℕ), 2 ≤ r → r ≤ n → 1 ≤ m →
    let c := multipartiteConcentrated r n
    let b := multipartiteBalanced r n
    multipartiteAdmissible n c ∧ multipartiteAdmissible n b ∧
      ∀ a : Fin r → ℕ, multipartiteAdmissible n a →
        (multipartiteChsNorm c (2 * m) ≤ multipartiteChsNorm a (2 * m) ∧
          (multipartiteChsNorm a (2 * m) = multipartiteChsNorm c (2 * m) ↔
            multipartiteSameParts a c)) ∧
        (multipartiteChsNorm a (2 * m) ≤ multipartiteChsNorm b (2 * m) ∧
          (multipartiteChsNorm a (2 * m) = multipartiteChsNorm b (2 * m) ↔
            multipartiteSameParts a b))
