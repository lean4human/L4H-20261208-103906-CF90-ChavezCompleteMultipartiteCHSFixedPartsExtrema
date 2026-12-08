# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chávez et al. Problem 3 on CHS norm extrema of complete multipartite graphs with a fixed part count

## Original statement

    For a complete $r$-partite graph $G$ with adjacency eigenvalues $\lambda_1,\ldots,\lambda_n$ counted with multiplicity, its complete homogeneous symmetric (CHS) norm is
    
    $$
    \|G\|_{2m}=h_{2m}(\lambda_1,\ldots,\lambda_n)^{1/(2m)},
    $$
    
    where $h_{2m}$ is the complete homogeneous symmetric polynomial of degree $2m$. For fixed $n,r,m$, let $G_{\min}$ have one part of size $n-r+1$ and $r-1$ singleton parts. Let $G_{\max}$ have $s$ parts of size $q+1$ and $r-s$ parts of size $q$, where $q=\lfloor n/r\rfloor$ and $s=n\bmod r$.
    
    Is it true that for every admissible $G$,
    
    $$
    \|G_{\min}\|_{2m}\le \|G\|_{2m}\le \|G_{\max}\|_{2m},
    $$
    
    with equality in each bound exactly when the multiset of part sizes agrees with that of the corresponding endpoint? Both endpoint graphs must belong to the family.

## Source or original work

    Ángel Chávez, Sarah Fullerton, Sam LaFortune, Keyron Linarez, Nethmin Liyanage, Justin Son and Tyler Ting. Extremal polynomial norms of graphs. arXiv:2311.04689v3 (29 June 2026). Section 8, Problem 3 (p. 15) asks for CHS extrema in graph families including complete multipartite graphs. Section 1.1 (p. 2) defines the graph norm. This entry specifies the complete multipartite branch with the part count fixed. When the part count can vary, the connected case has the star and the complete graph as its endpoints. Including the one-part edgeless graph gives it the overall minimum.

## Definitions and assumptions

    The vertex count $n$, part count $r$ and degree parameter $m$ are integers with $2\le r\le n$ and $m\ge 1$. The part sizes $a_1,\ldots,a_r$ are positive integers with $\sum_{i=1}^{r} a_i=n$. Two vertices are adjacent exactly when they lie in different parts.
