# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Manju–Sharma Conjecture 4.1 on the determinant of the cyclotomic coefficient matrix for conductors 2ʳp

## Original statement

    For the coefficient matrix $A$ defined below, Manju and Sharma conjecture that
    $$
    |\det A| =
    \begin{cases}
    2^{2^{e_1}(p-1)} & \text{if } 1\le e_1\le r-1 \text{ and } e_2\ge 1,\\
    p^{2^{r-1}} & \text{if } e_1\ge r \text{ and } e_2=0,\\
    1 & \text{otherwise}.
    \end{cases}
    $$
    The original conjecture gives each value up to sign, since reordering the rows can change the sign of the determinant.

## Source or original work

    Praveen Manju and Rajendra Kumar Sharma, Twisted Derivations in Algebraic Number Fields, arXiv:2412.03507v2 (9 April 2026), p. 12, §4.1, Conjecture 4.1.

## Definitions and assumptions

    Let $r\ge 1$ be an integer, let $p$ be an odd prime, and put $n=2^r p$. Let $\zeta$ be a primitive $n$-th root of unity, $K=\mathbb Q(\zeta)$, and $\mathcal O_K=\mathbb Z[\zeta]$ its ring of integers. Write $N=\varphi(n)=2^{r-1}(p-1)$ and use the ordered integral basis $(1,\zeta,\ldots,\zeta^{N-1})$.
    
    Take distinct $\mathbb Z$-algebra endomorphisms $\sigma,\tau$ of $\mathcal O_K$ with $\sigma(\zeta)=\zeta^u$ and $\tau(\zeta)=\zeta^v$, where $0<u<v<n$ and $\gcd(u,n)=\gcd(v,n)=1$. Write $v-u=2^{e_1}p^{e_2}m$, with nonnegative integers $e_1,e_2$, a positive integer $m$, and $2\nmid m$ and $p\nmid m$.
    
    Let $A=(a_{ij})_{0\le i,j<N}$ be the matrix of multiplication by $\tau(\zeta)-\sigma(\zeta)$ on $\mathcal O_K$ in that basis. For every $\beta=\sum_{j=0}^{N-1}b_j\zeta^j$ with $b_j\in\mathbb Z$, its coordinates satisfy
    $$
    \beta(\tau(\zeta)-\sigma(\zeta))=\sum_{i=0}^{N-1}\left(\sum_{j=0}^{N-1}a_{ij}b_j\right)\zeta^i.
    $$
