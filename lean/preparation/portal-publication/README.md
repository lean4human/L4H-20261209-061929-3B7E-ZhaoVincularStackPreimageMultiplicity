# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting outputs with 2^(n−3) preimages in Zhao’s 1-23 stack (Conjecture 5.2)

## Original statement

    Does the following equality hold for every integer $n\ge 3$?
    
    $$
    \left|\left\{\pi\in S_n :
      \left|\mathrm{SC}_{1\underline{23}}^{-1}(\pi)\right|=2^{n-3}
    \right\}\right|=2n-2.
    $$

## Source or original work

    William Zhao posed this count in the second sentence of Conjecture 5.2 in Stack-sorting with Stacks Avoiding Vincular Patterns, arXiv:2410.17057v1, Section 5, printed page 20.

## Definitions and assumptions

    Write $S_n$ for the permutations of $\{1,\ldots,n\}$ in one-line notation. In a word $w$, the pattern $1\underline{23}$ occurs if there are positions $i<j<j+1$ with $w_i<w_j<w_{j+1}$. The underline requires the last two positions to be adjacent. The gap from the first position is arbitrary.
    
    The map $\mathrm{SC}_{1\underline{23}}$ starts with an empty stack and reads an input in $S_n$ from left to right. It pushes the next entry if the resulting stack word, read from top to bottom, avoids $1\underline{23}$. Otherwise it pops the stack top to the output and retries the same input entry. When the input ends, it pops the remaining entries to the output. For each $\pi\in S_n$, $\mathrm{SC}_{1\underline{23}}^{-1}(\pi)$ is the set of inputs in $S_n$ mapped to $\pi$.
