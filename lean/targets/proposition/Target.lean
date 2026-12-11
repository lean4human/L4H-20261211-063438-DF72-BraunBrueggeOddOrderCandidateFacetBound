import Mathlib

def wishpool_target_prop : Prop :=
  let facetSum : ℕ → ℕ → ℕ → ℕ := fun a b c =>
    Finset.sum (Finset.range (c + 1)) (fun j =>
      Nat.choose c j * Nat.choose b ((b - c) / 2 + j) *
        Nat.choose a ((a - c) / 2 + j))
  let facetCount : ℕ → ℕ → ℕ := fun a b =>
    2 * facetSum a b 1 + a * b * facetSum (a - 1) (b - 1) 2
  (∀ k : ℕ, 10 ≤ 2 * k - 1 → k % 2 = 0 →
    facetCount (k - 1) (k - 1) ≤
      (k + 1) * (k - 1) * Nat.choose k (k / 2) *
        Nat.choose (k - 2) ((k - 2) / 2)) ∧
  (∀ k : ℕ, 10 ≤ 2 * k - 1 → k % 2 = 1 →
    facetCount k (k - 2) ≤
      k ^ 2 * (Nat.choose (k - 1) ((k - 1) / 2)) ^ 2)
