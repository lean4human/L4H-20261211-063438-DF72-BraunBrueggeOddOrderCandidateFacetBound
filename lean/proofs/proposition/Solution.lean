import Target
import BraunFacetBound

theorem wishpool_solution : wishpool_target_prop := by
  change (∀ k : ℕ, 10 ≤ 2 * k - 1 → k % 2 = 0 → _) ∧
    (∀ k : ℕ, 10 ≤ 2 * k - 1 → k % 2 = 1 → _)
  constructor
  · intro k hsize hparity
    let n := k / 2 - 1
    have hk : k = 2 * (n + 1) := by dsimp [n]; omega
    have hn : 1 ≤ n := by dsimp [n]; omega
    change BraunBruegge.facetCount (k - 1) (k - 1) ≤
      (k + 1) * (k - 1) * k.choose (k / 2) * (k - 2).choose ((k - 2) / 2)
    rw [hk]
    have h1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have h2 : 2 * (n + 1) - 2 = 2 * n := by omega
    have h3 : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
    rw [h1, h2, h3, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    change BraunBruegge.facetCount (2 * n + 1) (2 * n + 1) ≤
      (2 * n + 3) * (2 * n + 1) * BraunBruegge.middle (n + 1) * BraunBruegge.middle n
    rw [BraunBruegge.next_middle]
    exact (BraunBruegge.facetCount_bound n n).trans (by
      simpa [pow_two] using BraunBruegge.even_estimate n hn)
  · intro k hsize hparity
    let n := k / 2 - 1
    have hk : k = 2 * (n + 1) + 1 := by dsimp [n]; omega
    change BraunBruegge.facetCount k (k - 2) ≤ k ^ 2 * ((k - 1).choose ((k - 1) / 2)) ^ 2
    rw [hk]
    have h1 : 2 * (n + 1) + 1 - 2 = 2 * n + 1 := by omega
    have h2 : 2 * (n + 1) + 1 - 1 = 2 * (n + 1) := by omega
    rw [h1, h2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    change BraunBruegge.facetCount (2 * (n + 1) + 1) (2 * n + 1) ≤
      (2 * (n + 1) + 1) ^ 2 * BraunBruegge.middle (n + 1) ^ 2
    exact (BraunBruegge.facetCount_bound (n + 1) n).trans (by
      simpa only [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] using BraunBruegge.odd_estimate n)
