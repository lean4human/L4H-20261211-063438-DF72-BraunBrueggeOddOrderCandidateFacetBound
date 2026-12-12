import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace BraunBruegge

def facetSum (a b c : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (c + 1), c.choose j * b.choose ((b - c) / 2 + j) *
    a.choose ((a - c) / 2 + j)

def facetCount (a b : ℕ) : ℕ :=
  2 * facetSum a b 1 + a * b * facetSum (a - 1) (b - 1) 2

def middle (n : ℕ) : ℕ := (2 * n).choose n

def oddMiddle (n : ℕ) : ℕ := (2 * n + 1).choose n

theorem odd_middle_identity (n : ℕ) :
    oddMiddle n * (n + 1) = middle n * (2 * n + 1) := by
  have h := Nat.choose_mul_succ_eq (2 * n) n
  have hs : 2 * n + 1 - n = n + 1 := by omega
  rw [hs] at h
  exact h.symm

theorem next_middle (n : ℕ) : middle (n + 1) = 2 * oddMiddle n := by
  unfold middle oddMiddle
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.choose_succ_succ',
    Nat.choose_symm_half]
  omega

theorem first_sum (a b : ℕ) :
    facetSum (2 * a + 1) (2 * b + 1) 1 = 2 * oddMiddle b * oddMiddle a := by
  unfold facetSum oddMiddle
  have ha : (2 * a + 1 - 1) / 2 = a := by omega
  have hb : (2 * b + 1 - 1) / 2 = b := by omega
  rw [ha, hb]
  simp [Finset.sum_range_succ, Nat.choose_symm_half]
  ring

theorem second_sum_bound (a b : ℕ) :
    facetSum (2 * a) (2 * b) 2 ≤ 4 * middle b * middle a := by
  unfold facetSum
  calc
    _ ≤ ∑ j ∈ Finset.range (2 + 1), (2 : ℕ).choose j * (middle b * middle a) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Nat.mul_assoc]
      gcongr
      · simpa [middle] using Nat.choose_le_middle ((2 * b - 2) / 2 + j) (2 * b)
      · simpa [middle] using Nat.choose_le_middle ((2 * a - 2) / 2 + j) (2 * a)
    _ = _ := by rw [← Finset.sum_mul, Nat.sum_range_choose]; ring

theorem facetCount_bound (a b : ℕ) :
    facetCount (2 * a + 1) (2 * b + 1) ≤
      4 * oddMiddle b * oddMiddle a +
        (2 * a + 1) * (2 * b + 1) * (4 * middle b * middle a) := by
  unfold facetCount
  simp only [Nat.add_sub_cancel]
  rw [first_sum, show 2 * (2 * oddMiddle b * oddMiddle a) =
    4 * oddMiddle b * oddMiddle a by ring]
  gcongr
  exact second_sum_bound a b

theorem rat_odd_middle (n : ℕ) :
    (oddMiddle n : ℚ) = (2 * (n : ℚ) + 1) / ((n : ℚ) + 1) * middle n := by
  have h : (oddMiddle n : ℚ) * ((n : ℚ) + 1) =
      (middle n : ℚ) * (2 * (n : ℚ) + 1) := by exact_mod_cast odd_middle_identity n
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  calc
    _ = ((middle n : ℚ) * (2 * (n : ℚ) + 1)) / ((n : ℚ) + 1) := (eq_div_iff hn).2 h
    _ = _ := by ring

theorem even_estimate (n : ℕ) (hn : 1 ≤ n) :
    4 * oddMiddle n * oddMiddle n + (2 * n + 1) ^ 2 * (4 * middle n * middle n) ≤
      (2 * n + 3) * (2 * n + 1) * (2 * oddMiddle n) * middle n := by
  suffices h :
      (4 : ℚ) * oddMiddle n * oddMiddle n +
        (2 * (n : ℚ) + 1) ^ 2 * (4 * middle n * middle n) ≤
      (2 * (n : ℚ) + 3) * (2 * (n : ℚ) + 1) * (2 * oddMiddle n) * middle n by
    exact_mod_cast h
  rw [rat_odd_middle]
  let s : ℚ := (n : ℚ) + 1
  let a : ℚ := 2 * (n : ℚ) + 1
  let C : ℚ := middle n
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₂ : 2 ≤ s := by dsimp [s]; exact_mod_cast (show 2 ≤ n + 1 by omega)
  rw [show 2 * (n : ℚ) + 3 = a + 2 by dsimp [a]; ring]
  change 4 * (a / s * C) * (a / s * C) + a ^ 2 * (4 * C * C) ≤
    (a + 2) * a * (2 * (a / s * C)) * C
  have fraction : (4 : ℚ) / s / s ≤ 2 / s := by
    have h : (4 : ℚ) / s ≤ 2 := (div_le_iff₀ hs).2 (by linarith)
    exact div_le_div_of_nonneg_right h hs.le
  calc
    _ = a ^ 2 * (4 + (4 / s) / s) * C ^ 2 := by
      field_simp
      ring
    _ ≤ a ^ 2 * (4 + 2 / s) * C ^ 2 := by
      gcongr
    _ = _ := by have ha : a = 2 * s - 1 := by dsimp [a, s]; ring
                rw [ha]
                field_simp
                ring

theorem odd_estimate (n : ℕ) :
    4 * oddMiddle n * oddMiddle (n + 1) +
      (2 * n + 3) * (2 * n + 1) * (4 * middle n * middle (n + 1)) ≤
        (2 * n + 3) ^ 2 * middle (n + 1) ^ 2 := by
  suffices h :
      (4 : ℚ) * oddMiddle n * oddMiddle (n + 1) +
        (2 * (n : ℚ) + 3) * (2 * (n : ℚ) + 1) * (4 * middle n * middle (n + 1)) ≤
        (2 * (n : ℚ) + 3) ^ 2 * (middle (n + 1) : ℚ) ^ 2 by
    exact_mod_cast h
  let s : ℚ := (n : ℚ) + 1
  let a : ℚ := 2 * (n : ℚ) + 3
  let b : ℚ := 2 * (n : ℚ) + 1
  let C : ℚ := middle (n + 1)
  let D : ℚ := middle n
  let B : ℚ := oddMiddle n
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : 1 ≤ s := by dsimp [s]; exact_mod_cast (show 1 ≤ n + 1 by omega)
  have ha : a = 2 * s + 1 := by dsimp [a, s]; ring
  have hb : 0 < b := by dsimp [b]; positivity
  have hC : C = 2 * B := by dsimp [C, B]; exact_mod_cast next_middle n
  have hB : B = b / s * D := rat_odd_middle n
  have hA : (oddMiddle (n + 1) : ℚ) = a / (s + 1) * C := by
    rw [rat_odd_middle]
    push_cast
    congr 2
    dsimp [a, s]
    ring
  have hD : D = s / (2 * b) * C := by
    rw [hC, hB]
    field_simp
  have hB' : B = C / 2 := by linarith
  change 4 * B * (oddMiddle (n + 1) : ℚ) + a * b * (4 * D * C) ≤ a ^ 2 * C ^ 2
  rw [hA, hB', hD]
  calc
    _ = a * (2 / (s + 1) + 2 * s) * C ^ 2 := by
      have hadd : s + 1 ≠ 0 := ne_of_gt (by linarith)
      field_simp
      ring
    _ ≤ a * (1 + 2 * s) * C ^ 2 := by
      gcongr
      exact (div_le_iff₀ (show 0 < s + 1 by linarith)).2 (by linarith)
    _ = _ := by rw [ha]; ring

end BraunBruegge
