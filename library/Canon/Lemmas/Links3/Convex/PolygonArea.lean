/-
Oriented areas of triangles with corners on a convex polygon.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oriented areas

## Main results

* `Published3.PolygonArea.area_pos`: if every side of a closed polygon, except for the last one, has
  all other corners on its left, then all triangles of corners in increasing order are positively
  oriented.
* `Published3.PolygonArea.orientation`: the triangles of corners of a convex polygon, in increasing
  order, have the same orientation.
* `Published3.PolygonArea.area_mul_area_pos`: two points on the same side of the line through `a`
  and `b` form triangles of the same orientation with `a` and `b`.
-/

namespace Published3.PolygonArea

/-- Twice the oriented area of a triangle in the plane. -/
def area (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

/-- A cyclic permutation of the corners does not change the area. -/
theorem area_rotate (a b c : ℝ × ℝ) : area b c a = area a b c := by
  unfold area
  ring

/-- A transposition of the last two corners changes the sign of the area. -/
theorem area_swap (a b c : ℝ × ℝ) : area a c b = -area a b c := by
  unfold area
  ring

/-- When all sides but the last one of a polygon have the other corners on their left, all triangles
of corners in increasing order are positively oriented. -/
theorem area_pos {n : ℕ} {q : ℕ → ℝ × ℝ}
    (h : ∀ i j, i + 1 < n → j < n → j ≠ i → j ≠ i + 1 → 0 < area (q i) (q (i + 1)) (q j))
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < n) : 0 < area (q i) (q j) (q k) := by
  induction k, hjk using Nat.le_induction with
  | base =>
    rw [← area_rotate]
    exact h j i hk (by omega) (by omega) (by omega)
  | succ k hjk ih =>
    have h1 := ih (by omega)
    have h2 : 0 < area (q i) (q k) (q (k + 1)) := by
      rw [← area_rotate]
      exact h k i hk (by omega) (by omega) (by omega)
    by_cases hj : j = i + 1
    · rw [hj]
      exact h i (k + 1) (by omega) hk (by omega) (by omega)
    · have h3 := h i j (by omega) (by omega) (by omega) hj
      have h4 := h i k (by omega) (by omega) (by omega) (by omega)
      have h5 := h i (k + 1) (by omega) hk (by omega) (by omega)
      have h6 : area (q i) (q j) (q (k + 1)) * area (q i) (q (i + 1)) (q k) =
          area (q i) (q j) (q k) * area (q i) (q (i + 1)) (q (k + 1)) +
            area (q i) (q k) (q (k + 1)) * area (q i) (q (i + 1)) (q j) := by
        unfold area
        ring
      exact pos_of_mul_pos_left (h6 ▸ by positivity) h4.le

/-- Two points at which an affine function of the plane is positive form triangles of the same
orientation with two points at which it vanishes. -/
theorem area_mul_area_pos {α β γ : ℝ} {a b c d : ℝ × ℝ} (ha : α * a.1 + β * a.2 + γ = 0)
    (hb : α * b.1 + β * b.2 + γ = 0) (hc : 0 < α * c.1 + β * c.2 + γ)
    (hd : 0 < α * d.1 + β * d.2 + γ) (hab : a ≠ b) : 0 < area a b c * area a b d := by
  have hu : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
    by_contra h
    have h1 : (b.1 - a.1) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (b.2 - a.2)]) (sq_nonneg _)
    have h2 : (b.2 - a.2) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (b.1 - a.1)]) (sq_nonneg _)
    exact hab (Prod.ext (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)).symm
      (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)).symm)
  have key (p : ℝ × ℝ) : (β * (b.1 - a.1) - α * (b.2 - a.2)) * area a b p =
      (α * p.1 + β * p.2 + γ) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
    unfold area
    linear_combination -((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2)) * (hb - ha) -
      ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) * ha
  have h3 := mul_pos (mul_pos hc hu) (mul_pos hd hu)
  rw [← key c, ← key d] at h3
  have h4 : 0 < (β * (b.1 - a.1) - α * (b.2 - a.2)) ^ 2 * (area a b c * area a b d) := by
    linarith
  exact pos_of_mul_pos_right h4 (sq_nonneg _)

/-- The coordinates of an affine function of the plane. -/
theorem affineMap_apply (f : ℝ × ℝ →ᵃ[ℝ] ℝ) (p : ℝ × ℝ) :
    f p = f.linear (1, 0) * p.1 + f.linear (0, 1) * p.2 + f 0 := by
  have h1 : f.linear p = f.linear (1, 0) * p.1 + f.linear (0, 1) * p.2 := by
    have h2 : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [h2, map_add, map_smul, map_smul]
    simp [mul_comm]
  rw [← h1, congrFun f.decomp p]
  simp

/-- The oriented area is an affine function of the last corner. -/
theorem exists_affineMap_area (a b : ℝ × ℝ) : ∃ f : ℝ × ℝ →ᵃ[ℝ] ℝ, ∀ c, f c = area a b c :=
  ⟨((b.1 - a.1) • LinearMap.snd ℝ ℝ ℝ - (b.2 - a.2) • LinearMap.fst ℝ ℝ ℝ).toAffineMap +
    AffineMap.const ℝ _ (a.1 * (b.2 - a.2) - (b.1 - a.1) * a.2), fun c => by
      simp [area]
      ring⟩

/-- When every two consecutive points are the ends of a side, all triangles of corners in increasing
order have the same orientation.  The side between the last and the first point is not needed. -/
theorem orientation_nat {n : ℕ} (hn : 3 ≤ n) {q : ℕ → ℝ × ℝ}
    (h : ∀ i, i + 1 < n → ∃ f : ℝ × ℝ →ᵃ[ℝ] ℝ, f (q i) = 0 ∧ f (q (i + 1)) = 0 ∧
      ∀ j < n, j ≠ i → j ≠ i + 1 → 0 < f (q j)) :
    (∀ i j k, i < j → j < k → k < n → 0 < area (q i) (q j) (q k)) ∨
      ∀ i j k, i < j → j < k → k < n → area (q i) (q j) (q k) < 0 := by
  have hne (i : ℕ) (hi : i + 1 < n) : q i ≠ q (i + 1) := by
    intro h0
    by_cases hi' : i + 2 < n
    · obtain ⟨f, h1, -, h2⟩ := h (i + 1) hi'
      exact (h2 i (by omega) (by omega) (by omega)).ne' (h0 ▸ h1)
    · obtain ⟨f, -, h1, h2⟩ := h (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega, h0] at h1
      exact (h2 (i + 1) hi (by omega) (by omega)).ne' h1
  have key (i : ℕ) (hi : i + 1 < n) (j k : ℕ) (hj : j < n) (hji : j ≠ i) (hji' : j ≠ i + 1)
      (hk : k < n) (hki : k ≠ i) (hki' : k ≠ i + 1) :
      0 < area (q i) (q (i + 1)) (q j) * area (q i) (q (i + 1)) (q k) := by
    obtain ⟨f, h1, h2, h3⟩ := h i hi
    have h4 := h3 j hj hji hji'
    have h5 := h3 k hk hki hki'
    rw [affineMap_apply] at h1 h2 h4 h5
    exact area_mul_area_pos h1 h2 h4 h5 (hne i hi)
  have hs : ∀ i, i + 1 < n → ∀ j < n, j ≠ i → j ≠ i + 1 →
      0 < area (q 0) (q 1) (q 2) * area (q i) (q (i + 1)) (q j) := by
    intro i
    induction i with
    | zero =>
      exact fun hi j hj hj0 hj1 => key 0 hi 2 j (by omega) (by omega) (by omega) hj hj0 hj1
    | succ i ih =>
      intro hi j hj hji hji'
      have h1 := ih (by omega) (i + 2) hi (by omega) (by omega)
      have h2 := key (i + 1) hi i j (by omega) (by omega) (by omega) hj hji hji'
      rw [area_rotate] at h2
      have h3 : 0 < area (q i) (q (i + 1)) (q (i + 2)) ^ 2 *
          (area (q 0) (q 1) (q 2) * area (q (i + 1)) (q (i + 1 + 1)) (q j)) := by
        have h4 := mul_pos h1 h2
        linarith
      exact pos_of_mul_pos_right h3 (sq_nonneg _)
  rcases lt_trichotomy (area (q 0) (q 1) (q 2)) 0 with h0 | h0 | h0
  · refine Or.inr fun i j k hij hjk hk => ?_
    have hswap (a b c : ℝ × ℝ) : area a.swap b.swap c.swap = -area a b c := by
      simp only [area, Prod.fst_swap, Prod.snd_swap]
      ring
    have h1 := area_pos (q := fun i => (q i).swap) (fun i j hi hj hji hji' => by
      rw [hswap, neg_pos]
      exact neg_of_mul_pos_right (hs i hi j hj hji hji') h0.le) hij hjk hk
    rwa [hswap, neg_pos] at h1
  · have h1 := hs 0 (by omega) 2 (by omega) (by omega) (by omega)
    rw [h0, zero_mul] at h1
    exact absurd h1 (lt_irrefl 0)
  · exact Or.inl fun i j k hij hjk hk => area_pos (fun i j hi hj hji hji' =>
      pos_of_mul_pos_right (hs i hi j hj hji hji') h0.le) hij hjk hk

/-- **The orientation of a convex polygon.**  If every two consecutive points, the last and the
first included, are the ends of a side, all triangles of corners in increasing order have the same
orientation. -/
theorem orientation {n : ℕ} (hn : 3 ≤ n) {q : Fin n → ℝ × ℝ}
    (h : ∀ i, ∃ f : ℝ × ℝ →ᵃ[ℝ] ℝ, f (q i) = 0 ∧ f (q (finRotate n i)) = 0 ∧
      ∀ j, j ≠ i → j ≠ finRotate n i → 0 < f (q j)) :
    (∀ i j k, i < j → j < k → 0 < area (q i) (q j) (q k)) ∨
      ∀ i j k, i < j → j < k → area (q i) (q j) (q k) < 0 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hQ (i : Fin (n + 1)) : q (Fin.ofNat (n + 1) i) = q i := by simp
  have h1 := orientation_nat hn (q := fun i => q (Fin.ofNat (n + 1) i)) fun i hi => by
    obtain ⟨f, h1, h2, h3⟩ := h ⟨i, by omega⟩
    rw [finRotate_of_lt (by omega)] at h2 h3
    refine ⟨f, hQ ⟨i, by omega⟩ ▸ h1, hQ ⟨i + 1, hi⟩ ▸ h2, fun j hj hji hji' => ?_⟩
    have h4 := h3 ⟨j, hj⟩ (by simpa using hji) (by simpa using hji')
    exact hQ ⟨j, hj⟩ ▸ h4
  rcases h1 with h1 | h1
  · exact Or.inl fun i j k hij hjk => by
      have h2 := h1 i j k hij hjk k.2
      rwa [hQ, hQ, hQ] at h2
  · exact Or.inr fun i j k hij hjk => by
      have h2 := h1 i j k hij hjk k.2
      rwa [hQ, hQ, hQ] at h2

end Published3.PolygonArea
