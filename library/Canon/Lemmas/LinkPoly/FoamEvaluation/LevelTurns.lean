/-
Cyclic orders of vectors that do not lie level.
-/
import Canon.LinkPoly.FoamEvaluation.Embedded
import Canon.LinkPoly.FoamEvaluation.Diagram
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Turns and levels

Three vectors of the plane, none of them level, turn positively in a given order exactly when the
pairs on one side of the level line say so.  Hence the order is kept by a change that keeps the
sides and the order of each such pair.

* `GlFoam.TwoPos`: two of three numbers are positive.
* `GlFoam.twoPos_of_levels`: the order is kept.
* `GlFoam.det3_middle`: the turn about an axis of two points at the middle height.
-/

namespace GlFoam

/-- At least two of three numbers are positive. -/
def TwoPos (x y z : ℝ) : Prop := 0 < x ∧ 0 < y ∨ 0 < y ∧ 0 < z ∨ 0 < z ∧ 0 < x

/-- The condition is cyclic. -/
theorem twoPos_rotate {x y z : ℝ} : TwoPos x y z ↔ TwoPos y z x := by
  unfold TwoPos
  tauto

/-- With one number a positive combination of the others, it decides. -/
theorem twoPos_iff_of_combination {x y z u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (he : w * x = u * y + v * z) : TwoPos x y z ↔ 0 < x := by
  constructor
  · rintro (h | h | h)
    exacts [h.1, (mul_pos_iff_of_pos_left hw).1
      (he ▸ add_pos (mul_pos hu h.1) (mul_pos hv h.2)), h.2]
  · intro hx
    rcases lt_or_ge 0 y with hy | hy
    · exact Or.inl ⟨hx, hy⟩
    · refine Or.inr (Or.inr ⟨?_, hx⟩)
      refine (mul_pos_iff_of_pos_left hv).1 ?_
      linarith [mul_pos hw hx, mul_nonpos_of_nonneg_of_nonpos hu.le hy]

/-- Two vectors on one side and the third on the other: the pair decides. -/
theorem twoPos_iff_of_levels {la lb lc x y z : ℝ} (hab : 0 < la * lb) (hac : la * lc < 0)
    (he : y * la + z * lb + x * lc = 0) : TwoPos x y z ↔ 0 < x :=
  twoPos_iff_of_combination (u := la * la) (v := la * lb) (w := -(la * lc))
    (mul_self_pos.2 (left_ne_zero_of_mul hab.ne')) hab (neg_pos.2 hac)
    (by linear_combination -la * he)

/-- Numbers with the signs of others have products with the signs of theirs. -/
theorem mul_pos_congr {a b a' b' : ℝ} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (sa : 0 < a ↔ 0 < a') (sb : 0 < b ↔ 0 < b') (ha : a ≠ 0) (ha' : a' ≠ 0) :
    0 < a * b ↔ 0 < a' * b' := by
  rcases lt_or_gt_of_ne ha with a₁ | a₁ <;> rcases lt_or_gt_of_ne ha' with a₂ | a₂ <;>
    rcases lt_or_gt_of_ne hb with b₁ | b₁ <;> rcases lt_or_gt_of_ne hb' with b₂ | b₂ <;>
    simp_all [mul_pos_iff, lt_asymm]

/-- A change that keeps the sides of three vectors and the order of the pairs on one side keeps
their cyclic order. -/
theorem twoPos_of_levels {la lb lc la' lb' lc' x y z x' y' z' : ℝ}
    (hne : la ≠ 0 ∧ lb ≠ 0 ∧ lc ≠ 0) (hne' : la' ≠ 0 ∧ lb' ≠ 0 ∧ lc' ≠ 0)
    (hs : (0 < la ↔ 0 < la') ∧ (0 < lb ↔ 0 < lb') ∧ (0 < lc ↔ 0 < lc'))
    (he : y * la + z * lb + x * lc = 0) (he' : y' * la' + z' * lb' + x' * lc' = 0)
    (hx : 0 < la * lb → (0 < x ↔ 0 < x')) (hy : 0 < lb * lc → (0 < y ↔ 0 < y'))
    (hz : 0 < lc * la → (0 < z ↔ 0 < z')) (h : TwoPos x y z) : TwoPos x' y' z' := by
  obtain ⟨na, nb, nc⟩ := hne
  obtain ⟨na', nb', nc'⟩ := hne'
  obtain ⟨sa, sb, sc⟩ := hs
  have pab := mul_pos_congr nb nb' sa sb na na'
  have pbc := mul_pos_congr nc nc' sb sc nb nb'
  have pca := mul_pos_congr na na' sc sa nc nc'
  -- two vectors on one side, the third on the other
  have mixed : ∀ {a b c x y z a' b' c' x' y' z' : ℝ}, a ≠ 0 → c ≠ 0 → a' ≠ 0 → c' ≠ 0 →
      0 < a * b → 0 < a' * b' → ¬ 0 < c * a → ¬ 0 < c' * a' → y * a + z * b + x * c = 0 →
      y' * a' + z' * b' + x' * c' = 0 → (0 < x ↔ 0 < x') → TwoPos x y z → TwoPos x' y' z' := by
    intro a b c x y z a' b' c' x' y' z' na nc na' nc' h₁ h₁' h₂ h₂' e e' hx h
    have k : a * c < 0 := lt_of_le_of_ne (by linarith) (mul_ne_zero na nc)
    have k' : a' * c' < 0 := lt_of_le_of_ne (by linarith) (mul_ne_zero na' nc')
    rw [twoPos_iff_of_levels h₁' k' e']
    exact hx.1 ((twoPos_iff_of_levels h₁ k e).1 h)
  by_cases h₁ : 0 < la * lb
  · by_cases h₃ : 0 < lc * la
    · have h₂ : 0 < lb * lc := by
        have : (lb * lc) * (la * la) = (la * lb) * (lc * la) := by ring
        exact (mul_pos_iff_of_pos_right (mul_self_pos.2 na)).1 (this ▸ mul_pos h₁ h₃)
      unfold TwoPos at h ⊢
      rwa [← hx h₁, ← hy h₂, ← hz h₃]
    · exact mixed na nc na' nc' h₁ (pab.1 h₁) h₃ (mt pca.2 h₃) he he' (hx h₁) h
  · by_cases h₂ : 0 < lb * lc
    · rw [twoPos_rotate] at h ⊢
      exact mixed nb na nb' na' h₂ (pbc.1 h₂) h₁ (mt pab.2 h₁) (by linarith) (by linarith)
        (hy h₂) h
    · have h₃ : 0 < lc * la := by
        have hlt : la * lb < 0 := lt_of_le_of_ne (not_lt.1 h₁) (mul_ne_zero na nb)
        have hlt' : lb * lc < 0 := lt_of_le_of_ne (not_lt.1 h₂) (mul_ne_zero nb nc)
        have : (lc * la) * (lb * lb) = (la * lb) * (lb * lc) := by ring
        exact (mul_pos_iff_of_pos_right (mul_self_pos.2 nb)).1
          (this ▸ mul_pos_of_neg_of_neg hlt hlt')
      rw [← twoPos_rotate] at h ⊢
      exact mixed nc nb nc' nb' h₃ (pca.1 h₃) h₂ (mt pbc.2 h₂) (by linarith) (by linarith)
        (hz h₃) h

/-- The turn about an axis of two points at the middle height of it. -/
theorem det3_middle (a a' u v : ℝ × ℝ) (z z' : ℝ) :
    det3 (((a', z') : (ℝ × ℝ) × ℝ) - (a, z)) ((u, (z + z') / 2) - (a, z))
        ((v, (z + z') / 2) - (a, z)) =
      (z' - z) * det2 (u - (1 / 2 : ℝ) • (a + a')) (v - (1 / 2 : ℝ) • (a + a')) := by
  simp only [det3, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

end GlFoam
