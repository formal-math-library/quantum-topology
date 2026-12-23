/-
Points of curves on the longitude of the triangulated once-punctured torus.
-/
import Canon.Lemmas.Links2.NormalCurve.TorusCurves

/-!
# Points on the longitude

* `Published2.NormalCurve.encard_smallCircle_inter`: a small circle about a point of the longitude
  has two points on the longitude.
* `Published2.NormalCurve.encard_level_inter`: finitely many parallels of the meridian have as many
  points on the longitude.
-/

open Set Real Surface

namespace Published2.NormalCurve

/-- A small circle about a point of the longitude has two points on the longitude. -/
theorem encard_smallCircle_inter :
    (IdealTriangulation.puncturedTorus.edgeSet 1 ∩
      range (smallCircle 0 ⟨1 / 2, by norm_num⟩)).encard = 2 := by
  set q : Icc (1 / 4 : ℝ) (3 / 4) := ⟨1 / 2, by norm_num⟩
  have key : ∀ t, smallCircle 0 q t ∈ IdealTriangulation.puncturedTorus.edgeSet 1 ↔
      cos (2 * π * t) = 0 := by
    intro t
    have hc := neg_one_le_cos (2 * π * t)
    have hc' := cos_le_one (2 * π * t)
    rw [IdealTriangulation.puncturedTorus_edgeSet_one]
    change Circle.exp (2 * π * (0 + cos (2 * π * t) / 8)) = 1 ↔ _
    constructor
    · intro h
      have h1 : (0 : ℝ) + cos (2 * π * t) / 8 = 0 :=
        eq_of_abs_sub_lt_one (by rw [h, mul_zero, Circle.exp_zero]) (by
          rw [abs_lt]
          constructor <;> linarith)
      linarith
    · intro h
      rw [h, zero_div, add_zero, mul_zero, Circle.exp_zero]
  have h1 : cos (2 * π * (1 / 4)) = 0 := by
    rw [show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]
  have h3 : cos (2 * π * (3 / 4)) = 0 := by
    rw [show 2 * π * (3 / 4) = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have hne : smallCircle 0 q (1 / 4) ≠ smallCircle 0 q (3 / 4) := by
    intro h
    obtain ⟨k, hk⟩ := exists_int_of_smallCircle_eq 0 q h
    have h4 : (1 : ℝ) = (2 * k : ℤ) := by
      push_cast
      linarith
    have h5 : (1 : ℤ) = 2 * k := by exact_mod_cast h4
    omega
  rw [show IdealTriangulation.puncturedTorus.edgeSet 1 ∩ range (smallCircle 0 q) =
    {smallCircle 0 q (1 / 4), smallCircle 0 q (3 / 4)} from ?_, encard_pair hne]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hx, t, rfl⟩
    have ht := (key t).1 hx
    have hs : sin (2 * π * t) = 1 ∨ sin (2 * π * t) = -1 := by
      have := sin_sq_add_cos_sq (2 * π * t)
      rw [ht] at this
      have h4 : (sin (2 * π * t) - 1) * (sin (2 * π * t) + 1) = 0 := by linear_combination this
      exact (mul_eq_zero.1 h4).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left
    have heq : ∀ s, cos (2 * π * s) = 0 → sin (2 * π * t) = sin (2 * π * s) →
        smallCircle 0 q t = smallCircle 0 q s := fun s h1 h2 =>
      Subtype.ext (by simp only [smallCircle, angleCurve, ht, h1, h2])
    rcases hs with hs | hs
    · refine Or.inl (heq _ h1 ?_)
      rw [hs, show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two]
    · refine Or.inr (heq _ h3 ?_)
      rw [hs, show 2 * π * (3 / 4) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  · rintro _ (rfl | rfl)
    · exact ⟨(key _).2 h1, mem_range_self _⟩
    · exact ⟨(key _).2 h3, mem_range_self _⟩

/-- Finitely many parallels of the meridian have as many points on the longitude. -/
theorem encard_level_inter {ι : Type*} {c : ι → Ioo (0 : ℝ) 1} (hc : Function.Injective c) :
    (IdealTriangulation.puncturedTorus.edgeSet 1 ∩ ⋃ i, range (level (c i))).encard =
      ENat.card ι := by
  have hinj : Function.Injective fun i => level (c i) 0 := fun i j h => hc (eq_of_level_eq h).1
  rw [← encard_univ, ← hinj.encard_image, image_univ]
  congr 1
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hx'⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx'
    refine ⟨i, ?_⟩
    rw [IdealTriangulation.puncturedTorus_edgeSet_one] at hx
    have h1 : Circle.exp (2 * π * t) = 1 := hx
    refine Subtype.ext (Prod.ext ?_ rfl)
    change Circle.exp (2 * π * 0) = Circle.exp (2 * π * t)
    rw [h1, mul_zero, Circle.exp_zero]
  · rintro _ ⟨i, rfl⟩
    exact ⟨level_zero_mem (c i), mem_iUnion.2 ⟨i, 0, rfl⟩⟩

end Published2.NormalCurve
