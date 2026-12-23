/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Rebox

/-!
# Ribbon graphs with narrower arcs

The coupons of a ribbon graph are given other boxes, with the same squares, which go on in the
middle parts of the arcs.  Then the boxes of the arcs are made narrower near these ends.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.Narrowing`: the boxes of the coupons and the sizes of the ends.
* `FurtherTheorems.GraphHQFT.Thickening.Narrowing.rebox`: the narrower arcs.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph IsThick joint level_false level_true)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2}

/-- **Other boxes for the coupons of a ribbon graph**, with the same squares and framings, and sizes
for the ends of its arcs, such that these boxes go on in the middle parts of the arcs. -/
structure Narrowing (Γ : RibbonGraph W) where
  /-- The box of a coupon. -/
  coupon : Fin Γ.coupons → ℝ × ℝ × ℝ → W.W
  isThick_coupon : ∀ c, IsThick W ∅ (coupon c)
  image_coupon_subset : ∀ c, coupon c '' box ⊆ Γ.coupon c '' box
  /-- The points of the base of the square. -/
  place : Fin Γ.coupons → ℝ → ℝ
  bijOn_place : ∀ c, BijOn (place c) (Icc 0 1) (Icc 0 1)
  coupon_square : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    coupon c (s, t, 0) = Γ.coupon c (place c s, t, 0) ∧
      SameRay ℝ (speed fun z => Γ.coupon c (place c s, t, z)) (speed fun z => coupon c (s, t, z))
  /-- The size of the end of an arc. -/
  size : Fin Γ.arcs × Bool → ℝ
  size_mem : ∀ a, size a ∈ Ioc (0 : ℝ) 1
  coupon_joint : ∀ c top (i : Fin (Γ.legs c top).length), ∃ δ > 0,
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      coupon c (joint (Γ.legs c top).length i ((Γ.legs c top).get i).2 top s t z) =
        Γ.coupon c (joint (Γ.legs c top).length i ((Γ.legs c top).get i).2 top
          (1 / 2 + size ((Γ.legs c top).get i) * (s - 1 / 2)) t (size ((Γ.legs c top).get i) * z))

namespace Narrowing

variable {Γ : RibbonGraph W} (N : Narrowing Γ)

/-- The width of an arc at a height.  It is constant near both ends, and the middle is not narrower
than before. -/
def width (r : Fin Γ.arcs) (t : ℝ) : ℝ :=
  1 - (1 - Real.smoothTransition (4 * t - 1)) * (1 - N.size (r, false)) -
    Real.smoothTransition (4 * t - 2) * (1 - N.size (r, true))

theorem width_half (r : Fin Γ.arcs) : N.width r (1 / 2) = 1 := by
  rw [width, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num)]
  ring

theorem width_mem (r : Fin Γ.arcs) (t : ℝ) : N.width r t ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₀'⟩ := N.size_mem (r, false)
  obtain ⟨h₁, h₁'⟩ := N.size_mem (r, true)
  rcases le_total t (1 / 2) with ht | ht
  · have h := Real.smoothTransition.le_one (4 * t - 1)
    have h' := Real.smoothTransition.nonneg (4 * t - 1)
    rw [width, Real.smoothTransition.zero_of_nonpos (x := 4 * t - 2) (by linarith)]
    constructor <;> nlinarith
  · have h := Real.smoothTransition.le_one (4 * t - 2)
    have h' := Real.smoothTransition.nonneg (4 * t - 2)
    rw [width, Real.smoothTransition.one_of_one_le (x := 4 * t - 1) (by linarith)]
    constructor <;> nlinarith

theorem width_level (a : Fin Γ.arcs × Bool) {t : ℝ} (ht : |t| < 1 / 4) :
    N.width a.1 (level a.2 + t) = N.size a := by
  obtain ⟨r, e⟩ := a
  rw [abs_lt] at ht
  cases e
  · rw [width, level_false, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rw [width, level_true, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    ring

theorem contDiff_width (r : Fin Γ.arcs) : ContDiff ℝ ∞ (N.width r) :=
  (contDiff_const.sub ((contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))).mul contDiff_const)).sub
      ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_const)

/-- The change of the coordinates of an arc. -/
def change (r : Fin Γ.arcs) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + N.width r p.2.1 * (p.1 - 1 / 2), p.2.1, N.width r p.2.1 * p.2.2)

theorem contDiff_change (r : Fin Γ.arcs) : ContDiff ℝ ∞ (N.change r) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => N.width r p.2.1 :=
    (N.contDiff_width r).comp (by fun_prop)
  exact (contDiff_const.add (h.mul (by fun_prop))).prodMk
    (ContDiff.prodMk (by fun_prop) (h.mul (by fun_prop)))

theorem injective_change (r : Fin Γ.arcs) : Function.Injective (N.change r) := by
  rintro ⟨s, t, z⟩ ⟨s', t', z'⟩ h
  simp only [change, Prod.mk.injEq] at h
  obtain ⟨h₁, rfl, h₃⟩ := h
  have hw := (N.width_mem r t).1.ne'
  have h₄ := mul_left_cancel₀ hw (add_left_cancel h₁)
  rw [sub_left_inj.1 h₄, mul_left_cancel₀ hw h₃]

theorem det_change_pos (r : Fin Γ.arcs) (p : ℝ × ℝ × ℝ) : 0 < (fderiv ℝ (N.change r) p).det := by
  have hw := (((N.contDiff_width r).differentiable (by simp)) p.2.1).hasDerivAt
  have ht : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h := HasDerivAt.comp_hasFDerivAt (h₂ := N.width r) p hw ht
  have h' := ((h.mul (hasFDerivAt_fst.sub_const (1 / 2))).const_add (1 / 2)).prodMk
    (ht.prodMk (h.mul (hasFDerivAt_snd.comp p hasFDerivAt_snd)))
  rw [HasFDerivAt.fderiv (f := N.change r) h', ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, spaceCoord, (N.width_mem r p.2.1).1]

theorem mapsTo_change (r : Fin Γ.arcs) : MapsTo (N.change r) box box := by
  rintro ⟨s, t, z⟩ ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩
  obtain ⟨hw₀, hw₁⟩ := N.width_mem r t
  simp only at h₁ h₂ h₄ h₅
  refine ⟨⟨?_, ?_⟩, h₃, ?_, ?_⟩ <;> simp only [change] <;> nlinarith

/-- **The narrower arcs.** -/
def rebox : Rebox Γ where
  coupon := N.coupon
  isThick_coupon := N.isThick_coupon
  image_coupon_subset := N.image_coupon_subset
  place := N.place
  bijOn_place := N.bijOn_place
  coupon_square := N.coupon_square
  arc r := Γ.arc r ∘ N.change r
  isThick_arc r := (Γ.isThick_arc r).comp_of_det_pos (N.contDiff_change r) (N.injective_change r)
    (N.det_change_pos r) (N.mapsTo_change r) isOpen_univ (subset_univ _)
    fun p hp => ⟨hp.2, Iff.rfl⟩
  height _ := id
  depth := N.width
  runsAlong r := ⟨strictMonoOn_id, mapsTo_id _, fun p _ => ⟨_, N.width_mem r p.2.1, rfl⟩⟩
  surjOn_height _ := surjOn_id _
  depth_mem := N.width_mem
  arc_joint c top i := by
    obtain ⟨δ, hδ, h⟩ := N.coupon_joint c top i
    obtain ⟨δ', hδ', h'⟩ := Γ.arc_eq_coupon c top i
    refine ⟨min (min δ δ') (1 / 4), by positivity, fun s hs z hz t ht => ?_⟩
    obtain ⟨ht₁, ht₂⟩ := lt_min_iff.1 ht
    obtain ⟨ht₁, ht₃⟩ := lt_min_iff.1 ht₁
    obtain ⟨hw₀, hw₁⟩ := N.size_mem ((Γ.legs c top).get i)
    rw [h s hs z hz t ht₁, ← h' _ ?_ _ ?_ t ht₃, Function.comp_apply, change, N.width_level _ ht₂]
    · obtain ⟨h₁, h₂⟩ := hs
      constructor <;> nlinarith
    · obtain ⟨h₁, h₂⟩ := hz
      constructor <;> nlinarith

end Narrowing

end FurtherTheorems.GraphHQFT.Thickening

end
