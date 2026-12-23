/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ArcPart

/-!
# Ribbon graphs with narrowed arcs

The bands of the arcs of a ribbon graph can be made narrower in the middle.  Their middle lines and
ends stay.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.narrow`: the graph with narrowed arcs.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.notMem_narrow`: a point on the edge of the old band.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W}

/-- The width of a narrowed band at the level `t`. -/
def waist (t : ℝ) : ℝ :=
  1 - ramp t * ramp (1 - t) / 2

theorem contDiff_waist : ContDiff ℝ ∞ waist := by
  have := contDiff_ramp
  unfold waist
  fun_prop

theorem waist_mem (t : ℝ) : waist t ∈ Ioc (0 : ℝ) 1 := by
  have h : ∀ t, ramp t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h₁ := mul_nonneg (h t).1 (h (1 - t)).1
  have h₂ := mul_le_one₀ (h t).2 (h (1 - t)).1 (h (1 - t)).2
  constructor <;> unfold waist <;> linarith

theorem waist_level {e : Bool} {t : ℝ} (ht : |t| < 1 / 10) : waist (level e + t) = 1 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
  cases e
  · rw [waist, ramp_of_le (by simp only [level_false]; linarith)]
    ring
  · rw [waist, ramp_of_le (t := 1 - _) (by simp only [level_true]; linarith)]
    ring

theorem waist_half : waist (1 / 2) = 1 / 2 := by
  rw [waist, ramp_of_ge (by norm_num), ramp_of_ge (by norm_num)]
  norm_num

theorem mapsTo_waist : MapsTo (reshape waist id) box box := by
  rintro p ⟨hs, ht, hz⟩
  have h := waist_mem p.2.1
  refine ⟨⟨?_, ?_⟩, ht, hz⟩
  · change 0 ≤ 1 / 2 + waist p.2.1 * (p.1 - 1 / 2)
    nlinarith [hs.1, h.1, h.2]
  · change 1 / 2 + waist p.2.1 * (p.1 - 1 / 2) ≤ 1
    nlinarith [hs.2, h.1, h.2]

/-- A narrowed thick arc is thick. -/
theorem IsThick.comp_waist (hf : IsThick W F f) : IsThick W F (f ∘ reshape waist id) := by
  refine hf.comp_of_det_pos (ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)) ?_ (fun p => ?_)
    mapsTo_waist isOpen_univ (subset_univ _) fun p hp => ⟨hp.2, Iff.rfl⟩
  · have := contDiff_waist
    fun_prop
  · exact contDiff_id.comp (by fun_prop)
  · fun_prop
  · rintro ⟨s, t, z⟩ ⟨s', t', z'⟩ h
    simp only [reshape, id, Prod.mk.injEq] at h
    obtain ⟨h₁, rfl, rfl⟩ := h
    rw [sub_left_injective (mul_left_cancel₀ (waist_mem t).1.ne' (add_left_cancel h₁))]
  · rw [det_fderiv_reshape (contDiff_waist.differentiable (by simp)) differentiable_id, deriv_id,
      mul_one]
    exact (waist_mem _).1

namespace RibbonGraph

/-- The graph with the bands of its arcs narrowed in the middle. -/
def narrow (Γ : RibbonGraph W) : RibbonGraph W where
  arcs := Γ.arcs
  coupons := Γ.coupons
  legs := Γ.legs
  arc r := Γ.arc r ∘ reshape waist id
  coupon := Γ.coupon
  isThick_arc r := (Γ.isThick_arc r).comp_waist
  isThick_coupon := Γ.isThick_coupon
  arc_eq_coupon c top i := by
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c top i
    refine ⟨min δ (1 / 10), by positivity, fun s hs z hz t ht => ?_⟩
    rw [← H s hs z hz t (ht.trans_le (min_le_left _ _))]
    simp [reshape, waist_level (ht.trans_le (min_le_right _ _))]
  coupon_disjoint := Γ.coupon_disjoint
  arc_disjoint r r' h := (Γ.arc_disjoint r r' h).mono
    (by rw [image_comp]; exact image_mono mapsTo_waist.image_subset)
    (by rw [image_comp]; exact image_mono mapsTo_waist.image_subset)
  arc_coupon r c p hp := Γ.arc_coupon r c (reshape waist id p) (mapsTo_waist hp)
  end_notMem r e he := by
    have h := Γ.end_notMem r e he
    simpa [reshape] using h

/-- A point on the edge of a band is not on the narrowed one. -/
theorem notMem_narrow (Γ : RibbonGraph W) (r : Fin Γ.arcs) :
    Γ.arc r (0, 1 / 2, 0) ∉ Γ.narrow.arc r '' box := by
  rintro ⟨p, hp, h⟩
  have h := (Γ.injOn_thick (.inl r)) (mapsTo_waist hp) ⟨by norm_num, by norm_num, by norm_num⟩ h
  simp only [reshape, id, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, -⟩ := h
  rw [h₂, waist_half] at h₁
  linarith [hp.1.1]

end RibbonGraph

end FurtherTheory.GraphHQFT
