/-
The linearised equation of a disc of a tame target: added unknowns and the radial section.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndSpeeds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TameEnds

/-!
# Discs of tame targets

At the ends of a disc the covectors are short, or long, and there a tame target does not see their
scale.  So the images of the added unknowns are admitted right-hand sides, and there is a radial
section.

## Main results

* `KnotContact.IsDisc.exists_apply_scale`: the structure at the ends.
* `KnotContact.IsDisc.image_mem_discTargets_of_isTame`: the images of the added unknowns.
* `KnotContact.IsDisc.hasRadial_of_isTame`: the radial section.
-/

open Set Filter Topology
open scoped ContDiff
open Complex (I)
open Bornology (cobounded)

noncomputable section

namespace KnotContact

variable {k : ℕ} {x : Fin k → ℝ} {T : FramedTarget} {u : ℂ → Phase} {L L' : Set Phase}
  {U : Option (Fin k) → ℂ → Phase} {r : Vec} {κ : Option (Fin k) → ℝ}

namespace IsDisc

variable (hu : IsDisc L T.acs x u (U none) fun i => U (some i))
  (hU : ∀ e, IsCylinderMap (U e) (κ e)) (hκ : ∀ e, κ e ≠ 0) (hT : T.IsTame L')

include hu hU hκ hT

/-- At its ends a disc does not see the scale of covectors, if the target is tame. -/
theorem exists_apply_scale (e : Option (Fin k)) : ∃ R, ∀ w ∈ endStrip, R ≤ endSign e * w.re →
    ∀ᶠ c : ℝ in 𝓝 1, ∀ v, T.acs (scaleFibre c (u (endPoint x e w))) (scaleFibre c v) =
      scaleFibre c (T.acs (u (endPoint x e w)) v) := by
  obtain ⟨B, -, -, ρ, hρ, hB⟩ := hT.exists_boundary
  have ha : IsAsymptoticToCylinder u (e.elim 0 x : ℝ) (endSign e) (U e) := by
    cases e
    exacts [hu.asymptotic_top, hu.asymptotic _]
  obtain ⟨R₁, hR₁⟩ := ha.short_or_long (hU e) (hκ e) (endSign_eq e) hρ
  obtain ⟨R₂, hR₂⟩ := exists_mapsTo_endPoint x e
  refine ⟨max R₁ (R₂ + 1), fun w hw hwR => ?_⟩
  have h0 : (u (endPoint x e w)).2 ≠ 0 := hu.fibre_ne_zero _ (hR₂ ⟨hw, by
    show R₂ < _
    linarith [(le_max_right _ _).trans hwR]⟩)
  have hc : ContinuousAt (fun c : ℝ => c * ‖(u (endPoint x e w)).2‖) 1 := by fun_prop
  rcases hR₁ with h | h
  · have h1 : ‖(u (endPoint x e w)).2‖ < ρ := h w hw ((le_max_left _ _).trans hwR)
    filter_upwards [hc.eventually_lt_const (by simpa using h1), lt_mem_nhds one_pos] with c h2 h3 v
    exact (hB c _ h3 h0 (.inl ⟨h1, h2⟩)).1 v
  · have h1 : ρ⁻¹ < ‖(u (endPoint x e w)).2‖ := h w hw ((le_max_left _ _).trans hwR)
    filter_upwards [hc.eventually_const_lt (by simpa using h1), lt_mem_nhds one_pos] with c h2 h3 v
    exact (hB c _ h3 h0 (.inr ⟨h1, h2⟩)).1 v

/-- The images of the added unknowns are admitted right-hand sides. -/
theorem image_mem_discTargets_of_isTame (j : Fin (k * 2)) :
    (T.problem x u r).image j ∈ discTargets x := by
  refine hu.image_mem_discTargets hT.toIsComplex (fun i => ?_) j
  obtain ⟨R, hR⟩ := hu.exists_apply_scale hU hκ hT (some i)
  filter_upwards [eventually_nhds_of_forall_exp (p := fun z => ∀ᶠ c : ℝ in 𝓝 1, ∀ v,
    T.acs (scaleFibre c (u z)) (scaleFibre c v) = scaleFibre c (T.acs (u z) v)) hR] with z hz hzx
  exact hz hzx.1 (hzx.2 i)

/-- **The radial section** of a disc with invariant frames at the ends. -/
theorem hasRadial_of_isTame (h : T.HasInvariantEnds x u (U none) (fun i => U (some i)) r κ)
    (hr : r ≠ 0) : (T.problem x u r).HasRadial := by
  refine hu.hasRadial hT.toIsComplex ?_ h.radial_mem hr ?_
  · obtain ⟨R, hR⟩ := hu.exists_apply_scale hU hκ hT none
    rw [endPoint_none] at hR
    filter_upwards [eventually_cobounded_of_forall_exp (p := fun z => ∀ᶠ c : ℝ in 𝓝 1, ∀ v,
      T.acs (scaleFibre c (u z)) (scaleFibre c v) = scaleFibre c (T.acs (u z) v)) hR] with z hz hzx
    exact hz hzx.1
  · obtain ⟨F, Q, hF, hFQ, hFr⟩ := h.exists_frame_top
    obtain ⟨R, hR, hus⟩ := hu.exists_contDiffOn_exp 0 (σ := 1) (by simp)
    refine (hF.isExpDecaying_velocity (hU none) (.inl rfl) hus hu.asymptotic_top 0 1
      (isExpDecaying_zero 1) contDiffOn_const (e := fun _ => 0)).congr (R := max R Q)
        fun w hw hw' => ?_
    have h1 := hR w hw ((le_max_left _ _).trans hw'.le)
    rw [Complex.ofReal_zero, zero_add] at h1 ⊢
    rw [FramedTarget.radialField, FramedTarget.field, if_pos h1, hFr _ hw,
      hFQ w hw ((le_max_right _ _).trans (by simpa using hw'.le))]
    simp

end IsDisc

end KnotContact

end
