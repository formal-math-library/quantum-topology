/-
Radial data of a seam in its model.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.RadialData

/-!
# Radial data in the model of a seam

Coordinates in which a seam is standard carry radial data to radial data of the standard seam, and
coordinates in which the data are standard to such coordinates.

## Main definitions

* `FoamBifolds.pushField`, `FoamBifolds.pushForm`: vector fields and bilinear forms in coordinates.

## Main results

* `FoamBifolds.IsSeamModel.isRadialData`, `FoamBifolds.IsSeamModel.isNormalFrame`
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb

set_option maxSynthPendingDepth 3

noncomputable section

namespace FoamBifolds

/-- A vector field in the coordinates `κ` with the inverse `l`. -/
def pushField (κ l E : SpaceTime → SpaceTime) (q : SpaceTime) : SpaceTime :=
  fderiv ℝ κ (l q) (E (l q))

/-- A bilinear form in coordinates with the inverse `l`. -/
def pushForm (l : SpaceTime → SpaceTime) (G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ)
    (q : SpaceTime) : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ :=
  (G (l q)).bilinearComp (fderiv ℝ l q) (fderiv ℝ l q)

namespace IsSeamModel

variable {S Z : Set SpaceTime} {p : SpaceTime} {E : SpaceTime → SpaceTime}
  {G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} {κ l ψ : SpaceTime → SpaceTime}
  {d : Fin 3 → Space} {m : ℝ → Fin 3 → Space}

/-- A model at a point is one at the points near by. -/
theorem eventually (h : IsSeamModel S Z κ l d p) : ∀ᶠ x in 𝓝 p, IsSeamModel S Z κ l d x := by
  obtain ⟨Φ, hp, hΦ⟩ := h.isLocalDiffeomorphAt
  filter_upwards [Φ.open_source.mem_nhds hp, h.left_inv.eventually_nhds,
    h.mem_iff.eventually_nhds] with x h1 h2 h3
  exact ⟨⟨Φ, h1, hΦ⟩, h2, h3⟩

/-- Radial data are radial data in the model. -/
theorem isRadialData (h : IsSeamModel S Z κ l d p) (hE : IsRadialData S Z E G p) :
    IsRadialData {q | q.2 ∈ rays d} {q | q.2 = 0} (pushField κ l E) (pushForm l G) (κ p) := by
  have key {x q v} (h : IsSeamModel S Z κ l d x) (hq : κ x = q) (hx : l q = x) :
      fderiv ℝ κ x (fderiv ℝ l q v) = v := hq ▸ h.fderiv_fderiv_inverse v
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [h.eventually_inverse (h.eventually.and hE.smooth)] with q ⟨h2, h3, h4, h5⟩
    have hl : ContDiffAt ℝ ∞ l q := h2 ▸ h3.contDiffAt_inverse
    exact ⟨((h3.contDiffAt.fderiv_right (by simp)).comp q hl).clm_apply (h4.comp q hl),
      contDiffAt_bilinearComp (h5.comp q hl) (hl.fderiv_right (by simp))⟩
  · filter_upwards [h.eventually_inverse (h.eventually.and (hE.smooth.and hE.eq_zero))] with q
      ⟨h2, h3, h4, h5⟩ hq
    have hl : ContDiffAt ℝ ∞ l q := h2 ▸ h3.contDiffAt_inverse
    obtain ⟨h6, h7⟩ := h5 (h3.mem_iff.self_of_nhds.2.2 (h2.symm ▸ hq))
    refine ⟨by rw [pushField, h6, map_zero], fun v => ?_⟩
    have h8 := ((h3.contDiffAt.fderiv_right (m := ∞) (by simp)).comp q hl).differentiableAt
      (by simp) |>.hasFDerivAt.clm_apply ((h4.1.differentiableAt (by simp)).hasFDerivAt.comp q
        (hl.differentiableAt (by simp)).hasFDerivAt)
    have h9 : fderiv ℝ (pushField κ l E) q v =
        fderiv ℝ κ (l q) (fderiv ℝ E (l q) (fderiv ℝ l q v)) := by
      refine (DFunLike.congr_fun h8.fderiv v).trans ?_
      simp [h6]
    have h10 := (h7 (fderiv ℝ l q v)).map (S' := {q | q.2 = 0}) h3.contDiffAt
      (h3.mem_iff.mono fun x hx => hx.2.1)
    rwa [map_sub, key h3 h2 rfl, h2, ← h9] at h10
  · filter_upwards [h.eventually_inverse (h.eventually.and hE.isTangentAt)] with q ⟨h2, h3, h4⟩ hq
    have h5 := (h4 (h3.mem_iff.self_of_nhds.1.2 (h2.symm ▸ hq))).map (S' := {q | q.2 ∈ rays d})
      h3.contDiffAt (h3.mem_iff.mono fun x hx => hx.1.1)
    rwa [h2] at h5
  · filter_upwards [h.eventually_inverse (h.eventually.and hE.inner)] with q ⟨h2, h3, h4⟩ hq
    have hx := h3.mem_iff.self_of_nhds.2.2 (h2.symm ▸ hq)
    obtain ⟨h5, h6⟩ := h4 hx
    refine ⟨fun v w => h5 _ _, fun v => ⟨(h6 _).1, (h6 _).2.trans ?_⟩⟩
    rw [h3.isTangentAt_iff hx, isTangentAt_line_iff hq]
    exact (congrArg (fun u : SpaceTime => u.2 = 0) (key h3 h2 rfl)).to_iff

/-- Coordinates in which the data are standard are such coordinates in the model. -/
theorem isNormalFrame (h : IsSeamModel S Z κ l d (ψ 0)) (hψ : IsNormalFrame S Z E G ψ m) :
    IsNormalFrame {q | q.2 ∈ rays d} {q | q.2 = 0} (pushField κ l E) (pushForm l G)
      (κ ∘ ψ) m := by
  obtain ⟨Φ, h0, hΦ⟩ := id hψ.isLocalDiffeomorphAt
  have h1 : ∀ᶠ q in 𝓝 0, DifferentiableAt ℝ ψ q ∧ IsSeamModel S Z κ l d (ψ q) := by
    filter_upwards [Φ.open_source.mem_nhds h0,
      hψ.isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually h.eventually] with q h1 h2
    exact ⟨(IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, h1, hΦ⟩).contDiffAt.differentiableAt (by simp), h2⟩
  have h2 {q} (h1 : DifferentiableAt ℝ ψ q ∧ IsSeamModel S Z κ l d (ψ q)) v :
      fderiv ℝ (κ ∘ ψ) q v = fderiv ℝ κ (ψ q) (fderiv ℝ ψ q v) := by
    rw [fderiv_comp _ (h1.2.contDiffAt.differentiableAt (by simp)) h1.1]
    rfl
  refine ⟨⟨hψ.isLocalDiffeomorphAt.comp (g := κ) _ _ h.isLocalDiffeomorphAt, hψ.directions, ?_⟩,
    ?_, ?_⟩
  · filter_upwards [hψ.mem_iff, h1] with q h3 ⟨_, h4⟩
    exact ⟨h4.mem_iff.self_of_nhds.1.symm.trans h3.1, h4.mem_iff.self_of_nhds.2.symm.trans h3.2⟩
  · filter_upwards [hψ.radial, h1] with q h3 h4
    rw [h2 h4, ← h3, Function.comp_apply, pushField, h4.2.apply_eq]
  · have h3 : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
      (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
    filter_upwards [hψ.inner, h3.eventually h1] with s h4 h5 v w
    rw [← h4, h2 h5, h2 h5, Function.comp_apply, pushForm, h5.2.apply_eq,
      ContinuousLinearMap.bilinearComp_apply, h5.2.fderiv_fderiv, h5.2.fderiv_fderiv]

end IsSeamModel

end FoamBifolds
