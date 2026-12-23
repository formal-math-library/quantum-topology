import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.InstantonFloer.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Meridian

/-!
# Meridian discs of a link of `ℝ³`

A meridian disc of a component of a link in the sense of the proofs, `Canon.Link.IsMeridianDisc`, is
the parametrization of a meridian disk `SingularInstanton.MeridianDisk` at some basepoint of the
component, with some normal vector.

## Main results

* `Published2.Links.MeridianDisc.isMeridianDisc_toPeriodOne_iff`: for every link of period `2π`.
* `Published2.Links.MeridianDisc.isMeridianDisc_iff`: for every link of period one.
-/

open scoped Manifold ContDiff
open Real Metric

namespace Published2.Links.MeridianDisc

variable {n : ℕ}

/-- A map is a meridian disc of a component of a link, in the sense of the proofs, exactly when it
parametrizes a meridian disk at some point of the component. -/
theorem isMeridianDisc_toPeriodOne_iff {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {i : Fin n} {η : ℂ → EuclideanSpace ℝ (Fin 3)} :
    K.toPeriodOne.IsMeridianDisc i η ↔ ∃ (t : ℝ) (v : TangentSpace (𝓡 3) (K i t))
      (D : SingularInstanton.MeridianDisk K i t v), D.toFun = η := by
  have hc : (2 * π : ℝ) ≠ 0 := by positivity
  have hK : ∀ t, deriv (K.toPeriodOne.curve i) t = (2 * π) • deriv (K i) (2 * π * t) := fun t =>
    Knot.Link.deriv_curve_comp_const_mul (K i) _ t
  have hv : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ) = deriv (K i) t := fun t => by
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ (K i) t 1 = _
    exact fderiv_apply_one_eq_deriv
  constructor
  · rintro ⟨h1, h2, h3, ⟨t, h4, h5⟩, h6⟩
    refine ⟨2 * π * t, fderiv ℝ η 0 1, ⟨η, h1.contMDiff, fun w hw => ?_, h3, h4,
      fun w hw j s h => ?_, fun w h => ?_, ?_⟩, rfl⟩
    · rw [mfderiv_eq_fderiv]
      exact h2 w (mem_closedBall_zero_iff.2 hw)
    · by_contra hw0
      refine h6 w (mem_closedBall_zero_iff.2 hw) hw0 ?_
      rw [Knot.Link.image_toPeriodOne, h]
      exact K.apply_mem_carrier j s
    · rw [mfderiv_eq_fderiv, hv] at h
      refine h5 ((2 * π : ℝ) • w) ?_
      rw [map_smul, hK]
      exact congrArg _ h
    · rw [mfderiv_eq_fderiv]
      rfl
  · rintro ⟨t, v, D, rfl⟩
    have hd : ∀ w, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.toFun w = fderiv ℝ D.toFun w := fun w =>
      mfderiv_eq_fderiv
    refine ⟨D.contMDiff.contDiff, fun z hz => ?_, D.injOn, ⟨t / (2 * π), ?_, fun z h => ?_⟩,
      fun z hz h0 h => h0 ?_⟩
    · rw [← hd]
      exact D.mfderiv_injective (mem_closedBall_zero_iff.1 hz)
    · refine D.apply_zero.trans ?_
      rw [Knot.Link.toPeriodOne_curve, mul_div_cancel₀ t hc]
    · rw [hK, mul_div_cancel₀ t hc] at h
      refine D.mfderiv_ne ((2 * π : ℝ)⁻¹ • z) ?_
      rw [hv]
      refine (congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A ((2 * π : ℝ)⁻¹ • z))
        (hd 0)).trans ?_
      rw [map_smul, h, inv_smul_smul₀ hc]
    · rw [Knot.Link.image_toPeriodOne] at h
      obtain ⟨j, s, hs⟩ := Knot.Link.mem_carrier.1 h
      exact D.eq_zero_of_apply_eq (mem_closedBall_zero_iff.1 hz) hs.symm

/-- A map is a meridian disc of a component of a link of period one, in the sense of the proofs,
exactly when it parametrizes a meridian disk of the link, run once in the time `2π`, at some point
of the component. -/
theorem isMeridianDisc_iff {M : Canon.Link} {i : Fin M.numComponents}
    {η : ℂ → EuclideanSpace ℝ (Fin 3)} :
    M.IsMeridianDisc i η ↔ ∃ (t : ℝ)
      (v : TangentSpace (𝓡 3) (Knot.Link.ofPeriodOne M (Equiv.refl _) i t))
      (D : SingularInstanton.MeridianDisk (Knot.Link.ofPeriodOne M (Equiv.refl _)) i t v),
      D.toFun = η := by
  have hi : (Knot.Link.ofPeriodOne M (Equiv.refl _)).toPeriodOne.curve i = M.curve i :=
    funext fun t => congrArg (M.curve i) (inv_mul_cancel_left₀ (by positivity) t)
  have hM := congrArg Canon.Link.image (Knot.Link.toPeriodOne_ofPeriodOne M)
  rw [← isMeridianDisc_toPeriodOne_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, hi ▸ h4, hM ▸ h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, hi ▸ h4, hM ▸ h5⟩

end Published2.Links.MeridianDisc
