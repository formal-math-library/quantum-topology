import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Position
import Canon.Published3.Knot.HeightFunction

/-!
# The number of maxima of a height function on a knot of period one

The proof on bridge spheres counts the maxima of a height function along a knot of period one by
the points of the circle of parameters, `Canon.BridgeSphere.maxima`.  The official number
`Published3.numMaxima` counts the points of a knot of period `2π`, and is infinite where there are
infinitely many.  The two agree under the change of parameter `t ↦ 2πt` whenever there are finitely
many maxima; otherwise the first number is `0`.

## Main results

* `Published3.Links.RadialMaxima.encard_peaks_eq`
* `Published3.Links.RadialMaxima.maxima_eq`
-/

open Real Set
open scoped Manifold

namespace Published3.Links.RadialMaxima

/-- A function of a rescaled parameter has a local maximum where the function itself has one at the
rescaled parameter. -/
theorem isLocalMax_comp_mul_iff (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    IsLocalMax (fun s => f (c * s)) t ↔ IsLocalMax f (c * t) := by
  refine ⟨fun h => ?_, fun h => h.comp_continuous (g := fun u : ℝ => c * u)
    (continuous_const.mul continuous_id).continuousAt⟩
  rw [← inv_mul_cancel_left₀ hc t] at h
  have h' := h.comp_continuous (g := fun u : ℝ => c⁻¹ * u)
    (continuous_const.mul continuous_id).continuousAt
  simpa only [Function.comp_def, mul_inv_cancel_left₀ hc] using h'

/-- The maxima of a function along a knot of period one, counted on the circle of parameters, are
as many as on the same curve run with period `2π`. -/
theorem encard_peaks_eq (h : EuclideanSpace ℝ (Fin 3) → ℝ) (K : Canon.Knot) :
    (Canon.peaks fun t => h (K.curve t)).encard =
      numMaxima h (Knot.Link.ofPeriodOne K.1 (finCongr K.2.symm)) := by
  have hc : (2 * π)⁻¹ ≠ 0 := by positivity
  have hK : ∀ t, Knot.Link.ofPeriodOne K.1 (finCongr (K.2 : K.1.numComponents = 1).symm) 0 t =
      K.curve ((2 * π)⁻¹ * t) := fun t => by rw [Knot.Link.ofPeriodOne_apply, K.curve_apply]
  have hinj : Function.Injective K.periodic_curve.lift := fun a b => by
    induction a using QuotientAddGroup.induction_on
    induction b using QuotientAddGroup.induction_on
    exact fun e => K.coe_eq_of_curve_eq e
  rw [← hinj.encard_image, numMaxima]
  simp only [hK, isLocalMax_comp_mul_iff (fun s => h (K.curve s)) hc]
  congr 1
  ext p
  constructor
  · rintro ⟨-, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨2 * π * t, congrArg K.curve (inv_mul_cancel_left₀ (by positivity) t),
      by rwa [inv_mul_cancel_left₀ (by positivity)]⟩
  · rintro ⟨t, rfl, ht⟩
    exact ⟨_, ⟨_, ht, rfl⟩, rfl⟩

/-- The number of maxima of a position is the official number of maxima of its height on the same
curve run with period `2π`, or `0` if that is infinite. -/
theorem maxima_eq (φ : Canon.AmbientIsotopy) (K : Canon.Knot) :
    Canon.BridgeSphere.maxima φ K = (numMaxima (Canon.BridgeSphere.radialHeight φ)
      (Knot.Link.ofPeriodOne K.1 (finCongr K.2.symm))).toNat :=
  congrArg ENat.toNat (encard_peaks_eq _ K)

end Published3.Links.RadialMaxima
