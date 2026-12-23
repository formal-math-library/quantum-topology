/-
The linearised Seiberg-Witten operator on functions and on the Sobolev space.
-/
import Canon.Lemmas.Manifold.FrameHodge.Operator
import Canon.Lemmas.SeibergWitten.Generic.GaugeKernel
import Canon.SeibergWitten.Linearization

/-!
# The linearised Seiberg-Witten operator on functions

`SeibergWitten.linearizedValue he u f b` applies the linearised Seiberg-Witten operator of the
configuration `f` to a function `b` with values in the triples of a spinor, a one-form and a
function, with its derivatives along the frame.  The official `SeibergWitten.linearization he u ψ a`
is the operator of the configuration of the spinor `ψ` and the one-form `a` on the Sobolev space of
the triples with weak derivatives, with values in classes modulo null sets.

## Main results

* `Published2.Links.SeibergWitten.linearization_eq_linearizedValue`: the two agree on every function
  whose derivatives along the frame are its weak derivatives.
* `Published2.Links.SeibergWitten.linearization_smoothJet`: so they agree on the smooth triples on a
  compact manifold.
-/

open Set Quaternion Manifold MeasureTheory Filter
open _root_.SeibergWitten
open scoped Manifold ContDiff

namespace Published2.Links.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (f : M → ℍ[ℝ] × (Fin 3 → ℝ))

/-- **The linearised operators agree**: for every configuration `f` and every element `J` of the
Sobolev space that consists of a function `b` and its derivatives along the frame, the official
operator sends `J` to the class of `linearizedValue he u f b`. -/
theorem linearization_eq_linearizedValue {b : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    {J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = (b x, fun i => frameDeriv e i b x)) :
    linearization he u (fun x => (f x).1) (fun x => (f x).2) J =
      (linearizedValue he u f b : (ae (frameVolume e)).Germ _) := by
  refine Germ.coe_eq.2 ?_
  filter_upwards [hJ] with x hx
  rw [Submodule.subtype_apply, hx]
  rfl

/-- On a compact manifold the official operator sends the element of the Sobolev space of a smooth
triple `b` to the class of `linearizedValue he u f b`. -/
theorem linearization_smoothJet [T2Space M] [CompactSpace M] {b : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hb : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ b) :
    linearization he u (fun x => (f x).1) (fun x => (f x).2) (FrameHodge.smoothJet he hb) =
      (linearizedValue he u f b : (ae (frameVolume e)).Germ _) :=
  linearization_eq_linearizedValue he u f (FrameHodge.coeFn_smoothJet he hb)

end Published2.Links.SeibergWitten
