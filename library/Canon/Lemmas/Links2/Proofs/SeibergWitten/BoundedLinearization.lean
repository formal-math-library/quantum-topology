/-
The linearised monopole operator of a bounded configuration.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndOperator
import Canon.SeibergWitten.Linearization

/-!
# The linearised operator of a bounded configuration

On a framed three-manifold without boundary the official operator `SeibergWitten.linearization` of a
configuration takes values in classes of functions.  When the part of order zero of the operator is
essentially bounded, its values are square integrable, and it is the bounded operator
`SeibergWitten.Cylinder.boundedLinearization`.

## Main results

* `Published2.Links.SeibergWitten.linearization_eq`: the two operators are equal.
* `Published2.Links.SeibergWitten.germOperator_tripleEquiv_injective`: no information is lost in the
  comparison.
-/

open scoped Manifold ContDiff ENNReal
open Set Quaternion Manifold MeasureTheory Filter
open SeibergWitten SeibergWitten.Cylinder

noncomputable section

namespace Published2.Links.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [BoundarylessManifold I M] in
/-- Two square integrable functions with one class of values are equal. -/
theorem germOperator_tripleEquiv_injective : Function.Injective
    (germOperator (frameVolume e) fun _ => tripleEquiv.symm.toLinearMap) := fun f g h => by
  refine Lp.ext ?_
  filter_upwards [Germ.coe_eq.mp h] with x hx
  exact tripleEquiv.symm.injective hx

/-- **The linearised operator of a bounded configuration.**  Let `c = (ψ, a)` be a configuration on
a framed three-manifold without boundary for which the part of order zero of the linearised operator
is essentially bounded.  Then `SeibergWitten.Cylinder.boundedLinearization`, followed by the
inclusion of the square integrable classes into all classes of functions, is the official operator
`SeibergWitten.linearization`. -/
theorem linearization_eq (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : M → ℍ[ℝ] × (Fin 3 → ℝ)) (h : MemLp (linearizationField he u c) ∞ (frameVolume e)) :
    linearization he u (fun x => (c x).1) (fun x => (c x).2) =
      (germOperator (frameVolume e) fun _ => tripleEquiv.symm.toLinearMap).comp
        (boundedLinearization he u c h).toLinearMap := by
  refine LinearMap.ext fun J => Germ.coe_eq.mpr ?_
  filter_upwards [coeFn_boundedLinearization h J] with x hx
  exact ((congrArg tripleEquiv.symm hx).trans (tripleEquiv.symm_apply_apply _)).symm

end Published2.Links.SeibergWitten
