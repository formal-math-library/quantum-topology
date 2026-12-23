/-
The equation without terms is that of a cylinder on ends without terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylindrical
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum

/-!
# Ends without terms

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isCylindrical_zero`: the equation without
  terms is that of a cylinder on ends without terms.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Metric TopologicalSpace Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

section Zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The equation without terms is that of a cylinder on ends without terms. -/
theorem QuaternionBundle.Ends.isCylindrical_zero {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J}
    {ε : κ → ℝ} (W : F.Ends N ε) (hN : ∀ k, (N k).term = 0) {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] : ((0 : Perturbation F).family Λ).IsCylindrical W where
  posDef _ _ := .one
  isAdapted := by
    refine ⟨0, fun k A _ t y _ => ?_⟩
    show 0 = liftForm ((N k).term.toFun _ y)
    rw [hN k]
    exact PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
  exists_isLocalOver := ⟨0, Perturbation.isLocalOver_zero, Empty.rec⟩

end Zero

end FurtherProofs.InstantonKnot
