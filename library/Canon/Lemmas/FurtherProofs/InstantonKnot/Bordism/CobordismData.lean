/-
Data with unique continuation on a cobordism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OfEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Continuation

/-!
# Data with unique continuation on a cobordism

The metrics and terms of equations with unique continuation do not depend on the names of the ends.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.continuationData_ofCobordism`
-/

open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {K K' : FloerSlice}

/-- **The ends of a cobordism** have the same data with unique continuation. -/
theorem continuationData_ofCobordism (W : F.Cobordism (fun _ : Fin 1 => K.datum) fun _ : Fin 1 =>
    K'.datum) (R : ℝ) : (ofCobordism W).continuationData R = W.continuationData R := by
  have h (Z : M → Set M) : (ofCobordism W).SeesSlices Z R ↔ W.SeesSlices Z R := by
    refine forall₃_congr fun x y _ => iff_congr Iff.rfl ?_
    rw [Sum.exists, Sum.exists, Unique.exists_iff, Unique.exists_iff, Unique.exists_iff,
      Unique.exists_iff]
    rfl
  ext z
  exact and_congr Iff.rfl (exists_congr fun Z => and_congr (h Z) Iff.rfl)

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
