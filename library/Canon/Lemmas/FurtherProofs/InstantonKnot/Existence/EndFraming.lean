/-
The generators of instanton homology have orientations.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.EndOperators

/-!
# Orientations of the generators

The operator that orients a critical connection has a framing.  So its determinant line has an
orientation.

## Main result

* `FurtherProofs.InstantonKnot.exists_orientationData`: the orientations for a unit field.
-/

open scoped Manifold ContDiff
open InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M}

/-- **Orientation data exist** for each unit field. -/
theorem exists_orientationData (a : FloerData o w) (ξ : UnitField a.metric) :
    ∃ d : OrientationData a, d.field = ξ := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  choose b hb using fun x : a.CriticalClass => Official.exists_isFraming_endOperator a.isOriented
    (fun i => (a.isPositive i).1) ξ (π := a.perturbation) (L := x.out.1.spin) x.out.1.isConnection
  exact ⟨⟨ξ, fun x => ⟨x.out, x.out_eq⟩, fun x => Quot.mk _ ⟨b x, hb x⟩⟩, rfl⟩

end FurtherProofs.InstantonKnot
