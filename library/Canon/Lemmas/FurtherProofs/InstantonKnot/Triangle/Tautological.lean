/-
The tautological line over the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.PlaneChart

/-!
# The tautological line

A point of the projective plane is a line in `ℂ³`.  The projections onto these lines are smooth.

## Main definition

* `FurtherProofs.InstantonKnot.Circuit.tautological`: the projections.
-/

open scoped Manifold
open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane

namespace FurtherProofs.InstantonKnot.Circuit

/-- The projection onto the line which is a point of the projective plane. -/
noncomputable def tautological (p : ProjectivePlane) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => pairing p (i, j)

theorem isLineField_tautological : IsLineField (𝓡 4) tautological where
  contMDiff i j := contMDiff_pairing i j
  exists_projectsOnto p := by
    obtain ⟨x, hx, rfl, h⟩ := exists_unit p
    refine ⟨x, ?_, fun i j => pairing_mk hx h i j⟩
    simp only [Complex.mul_conj']
    exact_mod_cast h

end FurtherProofs.InstantonKnot.Circuit
