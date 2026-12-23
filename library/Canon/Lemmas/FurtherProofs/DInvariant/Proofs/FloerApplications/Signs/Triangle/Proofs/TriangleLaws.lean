import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Nonempty
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Laws
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSystem
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.Exists

/-!
# The systems of tamed triangles

With the orientation of the determinant lines the laws of splicing give systems of orientations on
every closed surface.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.hasTamedTriangleSystems`: systems on every closed
  surface.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

open _root_.FarFloer.Signs

/-- **Systems on every closed surface.** -/
theorem hasTamedTriangleSystems : HasTamedTriangleSystems := by
  refine hasTamedTriangleSystems_of_laws fun S _ _ _ _ _ d a b c hd s hs hins => ?_
  obtain ⟨sgn, hsgn⟩ := exists_isTriangleSignSystem hs hins
  exact ⟨sgn, fun F hF => ⟨exists_triangleDeterminantOrientation hF hsgn.isModelSign,
    hasTriangleGlueLaws hF hs hsgn⟩⟩

end FurtherProofs.DInvariant.FarFloer.Signs

end
