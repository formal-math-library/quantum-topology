/-
A bundle which is odd on a sphere has no instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.OddSphere
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# Homology of bundles that are odd on a sphere

A closed oriented three-manifold has an oriented frame.  So if the bundle is odd on a sphere, then
some auxiliary data have no homology.

## Main result

* `FurtherProofs.InstantonKnot.exists_subsingleton_homology`: such data exist.
-/

open InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

/-- **If the bundle is odd on a sphere, there is no homology** for some auxiliary data. -/
theorem exists_subsingleton_homology {A : Marked} (hA : IsOddSurface A.curve A.surface 0) :
    ∃ (a : FloerData A.orientation A.curve) (d : OrientationData a), Subsingleton d.homology :=
  have ⟨f⟩ := SurgeryFrame.nonempty_orientedFrame A.orientation
  exists_subsingleton_homology_of_orientedFrame hA f

end FurtherProofs.InstantonKnot
