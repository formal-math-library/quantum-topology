import Canon.Lemmas.FloerAnalysis.BP.Proofs.SphereInduction
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.SphereKnotDiagram

/-!
# Moves between the diagrams of a knot in the three-sphere

The proofs use the statement `FloerAnalysis.BP.KnotsConnected` about the doubly pointed diagrams of
a knot in the three-sphere.  It is what the theorem of the library on moves between pointed
diagrams, `FloerAnalysis.moves_connect_pointed_diagrams`, says about knots in this manifold.

## Main result

* `knotsConnected_iff`: the statement is this part of the theorem.
-/

open FloerAnalysis Set
open scoped Manifold

namespace Published2.Links.FloerAnalysis

/-- **The statement is that of the theorem for the three-sphere**: any two admissible doubly pointed
diagrams of a null-homologous knot are joined by admissible moves.  In the three-sphere every knot
is null-homologous. -/
theorem knotsConnected_iff : BP.KnotsConnected ↔
    ∀ K : Knot.Link (𝓡 3) BP.ThreeSphere 1, K.IsNullHomologous →
      ∀ (D D' : PointedDiagram) (z : Fin D.k → D.Surface) (z' : Fin D'.k → D'.Surface),
        D.k = 1 → D'.k = 1 → D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K →
          D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K →
            D.IsAdmissible → D'.IsAdmissible →
              D.AreJoinedByAdmissibleMoves (range z) D' (range z') := by
  have : SimplyConnectedSpace BP.ThreeSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact ⟨fun h K _ => h K, fun h K => h K (Diag.isNullHomologous_of_simplyConnectedSpace K)⟩

end Published2.Links.FloerAnalysis
