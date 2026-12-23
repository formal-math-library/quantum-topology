/-
Admissible doubly pointed diagrams of knots from flows through them.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AdmissibleKnotDiagram
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramExistence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.PeriodicHomology

/-!
# Admissible doubly pointed diagrams of null-homologous knots

A flow of positive genus which carries a null-homologous knot gives a doubly pointed diagram of
the knot that is admissible for the basepoint at which the knot leaves the lower handlebody: the
nice diagram is admissible for the two basepoints, and periodic domains have equal multiplicities
at them.

## Main results

* `FloerAnalysis.Diag.exists_isKnotDiagramOf_of_carriesKnot`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Diag

open _root_.FloerAnalysis _root_.FloerAnalysis.Diag
open Canon

/-- A flow of positive genus through a null-homologous knot gives an admissible doubly pointed
diagram of the knot, of the genus of the flow. -/
theorem exists_isKnotDiagramOf_of_carriesKnot {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (K : Knot.Link (𝓡 3) M 1) (hK : K.IsNullHomologous)
    {F : HeegaardFlow N}
    (hF : F.toLinearZeroFlow.CarriesKnot ((K.mapDiffeo Φ.symm).toCircle 0))
    (hg : 0 < (F.zeros 1).card) :
    ∃ (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.k = 1 ∧ D.genus = (F.zeros 1).card ∧ D.IsKnotDiagramOf o z K ∧ D.IsAdmissible := by
  obtain ⟨g, X, _, _, _, _, _, _, oX, C, H₁, H₂, a, b, w, z, rfl, h, -, hd, hA⟩ :=
    exists_smoothKnotDiagram_of_carriesKnot o Φ K hF
  exact h.exists_isKnotDiagramOf hg hd
    (isAdmissibleDiagram_of_isNullHomologous hd hK hA (Or.inl ⟨0, rfl⟩))

end FurtherProofs.RationalSurgery.FloerAnalysis.Diag

end
