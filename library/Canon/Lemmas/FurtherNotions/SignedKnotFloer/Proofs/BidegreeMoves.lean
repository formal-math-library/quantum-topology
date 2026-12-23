/-
Lemmas only: all moves of rigid marked diagrams keep the groups of all bidegrees.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.HatSignedEnds
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Moves
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedEnds
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.BidegreeGroups
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.DualBidegrees
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.ModelBidegrees
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.TriangleBidegrees

/-!
# Moves and the groups of all bidegrees

The moves of rigid marked diagrams join them by triangles, and diagrams joined by triangles whose
circles span have the same groups of all pairs of a degree and a level.  So the groups of the signed
complex that meets neither kind of marked points, with the relative degrees and levels, do not
change along the moves of diagrams whose circles span.

## Main results

* `FurtherNotions.SignedKnotFloer.hasSameBidegreeGroups_of_areJoinedByTriangles`: diagrams joined by
  triangles.
* `FurtherNotions.SignedKnotFloer.isKeptByRigidMoves_hasBidegreeGroups`: all moves.
-/

open FloerAnalysis FloerAnalysis.BP FarFloer FarFloer.Signs

noncomputable section

namespace FurtherNotions.SignedKnotFloer

/-- Having the same groups of all pairs composes. -/
theorem HasSameBidegreeGroups.trans {P Q R : MarkedDiagram} (h : HasSameBidegreeGroups P Q)
    (h' : HasSameBidegreeGroups Q R) : HasSameBidegreeGroups P R := fun hP =>
  ⟨(h' (h hP).1).1, CarriesBidegrees.trans (h hP).2 (h' (h hP).1).2⟩

/-- **Diagrams joined by triangles have the same groups of all pairs**, in both directions. -/
theorem hasSameBidegreeGroups_of_areJoinedByTriangles {P Q : MarkedDiagram}
    (h : AreJoinedByTriangles P Q) : HasSameBidegreeGroups P Q ∧ HasSameBidegreeGroups Q P := by
  induction h with
  | diffeomorphic hP hQ h =>
    exact ⟨hasSameBidegreeGroups_of_areDiffeomorphic _ _ hP hQ h,
      hasSameBidegreeGroups_of_areDiffeomorphic _ _ hQ hP (MOV.areDiffeomorphic_symm h)⟩
  | triangles ha hb hc hab hbc hac hQ hP hθb hθc hθ A A' hmap =>
    exact hasSameBidegreeGroups_of_triangles ha hb hc hab hbc hac hQ hP hθb hθc hθ A A' hmap
  | dual hP hQ _ ih =>
    exact ⟨hasSameBidegreeGroups_of_dual _ _ hP hQ ih.1,
      hasSameBidegreeGroups_of_dual _ _ hQ hP ih.2⟩
  | model hR c hc hdis hz hw z₁ hz₁ hR₁ => exact hasSameBidegreeGroups_model hR hz hw hz₁ hR₁
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩

/-- **All moves keep the groups of all bidegrees** of rigid diagrams whose circles span. -/
theorem isKeptByRigidMoves_hasBidegreeGroups (M : ℤ × ℤ → Type) [∀ b, AddCommGroup (M b)] :
    IsKeptByRigidMoves (HasBidegreeGroups M) := fun _ _ hP hQ h _ =>
  have hjoin := areJoinedByTriangles_of_moves hasSignedEnds Based.hasHatSignedEnds hP hQ h
  hasBidegreeGroups_iff (hasSameBidegreeGroups_of_areJoinedByTriangles hjoin).1
    (hasSameBidegreeGroups_of_areJoinedByTriangles hjoin).2

end FurtherNotions.SignedKnotFloer

end
