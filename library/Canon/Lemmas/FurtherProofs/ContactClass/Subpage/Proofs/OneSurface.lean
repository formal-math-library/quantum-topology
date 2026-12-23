/-
Two diagrams on one surface with a common free page: moves carry the classes on the middles.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.MovedPage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.PageFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.Pushed
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.StabilisedClasses
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.CarriedClasses
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Proofs.Chain

/-!
# Diagrams on one surface with a common free page

Two diagrams on one surface with a common free page follow one frame, whose windows are about the
middles of the strips.  So moves on the surface carry the classes on the middles at the one vertex
to those at the other, and carrying these classes follows the page.

## Main results

* `FurtherProofs.ContactClass.HasFreePage.carriesClasses`: the classes are carried.
* `FurtherProofs.ContactClass.followsPage`: carrying the classes follows the page.
-/

open FloerAnalysis HeegaardFloer
open scoped ENNReal

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ : Type*} [Nonempty κ] {Q : Set X.carrier}
  {G : κ → ℂ → X.carrier}

/-- **Two diagrams on one surface with a common free page**: moves carry the classes on the middles
of the strips. -/
theorem HasFreePage.carriesClasses {n n' : FloerVertex X Flavour.hat s}
    (h : HasFreePage n.diagram Q G) (h' : HasFreePage n'.diagram Q G)
    (hb : n'.diagram.lowerBody = n.diagram.lowerBody) :
    CarriesClasses n (middles n.diagram G) n' (middles n'.diagram G) := by
  obtain ⟨-, -, j, -, -, -, hj, -⟩ := h.exists_isPage
  have : Finite κ := Finite.of_injective j hj
  have hg : 0 < n.diagram.genus := by
    have := (j (Classical.arbitrary κ)).2
    omega
  obtain ⟨Z, Ψ, hΨ, hZ, h₁, h₂, h₁', h₂', hm, hm', -⟩ := h.exists_isFrame h' hb
  rw [← show _ = middles n.diagram G from Set.ext fun x => forall_congr' (hm x),
    ← show _ = middles n'.diagram G from Set.ext fun x => forall_congr' (hm' x)]
  exact carriesClasses_of_reflTransGen (reflTransGen_leadsAlong hg hb hΨ hZ h₁ h₂ h₁' h₂').1

/-- **Carrying the classes on the middles follows the page.** -/
theorem followsPage : FollowsPage Q G fun n n' : FloerVertex X Flavour.hat s =>
    CarriesClasses n (middles n.diagram G) n' (middles n'.diagram G) ∧
      CarriesClasses n' (middles n'.diagram G) n (middles n.diagram G) where
  symm := And.symm
  trans h h' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩
  surface h h' e := ⟨h.carriesClasses h' e, h'.carriesClasses h e.symm⟩
  diffeomorphism {n d} hs hd hG := carriesClasses_of_matchesMiddles (m := n.pushEquiv hs)
    (.diffeomorphism d hd _ (n.isTautologicalMap_pushEquiv hs)) fun h => by
      rw [show middles (n.push d hs).diagram G = middles n.diagram G from middles_carriedDiagram hG]
      exact (isVertexClassOn_pushEquiv_iff hs _ h).symm
  stabilisation {n _ _} hn hP := fun ⟨hzm, hz, hdisj, hnear, hadm, hgen, _, hε⟩ => by
    have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    obtain ⟨ε, n', hd, J', hn', hst, hlong, hJ⟩ := hε.exists
    have hr := FloerTheory.GenericPaths.isRegular_of_mem hd n'.mem_generic
    obtain ⟨T, L, hL, hreg⟩ := FloerTheory.ContinuationEdge.exists_isRegularStripFamily' n'.diagram hd
      hJ.1 hJ.2 hr.1 hr.2
    obtain ⟨m, hm, hmG⟩ := exists_matchesMiddles_stabilisation hlong hL hreg hn.toHasPage
      (hP n' hn').toHasPage
    exact ⟨n', hn', carriesClasses_of_matchesMiddles
      (.stabilisation _ hadm hgen ε J' hst hlong m hm) hmG⟩

end FurtherProofs.ContactClass
