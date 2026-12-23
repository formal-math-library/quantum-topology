/-
Reduction of the braid detection by sutured Khovanov homology to tangles of arcs.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.ClosureExists
import Canon.Lemmas.FloerLinks.GrigsbyNi.Parity.ClosedComponent
import Canon.Lemmas.Knot.TangleClosure.Existence

/-!
# Braid detection reduces to string links

An upward oriented tangle with sutured Khovanov homology of rank one has no closed components, so
it is enough to recognise braids among the string links.  The empty string link is a braid, which
gives the case of no strands.

## Main results

* `FloerLinks.GrigsbyNi.braidDetection_of_stringLink`: the reduction.
* `FloerLinks.GrigsbyNi.braidDetection_zero`: the theorem for tangles without strands.
-/

open KhovanovB Knot

namespace FloerLinks

namespace GrigsbyNi

/-- **Braids are detected among all tangles once they are detected among string links**: an
upward oriented tangle with matched ends has a closure diagram, and if rank one homology makes
every string link on `n` strands a braid up to isotopy rel boundary, it does so for every
tangle on `n` strands. -/
theorem braidDetection_of_stringLink {n c : ℕ} (T : BalancedTangle n c) (hT : T.IsUpwardOriented)
    (hP : T.HasMatchedEnds)
    (hstring : ∀ S : BalancedTangle n 0, S.IsUpwardOriented → S.HasMatchedEnds →
      ∀ A : Diagram.AnnularPD, S.IsClosureDiagram A →
        Module.finrank (ZMod 2) (tangleSKh (ZMod 2) n A) = 1 →
          ∃ B : BalancedTangle n 0, B.IsBraid ∧ S.IsotopicRelBoundary B) :
    (∃ A : Diagram.AnnularPD, T.IsClosureDiagram A) ∧
      ∀ A : Diagram.AnnularPD, T.IsClosureDiagram A →
        Module.finrank (ZMod 2) (tangleSKh (ZMod 2) n A) = 1 →
          ∃ B : BalancedTangle n c, B.IsBraid ∧ T.IsotopicRelBoundary B := by
  refine ⟨exists_isClosureDiagram hT hP, fun A hA h => ?_⟩
  obtain rfl := eq_zero_of_finrank_tangleSKh_eq_one T A hA (ZMod 2) h
  exact hstring T hT hP A hA h

/-- **Braid detection for tangles without strands**: such a tangle with rank one homology is
empty, hence a braid. -/
theorem braidDetection_zero {c : ℕ} (T : BalancedTangle 0 c) (hT : T.IsUpwardOriented)
    (hP : T.HasMatchedEnds) :
    (∃ A : Diagram.AnnularPD, T.IsClosureDiagram A) ∧
      ∀ A : Diagram.AnnularPD, T.IsClosureDiagram A →
        Module.finrank (ZMod 2) (tangleSKh (ZMod 2) 0 A) = 1 →
          ∃ B : BalancedTangle 0 c, B.IsBraid ∧ T.IsotopicRelBoundary B :=
  braidDetection_of_stringLink T hT hP fun S _ _ _ _ _ =>
    ⟨S, ⟨fun u _ => by simp [BalancedTangle.carrier], fun i => i.elim0, fun j => j.elim0⟩,
      BalancedTangle.IsotopicRelBoundary.refl S⟩

end GrigsbyNi

end FloerLinks
