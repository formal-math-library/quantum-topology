/-
The moves of numbered pointed diagrams and the official Heegaard moves of diagrams of links.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Steps
import Canon.Lemmas.Links2.Proofs.LinkFloer.Grading
import Canon.Published2.LinkFloer.Moves

/-!
# Heegaard moves of numbered diagrams

The proofs move pointed diagrams with numbered pairs of basepoints and keep the numbers. When the
further points of the two diagrams are a second family of basepoints, so that they are diagrams of
links, each of these moves is the official one.

## Main results

* `Published2.Links.LinkFloerDiagram.areDiffeomorphic_iff`: diffeomorphisms.
* `Published2.Links.LinkFloerDiagram.isIsotopic_iff`: isotopies.
* `Published2.Links.LinkFloerDiagram.isHandleslide_iff`: handleslides.
* `Published2.Links.LinkFloerDiagram.isStabilisation_iff`: stabilisations.
* `Published2.Links.LinkFloerDiagram.isMove_iff`: all moves.
-/

open Set FloerAnalysis FloerAnalysis.Link
open scoped Manifold ContDiff
open Published2.LinkFloer (LinkDiagram)

namespace Published2.Links.LinkFloerDiagram

variable {k : ℕ} {P Q : LinkPointed k} (hP : HasSecondFamily P) (hQ : HasSecondFamily Q)

/-- A map matches the numbered basepoints of two diagrams of links in the official sense exactly
when it matches the numbered pairs of the proofs. -/
theorem matchesBasepoints_iff {f : P.D.Surface → Q.D.Surface} :
    LinkDiagram.MatchesBasepoints (numbered P hP) (numbered Q hQ) f ↔ P.Matches Q f :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

/-- **Diffeomorphisms.** Two numbered diagrams of links are diffeomorphic in the sense of the proofs
exactly when they are in the official sense. -/
theorem areDiffeomorphic_iff :
    P.AreDiffeomorphic Q ↔ LinkDiagram.AreDiffeomorphic (numbered P hP) (numbered Q hQ) := by
  refine exists_congr fun e => and_congr ?_ (matchesBasepoints_iff hP hQ).symm
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [← P.range_w, ← Q.range_w]

/-- **Isotopies.** Two numbered diagrams of links are isotopic in the sense of the proofs exactly
when they are in the official sense. -/
theorem isIsotopic_iff :
    P.IsIsotopic Q ↔ LinkDiagram.IsIsotopic (numbered P hP) (numbered Q hQ) := by
  refine exists_congr fun e => and_congr (matchesBasepoints_iff hP hQ).symm ?_
  rw [← Q.range_w]

/-- **Handleslides.** A numbered diagram of a link is found from another one by a handleslide in the
sense of the proofs exactly when it is in the official sense. -/
theorem isHandleslide_iff :
    P.IsHandleslide Q ↔ LinkDiagram.IsHandleslide (numbered P hP) (numbered Q hQ) := by
  refine exists_congr fun e => and_congr (matchesBasepoints_iff hP hQ).symm ?_
  rw [← Q.range_w]

/-- **Stabilisations.** A numbered diagram of a link is a stabilisation of another one in the sense
of the proofs exactly when it is in the official sense. -/
theorem isStabilisation_iff :
    P.IsStabilisation Q ↔ LinkDiagram.IsStabilisation (numbered P hP) (numbered Q hQ) := by
  constructor
  · rintro ⟨p, a, b, c, f, hp, hc, hs, ht, hf, hf', ho, hl, hu, hm⟩
    refine ⟨p, f, ⟨?_, hs, hm.image_range_z, ?_, hf, hf', ho, a, b, ⟨c, hc⟩, ht, hl, hu⟩,
      (matchesBasepoints_iff hP hQ).2 hm⟩
    · rwa [← P.range_w] at hp
    · exact (congrArg _ P.range_w).trans (hm.image_range_w.trans Q.range_w.symm)
  · rintro ⟨p, f, ⟨hp, hs, -, -, hf, hf', ho, a, b, ⟨c, hc⟩, ht, hl, hu⟩, hm⟩
    refine ⟨p, a, b, c, f, ?_, hc, hs, ht, hf, hf', ho, hl, hu, (matchesBasepoints_iff hP hQ).1 hm⟩
    rw [← P.range_w]
    exact hp

/-- **Heegaard moves.** The moves of the proofs between numbered diagrams are the official Heegaard
moves, for all diagrams whose further points are a second family of basepoints, that is for all
numbered diagrams of links. -/
theorem isMove_iff : P.IsMove Q ↔ LinkDiagram.IsMove (numbered P hP) (numbered Q hQ) :=
  or_congr (areDiffeomorphic_iff hP hQ) (or_congr (isIsotopic_iff hP hQ)
    (or_congr (isHandleslide_iff hP hQ) (or_congr (isStabilisation_iff hP hQ)
      (isStabilisation_iff hQ hP))))

end Published2.Links.LinkFloerDiagram
