/-
Skein triples of oriented link diagrams: the two codes agree.
-/
import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Lemmas.Links3.Proofs.Diagram.OrientedCrossing

/-!
# Skein triples of the two codes of link diagrams

An official code `Diagram.PD` with an orientation is written as a code `Canon.LinkDiagram` by
`Diagram.PD.toLinkDiagram`.  Crossing changes and the smoothings that respect the orientation are
the same in the two codes, so the skein triples are the same.

## Main results

* `Published3.Links.SkeinTriple.isSkeinTriple_toLinkDiagram_iff`: the skein triples that begin with
  an official code.
* `Published3.Links.SkeinTriple.isSkeinTriple_iff`: the skein triples that begin with a planar code
  `Canon.LinkDiagram`.
-/

namespace Published3.Links.SkeinTriple

open Diagram Diagram.PD

/-- The smoothings of a crossing that respect the orientation agree, whatever directions the circles
without crossings have. -/
theorem toLinkDiagram_resolve {P : PD} {o : P.Orientation} {c : P.Crossing}
    {o' : (P.resolve c (P.orientedState o c)).Orientation}
    (h : ∀ x, o'.out x = o.out (P.resolveDart c (P.orientedState o c) x)) :
    (P.resolve c (P.orientedState o c)).toLinkDiagram o' = (P.toLinkDiagram o).smooth c := by
  obtain ⟨out, h₁, h₂, l⟩ := o'
  obtain rfl : out = fun x => o.out (P.resolveDart c (P.orientedState o c) x) := funext h
  exact OrientedCrossing.toLinkDiagram_smoothCrossing ⟨P, o⟩ c

/-- A crossing has sign `1` exactly when it is positive in the other code. -/
theorem sign_eq_one_iff {P : PD} {o : P.Orientation} {c : P.Crossing} :
    P.sign o c = 1 ↔ P.isPositiveAt o c = true := by
  rw [sign_eq_ite_isPositiveAt]
  cases P.isPositiveAt o c <;> simp

/-- **The skein triples agree**: the triples whose first diagram is an official code, written in
the other code, are the skein triples of official codes written in the other code. -/
theorem isSkeinTriple_toLinkDiagram_iff {X : Σ D : PD, D.Orientation} {Dm D₀ : Canon.LinkDiagram} :
    (X.1.toLinkDiagram X.2).IsSkeinTriple Dm D₀ ↔ ∃ Y Z : Σ D : PD, D.Orientation,
      PD.IsSkeinTriple X Y Z ∧ Dm.IsIso (Y.1.toLinkDiagram Y.2) ∧
        D₀.IsIso (Z.1.toLinkDiagram Z.2) := by
  constructor
  · rintro ⟨c, hc, hm, h₀⟩
    obtain ⟨o', ho'⟩ := X.1.exists_isInduced X.2 c
    refine ⟨_, _, ⟨c, sign_eq_one_iff.2 hc, rfl, o', ho', rfl⟩, ?_, ?_⟩
    · exact (CrossingChange.toLinkDiagram_crossingChange X.1 X.2 c).symm ▸ hm
    · exact (toLinkDiagram_resolve ho'.1).symm ▸ h₀
  · rintro ⟨_, _, ⟨c, hc, rfl, o', ho', rfl⟩, hm, h₀⟩
    refine ⟨c, sign_eq_one_iff.1 hc, ?_, toLinkDiagram_resolve ho'.1 ▸ h₀⟩
    exact CrossingChange.toLinkDiagram_crossingChange X.1 X.2 c ▸ hm

/-- **The skein triples agree**: a skein triple of official codes is one of the other codes. -/
theorem isSkeinTriple_toLinkDiagram {X Y Z : Σ D : PD, D.Orientation}
    (h : PD.IsSkeinTriple X Y Z) :
    (X.1.toLinkDiagram X.2).IsSkeinTriple (Y.1.toLinkDiagram Y.2) (Z.1.toLinkDiagram Z.2) :=
  isSkeinTriple_toLinkDiagram_iff.2 ⟨Y, Z, h, Canon.LinkDiagram.isIso_refl _,
    Canon.LinkDiagram.isIso_refl _⟩

/-- **Skein triples of planar codes.** A planar oriented code forms a skein triple with `Dm` and
`D₀` exactly when the official code read from it forms one with two official codes which are, up to
the numbering of the crossings, `Dm` and `D₀` in the other code. -/
theorem isSkeinTriple_iff {Dp Dm D₀ : Canon.LinkDiagram} (h : Dp.IsPlanar) :
    Dp.IsSkeinTriple Dm D₀ ↔ ∃ M Z : Σ D : PD, D.Orientation,
      PD.IsSkeinTriple ⟨ofUnoriented Dp.toUnorientedDiagram h, ofLinkOrientation Dp h⟩ M Z ∧
        Dm.IsIso (M.1.toLinkDiagram M.2) ∧ D₀.IsIso (Z.1.toLinkDiagram Z.2) := by
  rw [← isSkeinTriple_toLinkDiagram_iff, toLinkDiagram_ofUnoriented]

end Published3.Links.SkeinTriple
