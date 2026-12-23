import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Bridge.Proofs.Diagram.SlotCode
import Canon.Bridge.Proofs.KnotPolynomial.RationalTangle
import Canon.Lemmas.Diagram.RationalLoops
import Canon.Lemmas.Diagram.RationalReflect
import Canon.Other.Proofs.Lemmas.Knot.TwistKnot.Diagram
import Canon.Published3.Diagram.TwistKnotDiagram

/-!
# The codes of the twist knot diagrams

For `l ≠ 0` the twist knot diagram `J(2, l)` has a code in which the crossings are numbered along
the band, `Canon.TwistKnot.HasTwistCode`. That condition fixes the crossings and the edges of a code
and leaves the circles without crossings free. The codes without such circles that satisfy it are,
up to the names of the crossings, the official diagram `Published3.twistKnotDiagram l`. The oriented
diagram `Canon.TwistKnot.orientedDiagram` is the official diagram with a direction of the knot.

## Main results

* `Published3.Links.TwistCode.exists_hasTwistCode_iff`: the codes are those of the official diagram.
* `Published3.Links.TwistCode.exists_orientation_isIso`: the oriented diagrams agree.
-/

noncomputable section

namespace Published3.Links.TwistCode

open Canon Canon.TwistKnot

variable {l : ℤ} {D : UnorientedDiagram}

/-- The twist knot diagram has no circle without crossings. -/
theorem loops_twistKnotDiagram (hl : l ≠ 0) : (twistKnotDiagram l).loops = 0 := by
  have h := Diagram.numerator_rationalTangle_turnOver_iso [-2, l]
  have e : twistKnotDiagram l =
      Diagram.denominator (Diagram.rationalTangle (0 :: [-2, l].map Neg.neg)) := rfl
  rw [e, ← h.1]
  exact Diagram.loops_numerator_rationalTangle (by simp [Diagram.fraction]; omega)
    (by simpa [Diagram.fraction] using hl)

/-- Two codes with the twist code of the same number differ only in their circles without
crossings. -/
theorem isIso_of_hasTwistCode {D' : UnorientedDiagram} (h : HasTwistCode l D)
    (h' : HasTwistCode l D') (hc : D.numFreeCircles = D'.numFreeCircles) : D.IsIso D' := by
  refine ⟨hc, finCongr (h.1.trans h'.1.symm), fun _ => false, fun x => ?_⟩
  have e := (h.2 x).symm.trans (h'.2 (finCongr (h.1.trans h'.1.symm) x.1, x.2))
  refine Prod.ext (Fin.ext ?_) ?_
  · simpa using congrArg Prod.fst e
  · simpa using congrArg Prod.snd e

/-- A code with the twist code of `l ≠ 0` and no circle without crossings is the twist knot diagram
as it is closed up from a rational tangle. -/
theorem isIso_toUnoriented (hl : l ≠ 0) (h : HasTwistCode l D) (h0 : D.numFreeCircles = 0) :
    D.IsIso (twistKnotDiagram l).toUnoriented := by
  have hi : (twistKnotDiagram l).toUnoriented.IsIso (Canon.doubleTwistDiagram 2 l) :=
    Knot.isIso_doubleTwistDiagram_toUnoriented 2 l
  have hc : (Canon.doubleTwistDiagram 2 l).numFreeCircles = 0 :=
    hi.1.symm.trans (loops_twistKnotDiagram hl)
  exact (isIso_of_hasTwistCode h (hasTwistCode_doubleTwistDiagram hl) (h0.trans hc.symm)).trans
    hi.symm

/-- **The twist codes are those of the official diagram.** For `l ≠ 0`, a planar code is the
official diagram of the twist knot `J(2, l)` exactly when, up to a renumbering of its crossings, it
has the twist code of `l` and no circle without crossings. -/
theorem exists_hasTwistCode_iff (hl : l ≠ 0) (hD : D.IsPlanar) :
    (∃ E, HasTwistCode l E ∧ E.numFreeCircles = 0 ∧ D.IsIso E) ↔
      (Diagram.PD.ofUnoriented D hD).Iso (twistKnotDiagram l) := by
  have hr := (twistKnotDiagram l).iso_ofUnoriented_toUnoriented
  have hp := (twistKnotDiagram l).isPlanar_toUnoriented
  constructor
  · rintro ⟨E, hE, h0, hDE⟩
    exact ((hDE.trans (isIso_toUnoriented hl hE h0)).iso_ofUnoriented hD hp).trans hr
  · intro h
    have hE : (Diagram.PD.ofUnoriented D hD).toUnoriented = D := by
      rw [← Diagram.PD.slotCode_slotShift]
      exact Diagram.PD.slotCode_zero_ofUnoriented D hD
    have hi : D.IsIso (Canon.doubleTwistDiagram 2 l) :=
      (hE ▸ h.isIso_toUnoriented).trans (Knot.isIso_doubleTwistDiagram_toUnoriented 2 l)
    exact ⟨_, hasTwistCode_doubleTwistDiagram hl,
      hi.1.symm.trans (h.1.trans (loops_twistKnotDiagram hl)), hi⟩

/-- **The oriented diagrams agree.** For `l ≠ 0`, the oriented diagram of a code with the twist code
of `l` and no circle without crossings is the official diagram of the twist knot `J(2, l)` with a
direction of the knot. -/
theorem exists_orientation_isIso (hl : l ≠ 0) (hD : HasTwistCode l D) (h0 : D.numFreeCircles = 0) :
    ∃ o : (twistKnotDiagram l).Orientation,
      ((twistKnotDiagram l).toLinkDiagram o).IsIso (orientedDiagram hl hD) := by
  set E := orientedDiagram hl hD
  have hi : E.toUnorientedDiagram.IsIso (twistKnotDiagram l).toUnoriented :=
    (isIso_orientedDiagram hl hD).trans (isIso_toUnoriented hl hD h0)
  have hE : E.IsPlanar := hi.isPlanar_iff.2 (twistKnotDiagram l).isPlanar_toUnoriented
  obtain ⟨e, r, h⟩ := (Diagram.PD.iso_iff _ _).1 ((hi.iso_ofUnoriented hE
    (twistKnotDiagram l).isPlanar_toUnoriented).trans
      (twistKnotDiagram l).iso_ofUnoriented_toUnoriented)
  exact ⟨h.mapOrientation (Diagram.PD.ofLinkOrientation E hE),
    (h.isIso_toLinkDiagram (h.mapOrientation_out _)).symm.trans
      (E.isIso_toLinkDiagram_ofUnoriented hE)⟩

end Published3.Links.TwistCode
