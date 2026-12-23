/-
Relabellings of tangle codes with directions, and relabellings of link codes.
-/
import Canon.Lemmas.Tangle.CodeMoves
import Canon.Lemmas.Tangle.LinkCode

/-!
# Relabellings of tangle codes and of link codes

Two codes of tangle diagrams with directions on their darts differ by a relabelling in the sense of
`TangleB.RawPD.IsoCarrying`.  Officially two link diagram codes differ by a relabelling when
`Diagram.PD.Iso` holds.  Link codes are the tangle codes without end points.

## Main results

* `isoCarrying_ofLinkCode_iff`: for codes without end points, a relabelling carries directions to
  directions in the sense of tangle codes exactly when it does so for the link codes.
* `iso_iff_exists_isoCarrying`: link codes differ by a relabelling exactly when the tangle codes
  do, whatever directions are put on the first of them.
* `iso_iff_isoCarrying_const`: the same without directions.
-/

namespace Published2.Links.TangleRelabelling

open TangleB.PD (ofLinkCode)

variable {D D' : Diagram.PD}

/-- The front strand at an end of a link code, read in its tangle code. -/
theorem isOver_ofLinkCode (D : Diagram.PD) (x : D.Dart) :
    (ofLinkCode D).toRaw.isOver x = D.isOver x :=
  (D.isOver_eq x.1 x.2).symm

/-- For codes without end points, the relabellings of tangle codes that carry directions to
directions are those of the link codes. -/
theorem isoCarrying_ofLinkCode_iff (dir : (ofLinkCode D).toRaw.Dart → Bool)
    (dir' : (ofLinkCode D').toRaw.Dart → Bool) :
    TangleB.RawPD.IsoCarrying (ofLinkCode D).toRaw (ofLinkCode D').toRaw dir dir' ↔
      Diagram.PD.IsoCarrying D D' (fun d => dir (Sum.inl d)) fun d => dir' (Sum.inl d) := by
  refine and_congr Iff.rfl (exists_congr fun e => exists_congr fun r =>
    and_congr ⟨fun h c i => Sum.inl_injective (h (Sum.inl (c, i))), fun h => ?_⟩
      (and_congr ⟨fun h c i => ?_, fun h x => ?_⟩
        ⟨fun h c i => h (Sum.inl (c, i)), fun h => ?_⟩))
  · rintro (⟨c, i⟩ | p)
    · exact congrArg Sum.inl (h c i)
    · exact isEmptyElim p
  · exact (isOver_ofLinkCode D' _).symm.trans ((h (c, i)).trans (isOver_ofLinkCode D _))
  · exact (isOver_ofLinkCode D' _).trans ((h x.1 x.2).trans (isOver_ofLinkCode D x).symm)
  · rintro (⟨c, i⟩ | p)
    · exact h c i
    · exact isEmptyElim p

/-- Two link codes differ by a relabelling exactly when their tangle codes do, without
directions. -/
theorem iso_iff_isoCarrying_const (b : Bool) :
    D.Iso D' ↔ TangleB.RawPD.IsoCarrying (ofLinkCode D).toRaw (ofLinkCode D').toRaw
      (fun _ => b) fun _ => b := by
  rw [isoCarrying_ofLinkCode_iff]
  simp [Diagram.PD.Iso, Diagram.PD.IsoCarrying]

/-- Two link codes differ by a relabelling exactly when a relabelling of their tangle codes carries
given directions on the first to some directions on the second. -/
theorem iso_iff_exists_isoCarrying (dir : (ofLinkCode D).toRaw.Dart → Bool) :
    D.Iso D' ↔ ∃ dir', TangleB.RawPD.IsoCarrying (ofLinkCode D).toRaw (ofLinkCode D').toRaw
      dir dir' := by
  constructor
  · rintro ⟨hl, e, r, he, ho⟩
    have hinj : Function.Injective fun d : D.Dart => (e d.1, d.2 + r d.1) := by
      rintro ⟨c, i⟩ ⟨c', i'⟩ h
      obtain rfl : c = c' := e.injective (congrArg Prod.fst h)
      exact Prod.ext rfl (add_right_cancel (congrArg Prod.snd h))
    exact ⟨Sum.elim (Function.extend (fun d : D.Dart => (e d.1, d.2 + r d.1))
      (fun d => dir (Sum.inl d)) fun _ => false) fun _ => false,
      (isoCarrying_ofLinkCode_iff dir _).2 ⟨hl, e, r, he, ho, fun c i =>
        hinj.extend_apply (fun d => dir (Sum.inl d)) (fun _ => false) (c, i)⟩⟩
  · rintro ⟨dir', h⟩
    obtain ⟨hl, e, r, he, ho, -⟩ := (isoCarrying_ofLinkCode_iff dir dir').1 h
    exact ⟨hl, e, r, he, ho⟩

end Published2.Links.TangleRelabelling
