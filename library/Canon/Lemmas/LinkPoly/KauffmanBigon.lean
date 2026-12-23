/-
The four smoothings at the two crossings of a face with two sides of an unoriented diagram, for
the second Reidemeister move in the construction of Kauffman's invariant.
-/
import Canon.Lemmas.Diagram.BigonSmoothings

/-!
# The smoothings at a face with two sides, without orientations

Let two arcs of a diagram bound a face with two sides, one of the two strands lying on top at
both corners `x` and `y` of the face.  Each corner has two smoothings: *across* the face, which
joins the two sides, and *along* the face, which cuts both sides.  Changing the crossing `x`
turns the face into one around which the strands alternate, and there

* the smoothing across at `x` and the smoothing across at `y` in the changed diagram are the same
  diagram up to a relabelling (`Diagram.PD.iso_resolve_of_bigon`);
* the smoothing along at `x` and the smoothing along at `y` in the changed diagram are one and
  the same planar diagram with a curl added, and the two curls have the same sign
  (`Diagram.PD.exists_addsCurl_of_bigon`).

The two smoothings across carry opposite values of the smoothing, and so do the two smoothings
along.  This makes the four smoothed terms cancel in pairs when both crossings of the face are
changed, in the proof that Kauffman's invariant of regular isotopy does not change under the
second Reidemeister move (`Canon.Lemmas.LinkPoly.KauffmanMoves`).

## Main statements

* `Diagram.PD.exists_iso_resolve_and_addsCurl_of_bigon`: the two facts above in one statement.
-/

namespace Diagram

namespace PD

/-- **The smoothings across a face with two sides.**  Let the arcs from the darts after `a` and
after `b` counterclockwise lead to `b` and to `a`, at two different crossings, where `a` and `b`
carry different labels.  Smooth the crossing of `a` by joining `a` to the next dart clockwise; or
change this crossing and smooth the crossing of `b` by joining `b` to the next dart clockwise.
The two diagrams differ by a relabelling. -/
theorem iso_resolve_of_bigon (E : PD) {a b : E.Dart} (hab : a.1 ≠ b.1)
    (h₁ : E.edge (E.rot a) = b) (h₂ : E.edge (E.rot b) = a) (hov : E.isOver a ≠ E.isOver b) :
    (E.resolve a.1 (!E.isOver a)).Iso ((E.crossingChange a.1).resolve b.1 (!E.isOver b)) :=
  (isoCarrying_resolve_of_bigon E hab h₁ h₂ hov rfl rfl (fun _ => false) (fun _ => rfl)
    (fun _ => false) (fun _ => false) (fun _ => rfl) (fun _ => rfl)).iso

/-- **The smoothings along a face with two sides.**  Let the arcs from the darts after `a` and
after `b` counterclockwise lead to `b` and to `a`, at two different crossings of a planar
diagram, where `a` and `b` carry different labels.  Smooth the crossing of `a` by joining `a` to
the next dart counterclockwise; or change this crossing and smooth the crossing of `b` by joining
`b` to the next dart counterclockwise.  Both diagrams are one and the same planar diagram with a
curl added, and the two curls have the same sign. -/
theorem exists_addsCurl_of_bigon (E : PD) (hE : E.IsPlanar) {a b : E.Dart} (hab : a.1 ≠ b.1)
    (h₁ : E.edge (E.rot a) = b) (h₂ : E.edge (E.rot b) = a) (hov : E.isOver a ≠ E.isOver b) :
    ∃ Z : PD, Z.IsPlanar ∧ AddsCurl (E.isOver a) Z (E.resolve a.1 (E.isOver a)) ∧
      AddsCurl (E.isOver a) Z ((E.crossingChange a.1).resolve b.1 (E.isOver b)) := by
  obtain ⟨βx, ha⟩ : ∃ βx, E.isOver a = βx := ⟨_, rfl⟩
  have hb : E.isOver b = !βx := by
    have key : ∀ p q : Bool, p ≠ q → q = !p := by decide
    rw [← ha]
    exact key _ _ hov
  rw [ha, hb]
  have hFb : (E.crossingChange a.1).isOver b = !βx := (if_neg hab.symm).trans hb
  have hFa : (E.crossingChange a.1).isOver a = !βx := (if_pos rfl).trans (congrArg not ha)
  have hd₁ := E.resolve_edge_of_bigon hab h₁ h₂ ha
  have hd₂ := (E.crossingChange a.1).resolve_edge_of_bigon hab.symm h₂ h₁ hFb
  have hdT := E.resolve_edge_of_bigon hab.symm h₂ h₁ hb
  have hio₁ : (E.resolve a.1 βx).isOver (unskip a.1 b.1 hab.symm, b.2) = !βx :=
    (congrArg (fun c => E.isOver (c, b.2)) (skip_unskip a.1 b.1 hab.symm)).trans hb
  have hio₂ : ((E.crossingChange a.1).resolve b.1 (!βx)).isOver (unskip b.1 a.1 hab, a.2) =
      !βx :=
    (congrArg (fun c => (E.crossingChange a.1).isOver (c, a.2))
      (skip_unskip b.1 a.1 hab)).trans hFa
  have hioT : (E.resolve b.1 (!βx)).isOver (unskip b.1 a.1 hab, a.2) = βx :=
    (congrArg (fun c => E.isOver (c, a.2)) (skip_unskip b.1 a.1 hab)).trans ha
  have hEr₁ := (E.resolve a.1 βx).erasesVia_resolve_of_curl hd₁ hio₁
  have hEr₂ := ((E.crossingChange a.1).resolve b.1 (!βx)).erasesVia_resolve_of_curl hd₂ hio₂
  have hS₂ : (E.crossingChange a.1).resolve b.1 (!βx) =
      (E.resolve b.1 (!βx)).crossingChange (unskip b.1 a.1 hab) :=
    E.resolve_crossingChange_of_ne hab (!βx)
  have e1 : ((E.crossingChange a.1).resolve b.1 (!βx)).resolve (unskip b.1 a.1 hab) βx =
      (E.resolve b.1 (!βx)).resolve (unskip b.1 a.1 hab) (!βx) :=
    (resolve_congr hS₂ rfl βx).trans
      ((E.resolve b.1 (!βx)).resolve_crossingChange (unskip b.1 a.1 hab) βx)
  have e2 : ((E.resolve a.1 βx).resolve (unskip a.1 b.1 hab.symm) βx).addLoop =
      ((E.resolve b.1 (!βx)).resolve (unskip b.1 a.1 hab) (!βx)).addLoop := by
    have k1 := (E.resolve a.1 βx).resolve_eq_addLoop_of_curl hd₁ hio₁
    rw [Bool.not_not] at k1
    have k2 := (E.resolve b.1 (!βx)).resolve_eq_addLoop_of_curl hdT hioT
    exact k1.symm.trans ((E.resolve_resolve_comm hab βx (!βx)).trans k2)
  have hZ : ((E.crossingChange a.1).resolve b.1 (!βx)).resolve (unskip b.1 a.1 hab) βx =
      (E.resolve a.1 βx).resolve (unskip a.1 b.1 hab.symm) βx :=
    e1.trans (addLoop_injective e2).symm
  refine ⟨(E.resolve a.1 βx).resolve (unskip a.1 b.1 hab.symm) βx, (hE.resolve _ _).resolve _ _,
    ⟨(unskip a.1 b.1 hab.symm, b.2), hd₁, hio₁, _, _, hEr₁⟩,
    ⟨(unskip b.1 a.1 hab, a.2), hd₂, hio₂, ?_⟩⟩
  rw [← hZ]
  exact ⟨_, _, hEr₂⟩

/-- **The four smoothings at a face with two sides.**  Let the arcs from the darts after `a` and
after `b` counterclockwise lead to `b` and to `a`, at two different crossings of a planar
diagram, where `a` and `b` carry different labels.  Then one smoothing of the crossing of `a` is,
up to a relabelling, the opposite smoothing of the crossing of `b` in the diagram with the
crossing of `a` changed; and the other smoothing of the crossing of `a` and the remaining
smoothing of the crossing of `b` in the changed diagram are one and the same planar diagram with
a curl of one and the same sign added. -/
theorem exists_iso_resolve_and_addsCurl_of_bigon (E : PD) (hE : E.IsPlanar) {a b : E.Dart}
    (hab : a.1 ≠ b.1) (h₁ : E.edge (E.rot a) = b) (h₂ : E.edge (E.rot b) = a)
    (hov : E.isOver a ≠ E.isOver b) :
    ∃ β : Bool, (E.resolve a.1 β).Iso ((E.crossingChange a.1).resolve b.1 (!β)) ∧
      ∃ (Z : PD) (ε : Bool), Z.IsPlanar ∧ AddsCurl ε Z (E.resolve a.1 (!β)) ∧
        AddsCurl ε Z ((E.crossingChange a.1).resolve b.1 β) := by
  have key : ∀ x y : Bool, x ≠ y → y = !x := by decide
  have hb : E.isOver b = !E.isOver a := key _ _ hov
  obtain ⟨Z, hZ, c₁, c₂⟩ := E.exists_addsCurl_of_bigon hE hab h₁ h₂ hov
  refine ⟨!E.isOver a, ?_, Z, E.isOver a, hZ, ?_, ?_⟩
  · have h := E.iso_resolve_of_bigon hab h₁ h₂ hov
    rwa [hb] at h
  · rwa [Bool.not_not]
  · rwa [hb] at c₂

end PD

end Diagram
