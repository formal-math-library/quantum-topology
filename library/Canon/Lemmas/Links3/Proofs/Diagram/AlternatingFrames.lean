import Canon.Lemmas.Links3.Proofs.Diagram.UnorientedCodes
import Canon.Lemmas.StateCircles.LoopExpansion
import Canon.Other.Proofs.Lemmas.Knot.Flyping.MirrorCode
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PiecePotential
import Canon.Virtual.BlackRegion

/-!
# Frames of alternating diagrams

The proof of the flyping theorem writes an alternating diagram without free circles as a frame: a
permutation that takes the over end of every edge to its under end.  The code of a frame, read as
an official code, has the official mirror image of the code for the mirrored frame, and the black
faces of the frame are its black regions, for the colouring in which the corners that follow an
under end at their crossing are black.

## Main results

* `Published3.Links.Frame.exists_frame_iff`: the diagrams that frames describe.
* `Published3.Links.Frame.iso_code_mirror`: the mirror images agree.
* `Published3.Links.Frame.exists_equiv_blackFace`: the black faces are the black regions.
-/

namespace Published3.Links.Frame

open Canon.Flyping Diagram.PD

variable {C : Type*} [Fintype C] (F : Frame C)

/-- Every alternating diagram without components that meet no crossing is the diagram of a frame. -/
theorem exists_frame {P : Diagram.PD} (h : P.IsAlternating) (h₀ : P.loops = 0) :
    ∃ (F : Frame (Fin P.numCrossings)) (hF : F.code.IsPlanar), (ofUnoriented F.code hF).Iso P :=
  have i := isIso_code_ofDiagram h.toUnoriented h₀
  have hF := i.isPlanar_iff.1 P.isPlanar_toUnoriented
  ⟨_, hF, (i.symm.iso_ofUnoriented hF P.isPlanar_toUnoriented).trans
    P.iso_ofUnoriented_toUnoriented⟩

/-- The code of a mirrored frame is planar together with the code of the frame. -/
theorem isPlanar_code_mirror {F : Frame C} (h : F.code.IsPlanar) : F.mirror.code.IsPlanar :=
  F.isIso_code_mirror.isPlanar_iff.2 (UnorientedDiagram.isPlanar_mirror h)

/-- **The mirror images agree**: the official code of the mirrored frame is the official mirror
image of the code of the frame, up to the names of the crossings and slots. -/
theorem iso_code_mirror (h : F.code.IsPlanar) :
    (ofUnoriented F.mirror.code (isPlanar_code_mirror h)).Iso (ofUnoriented F.code h).mirror :=
  (F.isIso_code_mirror.iso_ofUnoriented _ (UnorientedDiagram.isPlanar_mirror h)).trans
    (UnorientedDiagram.iso_ofUnoriented_mirror h)

/-- The diagram of a frame, without virtual crossings. -/
noncomputable abbrev diagram {F : Frame C} (h : F.code.IsPlanar) : Virtual.LinkDiagram where
  code := ofUnoriented F.code h
  isVirtual _ := false
  oddOver_of_isVirtual _ h := nomatch h

/-- The over ends of the edges of a frame are over in its diagram. -/
theorem isOver_numbering {F : Frame C} (h : F.code.IsPlanar) (z : (C × Bool) × Bool) :
    (diagram h).code.isOver (Frame.numbering z) = z.2 := by
  obtain ⟨⟨c, i⟩, o⟩ := z
  cases i <;> cases o <;> rfl

/-- The diagram of a frame is alternating. -/
theorem isAlternating {F : Frame C} (h : F.code.IsPlanar) :
    (ofUnoriented F.code h).IsAlternating := fun d => by
  obtain ⟨⟨k, o⟩, rfl⟩ := (Frame.numbering (C := C)).surjective d
  refine (congrArg (diagram h).code.isOver (F.code_edge_numbering (k, o))).trans ?_
  refine Eq.trans ?_ (congrArg (!·) (isOver_numbering h (k, o)).symm)
  cases o
  · rw [Frame.otherEnd_false, isOver_numbering]; rfl
  · rw [Frame.otherEnd_true, isOver_numbering]; rfl

/-- **The diagrams of frames** are the alternating diagrams without components that meet no
crossing. -/
theorem exists_frame_iff {P : Diagram.PD} :
    (∃ (F : Frame (Fin P.numCrossings)) (hF : F.code.IsPlanar), (ofUnoriented F.code hF).Iso P) ↔
      P.IsAlternating ∧ P.loops = 0 := by
  refine ⟨fun ⟨F, hF, h₀, e, r, hedge, hover⟩ => ⟨?_, h₀.symm⟩, fun h => exists_frame h.1 h.2⟩
  rintro ⟨c', i'⟩
  obtain ⟨c, rfl⟩ := e.surjective c'
  obtain ⟨i, rfl⟩ : ∃ i, i + r c = i' := ⟨i' - r c, sub_add_cancel _ _⟩
  rw [hedge, hover, hover]
  exact isAlternating hF (c, i)

/-- The corners that follow an under end at their crossing are black in a checkerboard colouring of
the diagram of a frame. -/
theorem isCheckerboardColouring {F : Frame C} (h : F.code.IsPlanar) :
    (diagram h).IsCheckerboardColouring (diagram h).code.isOver :=
  ⟨fun d => ((diagram h).code.isOver_rot _ _).trans
    ((congrArg (!·) (isAlternating h d)).trans (Bool.not_not _)), isAlternating h⟩

/-- **The black faces agree**: the black faces of a frame are the black regions of its diagram, the
face of an edge being the region at its over end. -/
theorem exists_equiv_blackFace (h : F.code.IsPlanar) :
    ∃ e : F.BlackFace ≃ Virtual.LinkDiagram.BlackRegion (isCheckerboardColouring h),
      ∀ k, e (F.blackFace k) =
        Sum.inl (Quotient.mk _ ⟨Frame.numbering (k, true), isOver_numbering h _⟩) := by
  let W := Virtual.LinkDiagram.blackWalk (isCheckerboardColouring h)
  let ε : C × Bool ≃ (diagram h).BlackDart (diagram h).code.isOver := Equiv.ofBijective
    (fun k => ⟨Frame.numbering (k, true), isOver_numbering h _⟩)
    ⟨fun k l hkl => congrArg Prod.fst (Frame.numbering.injective (congrArg Subtype.val hkl)), by
      rintro ⟨d, hd⟩
      obtain ⟨⟨k, o⟩, rfl⟩ := (Frame.numbering (C := C)).surjective d
      obtain rfl : o = true := (isOver_numbering h (k, o)).symm.trans hd
      exact ⟨k, rfl⟩⟩
  have hW : W = ε.permCongr F.under := Equiv.ext fun x => by
    obtain ⟨k, rfl⟩ := ε.surjective x
    rw [Equiv.permCongr_apply, ε.symm_apply_apply]
    exact Subtype.ext (F.turn_edge_numbering k true)
  have hrel : ∀ k l, Relation.EqvGen (fun k l => F.under k = l) k l ↔
      W.SameCycle (ε k) (ε l) := fun k l => by
    have h1 : Relation.EqvGen (fun k l => l = F.under k) k l ↔ F.under.SameCycle k l :=
      (Setoid.ext_iff.1 (StateCircles.sameCycle_setoid_eq F.under) k l).symm
    rw [show (fun k l => F.under k = l) = fun k l => l = F.under k from
      funext₂ fun k l => propext eq_comm, h1, hW]
    refine exists_congr fun n => ?_
    rw [← ε.apply_eq_iff_eq]
    change _ ↔ (ε.permCongrHom F.under ^ n) (ε k) = ε l
    rw [← map_zpow]
    simp
  have : IsEmpty (Fin (diagram h).code.loops) := inferInstanceAs (IsEmpty (Fin 0))
  exact ⟨(Quotient.congr ε hrel).trans (Equiv.sumEmpty _ _).symm, fun k => rfl⟩

end Published3.Links.Frame
