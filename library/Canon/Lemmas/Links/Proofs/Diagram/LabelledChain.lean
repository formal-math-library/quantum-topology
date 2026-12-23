import Canon.Lemmas.Links.Proofs.Diagram.TrackedMove

/-!
# Sequences of Reidemeister moves of link diagrams with labelled components

`Diagram.PD.TrackedChain` and `Published.LinkDiagram.Labelled.ReidemeisterEquivalent` are the
equivalence relation on link diagrams with labelled components that the relabellings of codes and
the Reidemeister moves generate, where every component keeps its direction and its label. A single
move of the latter also compares the directions of the components without crossings; as a
relabelling may reverse such a component, the two equivalence relations are the same.

## Main results

* `Published.Links.LabelledChain.trackedChain_iff`: the two equivalence relations agree.
-/

open Diagram PD

namespace Published.Links.LabelledChain

open LabelledDiagram TrackedMove

variable {ι : Type*}

/-- The two notions of a relabelling agree, for labelled diagrams with the same labels. -/
theorem iso_iff {X Y : LabelledCode ι} :
    (equiv X).Iso (equiv Y) ↔ Set.range X.label = Set.range Y.label ∧ IsoTracking X Y := by
  constructor
  · rintro ⟨hl, e, r, h₁, h₂, hr, h₃, h₄⟩
    exact ⟨hr, hl, e, r, h₁, h₂, fun x i => Prod.ext (h₃ x i) (h₄ x i)⟩
  · rintro ⟨hr, hl, e, r, h₁, h₂, h₃⟩
    exact ⟨hl, e, r, h₁, h₂, hr, fun x i => congrArg Prod.fst (h₃ x i),
      fun x i => congrArg Prod.snd (h₃ x i)⟩

open Classical in
/-- The labelled diagram `X`, where the components without crossings have the directions of those of
`Y` with the same labels. -/
noncomputable def redirect (X Y : LabelledCode ι) : LabelledCode ι where
  code := X.code
  orient :=
    { out := X.orient.out
      out_edge := X.orient.out_edge
      out_opp := X.orient.out_opp
      loopDir := fun k =>
        if h : ∃ l, Y.label (Y.code.loopComponent l) = X.label (X.code.loopComponent k) then
          Y.orient.loopDir h.choose
        else X.orient.loopDir k }
  label := X.label
  label_injective := X.label_injective

/-- A labelled diagram in which components without crossings are reversed is a relabelling of the
labelled diagram. -/
theorem isoTracking_redirect (X Y : LabelledCode ι) : IsoTracking X (redirect X Y) := by
  refine ⟨rfl, Equiv.refl _, 0, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩ <;>
    simp only [Pi.zero_apply, add_zero] <;> rfl

/-- The moves of a labelled diagram do not depend on the directions of its components without
crossings. -/
theorem isTrackedMove_redirect {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    {X Y : LabelledCode ι} :
    (IsTrackedMove τ X Y → IsTrackedMove τ (redirect X Y) Y) ∧
      (IsTrackedMove τ Y X → IsTrackedMove τ Y (redirect X Y)) := by
  rcases τ with _ | _ | _ <;> exact ⟨id, id⟩

/-- A component of `redirect X Y` without crossings has the direction of the one of `Y` with its
label. -/
theorem loopDir_redirect (X Y : LabelledCode ι) (k : Fin X.code.loops) (l : Fin Y.code.loops)
    (h : X.label (X.code.loopComponent k) = Y.label (Y.code.loopComponent l)) :
    (redirect X Y).orient.loopDir k = Y.orient.loopDir l := by
  have h' : ∃ l, Y.label (Y.code.loopComponent l) = X.label (X.code.loopComponent k) := ⟨l, h.symm⟩
  refine (dif_pos h').trans (congrArg _ ?_)
  exact Sum.inr_injective (Y.label_injective (h'.choose_spec.trans h))

/-- **The two equivalence relations agree**: a chain `Diagram.PD.TrackedChain` joins two link
diagrams with labelled components exactly when they are equivalent in the sense of
`Published.LinkDiagram.Labelled.ReidemeisterEquivalent`. -/
theorem trackedChain_iff {X Y : LabelledCode ι} :
    TrackedChain X Y ↔ (equiv X).ReidemeisterEquivalent (equiv Y) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | @tail Z W _ h ih =>
      refine .trans _ _ _ ih ?_
      obtain ⟨-, -, hr, h | h⟩ := h
      · exact .rel _ _ (.inl (iso_iff.2 ⟨hr, h⟩))
      · exact .trans _ (equiv (redirect Z W)) _
          (.rel _ _ (.inl (iso_iff.2 ⟨rfl, isoTracking_redirect Z W⟩)))
          (.rel _ _ (.inr (isReidemeisterMove_iff.2 ⟨h.imp fun _ =>
            .imp isTrackedMove_redirect.1 isTrackedMove_redirect.2, hr, loopDir_redirect Z W⟩)))
  · suffices H : ∀ Z W : LinkDiagram.Labelled ι, Z.ReidemeisterEquivalent W →
        TrackedChain (equiv.symm Z) (equiv.symm W) from H _ _
    intro Z W h
    induction h with
    | rel Z W h =>
      refine .single ⟨isPlanar _, isPlanar _, ?_⟩
      obtain h | h := h
      · obtain ⟨hr, h⟩ := (@iso_iff _ (equiv.symm Z) (equiv.symm W)).1 h
        exact ⟨hr, .inl h⟩
      · obtain ⟨h, hr, -⟩ := (@isReidemeisterMove_iff _ (equiv.symm Z) (equiv.symm W)).1 h
        exact ⟨hr, .inr h⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Published.Links.LabelledChain
