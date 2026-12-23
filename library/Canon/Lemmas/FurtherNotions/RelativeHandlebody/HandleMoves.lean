/-
The handle moves between relative 2-handlebodies, slides of 1-handles included.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.TransportIsotopy

/-!
# All handle moves of relative 2-handlebodies

In a 2-deformation the 1-handles may slide over other 1-handles, too: their feet move in the front
boundary after the other 1-handles are attached.  `Handlebody.TwoEquivalent` does not need this
move, since it is a sequence of the other ones.

## Main definition

* `FurtherNotions.RelativeHandlebody.Handlebody.IsOneHandleSlide`: 1-handles slide over 1-handles.

## Main result

* `FurtherNotions.RelativeHandlebody.Handlebody.eqvGen_handleMoves_iff`: with slides of 1-handles the
  handle moves generate the same relation.
-/

open scoped Manifold ContDiff

namespace FurtherNotions.RelativeHandlebody.Handlebody

variable {s t : ℕ} {W W' : Handlebody s t}

/-- `W'` arises from `W` by a **slide of 1-handles** over other ones: the feet of the 1-handles of
`W` that `V` does not have are moved by an isotopy of the front boundary of `V`, and the framed link
is carried along. -/
def IsOneHandleSlide (W W' : Handlebody s t) : Prop :=
  ∃ (V : OneHandlebody s t) (ψ : ℝ → V.region.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ V.region.Front),
    Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ IsTransport (ψ 1) W W'

/-- **All handle moves**, slides of 1-handles over 1-handles included, lead from `W` to `W'` exactly
when `W` and `W'` are 2-equivalent. -/
theorem eqvGen_handleMoves_iff : Relation.EqvGen (fun W W' : Handlebody s t => W.IsIsotopic W' ∨
    W.IsCancellingPair W' ∨ W.IsOneHandleSlide W' ∨ W.IsSlide W') W W' ↔ W.TwoEquivalent W' := by
  constructor
  · intro h
    induction h with
    | rel W W' h =>
      obtain h | h | ⟨V, ψ, hψ, h⟩ | h := h
      exacts [.rel _ _ (.inl h), .rel _ _ (.inr (.inl h)), h.twoEquivalent hψ,
        .rel _ _ (.inr (.inr h))]
    | refl W => exact .refl _
    | symm W W' _ ih => exact ih.symm
    | trans W W' W'' _ _ ih ih' => exact ih.trans _ _ _ ih'
  · exact Relation.EqvGen.mono (fun _ _ => Or.imp_right (Or.imp_right Or.inr)) W W'

end FurtherNotions.RelativeHandlebody.Handlebody
