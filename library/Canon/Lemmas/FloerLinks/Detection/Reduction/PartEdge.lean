/-
The arcs and the components of the parts of a disjoint union of codes.
-/
import Canon.Khovanov.BasepointAction
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Khovanov.DisjointUnion

/-!
# Arcs and components of a disjoint union

In a disjoint union of codes every arc of a part is an arc of the union, with the same circle
through it in every state, and the components of the union are those of the parts.

## Main results

* `FloerLinks.Detection.Reduction.circleOf_partEdge`: the circle through an arc of a part.
* `FloerLinks.Detection.Reduction.partComponent_bijective`: the components.
-/

namespace FloerLinks.Detection.Reduction

open Diagram Diagram.PD KhovanovB

variable {n : ℕ} {D : PD} {Dc : Fin n → PD} (E : D.Decomposition Dc)

/-- The arc of the union that an arc of a part is. -/
def partEdge (i : Fin n) : (Dc i).Edge → D.Edge :=
  Sum.elim
    (Quotient.lift (fun d => D.edgeOf (E.dart i d)) fun d d' h => by
      rcases ((Dc i).edgeSetoid_iff d d').1 h with rfl | rfl
      · rfl
      · exact congrArg Sum.inl (Quotient.sound
          ((D.edgeSetoid_iff _ _).2 (Or.inr (E.edge_crossing i d).symm))))
    fun l => Sum.inr (E.loop ⟨i, l⟩)

/-- **The circle through an arc of a part.** -/
theorem circleOf_partEdge (s : D.State) (i : Fin n) (a : (Dc i).Edge) :
    D.circleOf s (partEdge E i a) =
      E.circle s i ((Dc i).circleOf (fun q => s (E.crossing i q)) a) := by
  induction a using (Dc i).edge_cases with
  | dart d => exact (E.circle_dartCircle s i d).symm
  | loop l => exact (E.circle_loopCircle s i l).symm

/-- The component of the union that a component of a part is. -/
def partComponent (i : Fin n) : (Dc i).Component → D.Component :=
  Sum.elim
    (Quotient.lift (fun d => D.componentOf (E.dart i d)) fun d d' h => by
      have h' : (Dc i).componentSetoid.r d d' := h
      clear h
      induction h' with
      | rel a b hab =>
        rcases hab with rfl | rfl
        · exact ((congrArg D.componentOf (E.edge_crossing i a)).symm.trans
            (D.componentOf_edge (E.dart i a))).symm
        · exact (D.componentOf_opp (E.dart i a)).symm
      | refl => rfl
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h h' => exact h.trans h')
    fun l => D.loopComponent (E.loop ⟨i, l⟩)

/-- The component of an arc of a part. -/
theorem edgeComponent_partEdge (i : Fin n) (a : (Dc i).Edge) :
    D.edgeComponent (partEdge E i a) = partComponent E i ((Dc i).edgeComponent a) := by
  induction a using (Dc i).edge_cases with
  | dart d => rfl
  | loop l => rfl

/-- The part of a dart and the component in it. -/
noncomputable def partOfDart (d : D.Dart) : Σ i, (Dc i).Component :=
  ⟨(E.dartEquiv.symm d).1, (Dc _).componentOf (E.dartEquiv.symm d).2⟩

/-- The part and the component of a dart of a part. -/
theorem partOfDart_dart (i : Fin n) (d : (Dc i).Dart) :
    partOfDart E (E.dart i d) = ⟨i, (Dc i).componentOf d⟩ := by
  have h : E.dartEquiv.symm (E.dart i d) = ⟨i, d⟩ := (Equiv.symm_apply_eq _).2 rfl
  exact congrArg (fun z : Σ i, (Dc i).Dart =>
    (⟨z.1, (Dc z.1).componentOf z.2⟩ : Σ i, (Dc i).Component)) h

/-- The part of a component and the component in it. -/
noncomputable def partOfComponent : D.Component → Σ i, (Dc i).Component :=
  Sum.elim
    (Quotient.lift (partOfDart E) fun d d' h => by
      have h' : D.componentSetoid.r d d' := h
      clear h
      induction h' with
      | rel a b hab =>
        obtain ⟨⟨i, a⟩, rfl⟩ := E.dart_bijective.2 a
        dsimp only at hab ⊢
        rcases hab with rfl | rfl
        · rw [show D.edge (E.dart i a) = E.dart i ((Dc i).edge a) from E.edge_crossing i a,
            partOfDart_dart, partOfDart_dart, (Dc i).componentOf_edge]
        · rw [show D.opp (E.dart i a) = E.dart i ((Dc i).opp a) from rfl,
            partOfDart_dart, partOfDart_dart, (Dc i).componentOf_opp]
      | refl => rfl
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h h' => exact h.trans h')
    fun l => ⟨(E.loop.symm l).1, (Dc _).loopComponent (E.loop.symm l).2⟩

/-- **The components of a disjoint union are those of the parts.** -/
theorem partComponent_bijective :
    Function.Bijective fun z : Σ i, (Dc i).Component => partComponent E z.1 z.2 := by
  have hleft : ∀ z : Σ i, (Dc i).Component, partOfComponent E (partComponent E z.1 z.2) = z := by
    rintro ⟨i, a | l⟩
    · induction a using Quotient.inductionOn with
      | h d => exact partOfDart_dart E i d
    · show (⟨_, (Dc (E.loop.symm (E.loop ⟨i, l⟩)).1).loopComponent _⟩ : Σ i, (Dc i).Component) = _
      exact congrArg (fun z : Σ i, Fin (Dc i).loops =>
        (⟨z.1, (Dc z.1).loopComponent z.2⟩ : Σ i, (Dc i).Component)) (E.loop.symm_apply_apply _)
  refine ⟨Function.LeftInverse.injective hleft, fun C => ?_⟩
  rcases C with a | l
  · induction a using Quotient.inductionOn with
    | h d =>
      obtain ⟨⟨i, d⟩, rfl⟩ := E.dart_bijective.2 d
      exact ⟨⟨i, (Dc i).componentOf d⟩, rfl⟩
  · obtain ⟨⟨i, l⟩, rfl⟩ := E.loop.surjective l
    exact ⟨⟨i, (Dc i).loopComponent l⟩, rfl⟩

end FloerLinks.Detection.Reduction
