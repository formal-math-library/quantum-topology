import Canon.Lemmas.Jacobi.Forest.Away
import Canon.Lemmas.Jacobi.Forest.ReadingMap
import Canon.Lemmas.Jacobi.Forest.SplitSumStack
import Canon.Lemmas.Jacobi.Wheeling.GlueStack
import Canon.Lemmas.Jacobi.Stack

/-!
# Stacks of Jacobi diagrams without cycles

The graph of a stack of two Jacobi diagrams is the disjoint union of their graphs. So a stack of
two diagrams without cycles has no cycle, the Lie word read from a leg of a factor is the word
read from it in that factor, and the part of a stack away from a set of legs is the stack of the
parts of the factors; if every vertex and leg of the first factor is joined to a leg of the set,
it is the part of the second factor.

## Main results

* `Jacobi.Diagram.isReadingMap_sum_inl`, `isReadingMap_sum_inr`: the readings of a summand are
  readings of the disjoint union.
* `Jacobi.TangleDiagram.not_hasCycle_stack`: a stack of two diagrams without cycles has no
  cycle.
* `Jacobi.TangleDiagram.word_stack_inl`, `word_stack_inr`: the words read from the legs.
* `Jacobi.TangleDiagram.iso_away_stack_of_touches_left`: the part of a stack away from a set of
  legs that every vertex and leg of the first factor is joined to.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V L W M : Type*}

/-- The readings of the first summand of a disjoint union are readings of the union. -/
theorem isReadingMap_sum_inl [Finite V] [Finite L] [Finite W] [Finite M] (D : Diagram V L)
    (E : Diagram W M) :
    IsReadingMap D (D.sum E) (fun x => sumEquiv V W L M (Sum.inl x)) Sum.inl where
  pair y := (sum_pair_inl D E y).symm
  inl u := ⟨Sum.inl u, 0, fun i => by rw [add_zero]; rfl⟩
  inr _ := rfl

/-- The readings of the second summand of a disjoint union are readings of the union. -/
theorem isReadingMap_sum_inr [Finite V] [Finite L] [Finite W] [Finite M] (D : Diagram V L)
    (E : Diagram W M) :
    IsReadingMap E (D.sum E) (fun y => sumEquiv V W L M (Sum.inr y)) Sum.inr where
  pair y := (sum_pair_inr D E y).symm
  inl u := ⟨Sum.inr u, 0, fun i => by rw [add_zero]; rfl⟩
  inr _ := rfl

/-- The disjoint union of two graphs without cycles has no cycle. -/
theorem not_hasCycle_sum [Finite V] [Finite L] [Finite W] [Finite M] {D : Diagram V L}
    {E : Diagram W M} (hD : ¬ D.HasCycle) (hE : ¬ E.HasCycle) : ¬ (D.sum E).HasCycle := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite L
  have := Fintype.ofFinite W
  have := Fintype.ofFinite M
  refine not_hasCycle_of_reads fun z => ?_
  obtain ⟨x | y, rfl⟩ := (sumEquiv V W L M).surjective z
  · exact ⟨_, ((isReadingMap_sum_inl D E).reads _ x).mpr (reads_card hD x)⟩
  · exact ⟨_, ((isReadingMap_sum_inr D E).reads _ y).mpr (reads_card hE y)⟩

end Diagram

namespace TangleDiagram

open Diagram

variable {S : Type} {κ : S → SiteKind} (X Y : TangleDiagram S)

/-- A leg of the first factor of a stack lies at its site. -/
theorem stack_site_inl (l : X.L) : (X.stack Y).site (Sum.inl l) = X.site l :=
  site_eq_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, X.mem_legs_site l, rfl⟩))

/-- A leg of the second factor of a stack lies at its site. -/
theorem stack_site_inr (l : Y.L) : (X.stack Y).site (Sum.inr l) = Y.site l :=
  site_eq_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, Y.mem_legs_site l, rfl⟩))

variable {X Y}

/-- A stack of two diagrams without cycles has no cycle. -/
theorem not_hasCycle_stack (hX : ¬ X.graph.HasCycle) (hY : ¬ Y.graph.HasCycle) :
    ¬ (X.stack Y).graph.HasCycle :=
  not_hasCycle_sum hX hY

/-- In a stack without cycles, the word read from a leg of the first factor is the word read
from it in that factor. -/
theorem word_stack_inl (h : ¬ (X.stack Y).graph.HasCycle) (R : Type*) [CommRing R] (l : X.L) :
    (X.stack Y).graph.word R (X.stack Y).site (Sum.inr (Sum.inl l)) =
      X.graph.word R X.site (Sum.inr l) :=
  ((isReadingMap_sum_inl X.graph Y.graph).word h R (X.stack Y).site (Sum.inr l)).trans
    (congrArg (fun c => X.graph.word R c (Sum.inr l)) (funext (stack_site_inl X Y)))

/-- In a stack without cycles, the word read from a leg of the second factor is the word read
from it in that factor. -/
theorem word_stack_inr (h : ¬ (X.stack Y).graph.HasCycle) (R : Type*) [CommRing R] (l : Y.L) :
    (X.stack Y).graph.word R (X.stack Y).site (Sum.inr (Sum.inr l)) =
      Y.graph.word R Y.site (Sum.inr l) :=
  ((isReadingMap_sum_inr X.graph Y.graph).word h R (X.stack Y).site (Sum.inr l)).trans
    (congrArg (fun c => Y.graph.word R c (Sum.inr l)) (funext (stack_site_inr X Y)))

variable (X Y)

/-- A vertex or leg of the first factor of a stack is joined to a set of legs of the stack
exactly if it is joined, in that factor, to a leg of the set. -/
theorem touches_stack_inl (A : (X.stack Y).L → Prop) (a : X.V ⊕ X.L) :
    (X.stack Y).Touches A (Sum.map Sum.inl Sum.inl a) ↔ X.Touches (fun l => A (Sum.inl l)) a := by
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨b', hb', hab'⟩ := Linked.of_sum_inl h
    rcases b' with v | l'
    · exact absurd hb' (by simp)
    · obtain rfl : l = Sum.inl l' := Sum.inr_injective hb'
      exact ⟨l', hl, hab'⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨Sum.inl l, hl, Linked.sum_inl Y.graph h⟩

/-- A vertex or leg of the second factor of a stack is joined to a set of legs of the stack
exactly if it is joined, in that factor, to a leg of the set. -/
theorem touches_stack_inr (A : (X.stack Y).L → Prop) (b : Y.V ⊕ Y.L) :
    (X.stack Y).Touches A (Sum.map Sum.inr Sum.inr b) ↔ Y.Touches (fun l => A (Sum.inr l)) b := by
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨b', hb', hab'⟩ := Linked.of_sum_inr h
    rcases b' with v | l'
    · exact absurd hb' (by simp)
    · obtain rfl : l = Sum.inr l' := Sum.inr_injective hb'
      exact ⟨l', hl, hab'⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨Sum.inr l, hl, Linked.sum_inr X.graph h⟩

/-- The part of a stack away from a set of legs is the stack of the parts of the two factors
away from the legs of the set. -/
theorem iso_away_stack (A : (X.stack Y).L → Prop) :
    Iso κ ((X.stack Y).away A)
      ((X.away fun l => A (Sum.inl l)).stack (Y.away fun l => A (Sum.inr l))) := by
  have hX : ∀ a : X.V ⊕ X.L, ((X.stack Y).Touches A (Sum.map Sum.inl Sum.inl a) = False) ↔
      (X.Touches (fun l => A (Sum.inl l)) a = False) := fun a => by
    rw [propext (touches_stack_inl X Y A a)]
  have hY : ∀ b : Y.V ⊕ Y.L, ((X.stack Y).Touches A (Sum.map Sum.inr Sum.inr b) = False) ↔
      (Y.Touches (fun l => A (Sum.inr l)) b = False) := fun b => by
    rw [propext (touches_stack_inr X Y A b)]
  refine (@iso_restrict_stack S X Y κ _ _ _).trans ?_
  exact Eq.mpr (congrArg (fun T => Iso κ T _) (congrArg₂ stack
    (@restrict_congr S X _ _ _ _ _ _ hX) (@restrict_congr S Y _ _ _ _ _ _ hY))) (Iso.refl κ _)

variable {X Y}

/-- The part away from a set of legs to which every vertex and leg is joined is empty. -/
theorem iso_empty_away {A : X.L → Prop} (h : ∀ a, X.Touches A a) :
    Iso κ (empty S) (X.away A) := by
  have : IsEmpty (X.away A).V := ⟨fun v => (eq_iff_iff.mp v.2).mp (h _)⟩
  have : IsEmpty (X.away A).L := ⟨fun l => (eq_iff_iff.mp l.2).mp (h _)⟩
  exact iso_empty_of_isEmpty _

/-- If every vertex and leg of the first factor of a stack is joined to a leg of a set, the
part of the stack away from the set is the part of the second factor. -/
theorem iso_away_stack_of_touches_left (hκ : ∀ t, κ t ≠ SiteKind.circle)
    (A : (X.stack Y).L → Prop) (h : ∀ a, X.Touches (fun l => A (Sum.inl l)) a) :
    Iso κ ((X.stack Y).away A) (Y.away fun l => A (Sum.inr l)) :=
  (iso_away_stack X Y A).trans
    ((iso_stack_left _ (iso_empty_away h).symm hκ).trans (iso_empty_stack _))

end TangleDiagram

end Jacobi

end
