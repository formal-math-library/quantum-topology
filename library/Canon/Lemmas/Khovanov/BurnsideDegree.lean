/-
Neighbours of the generators of a Khovanov functor along the edges of the cube.
-/
import Canon.Lemmas.Khovanov.BurnsideExists

/-!
# Neighbours along an edge of the cube

A Khovanov functor comes with bijections from its values at the vertices to sets of labellings,
and the bijections are not part of the functor: the clause on edges may hold for several of them.
This file records what all of them have in common.  As in
`Canon.Lemmas.Khovanov.BurnsideExists`, the clause is spelled out as a hypothesis.

* `KhovanovB.card_incidence_ne_zero_eq_of_edges`: if two families of bijections both satisfy the
  clause on edges, the two labellings that they give to an element over a vertex occur in the
  Khovanov differential of equally many labellings over each neighbouring vertex above.

On a diagram and in a quantum grading where these numbers tell all labellings over a vertex
apart, the bijections are therefore unique.
-/

open CategoryTheory

namespace KhovanovB

open Diagram

variable {D : PD} {P : ∀ s : D.State, (D.Circle s → Bool) → Prop}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
    Burnside.FiniteSet.{0}}
  {e e' : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l}}

/-- **The number of neighbours does not depend on the identification.**  Let `F` be a lax
functor on the cube of a diagram code, let `P` be a condition on labellings that is inherited
along the Khovanov differential, and let `e` and `e'` be two families of bijections from the
values of `F` to the labellings with `P` that both satisfy the clause on edges of a Khovanov
functor.  For an element `y` over a state `s` with the `0`-smoothing at the crossing `c`, the
labellings `e y` and `e' y` have nonzero entries of the Khovanov differential towards equally
many labellings of the state changed at `c`. -/
theorem card_incidence_ne_zero_eq_of_edges
    (hP : ∀ (s : D.State) (c : D.Crossing) (l : D.Circle s → Bool)
      (l' : D.Circle (Function.update s c true) → Bool), s c = false → P s l →
      incidence D ⟨s, l⟩ ⟨Function.update s c true, l'⟩ ≠ 0 → P (Function.update s c true) l')
    (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
          else 1)
    (hedge' : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if incidence D ⟨s, (e' s y).1⟩ ⟨Function.update s c true, (e' _ x).1⟩ = 0 then 0
          else 1)
    {s : D.State} {c : D.Crossing} (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
      ⟨⟨s⟩⟩)
    (y : (F.obj ⟨⟨s⟩⟩).carrier) :
    (Finset.univ.filter fun l : D.Circle (Function.update s c true) → Bool =>
        incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, l⟩ ≠ 0).card =
      (Finset.univ.filter fun l : D.Circle (Function.update s c true) → Bool =>
        incidence D ⟨s, (e' s y).1⟩ ⟨Function.update s c true, l⟩ ≠ 0).card := by
  -- either side counts the elements of `F` over the state changed at `c` that are joined to `y`
  have count : ∀ e₀ : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l},
      (Finset.univ.filter fun l : D.Circle (Function.update s c true) → Bool =>
          incidence D ⟨s, (e₀ s y).1⟩ ⟨Function.update s c true, l⟩ ≠ 0).card =
        Nat.card {x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier //
          incidence D ⟨s, (e₀ s y).1⟩ ⟨Function.update s c true, (e₀ _ x).1⟩ ≠ 0} := by
    intro e₀
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun l => ⟨(e₀ _).symm ⟨l.1, hP s c _ l.1 hc (e₀ s y).2 l.2⟩, by
          rw [Equiv.apply_symm_apply]
          exact l.2⟩
        invFun := fun x => ⟨(e₀ _ x.1).1, x.2⟩
        left_inv := fun l => by simp
        right_inv := fun x => by simp }
  rw [count e, count e']
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  have h1 := hedge s c hc f x y
  have h2 := hedge' s c hc f x y
  constructor
  · intro hne h0
    rw [if_neg hne] at h1
    rw [if_pos h0] at h2
    omega
  · intro hne h0
    rw [if_pos h0] at h1
    rw [if_neg hne] at h2
    omega

end KhovanovB
