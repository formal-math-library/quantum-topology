/-
The matching of circles at a ladybug configuration of a planar diagram code is a bijection
between the two circles of one surgery and the two circles of the other.
-/
import Canon.Lemmas.Khovanov.LadybugLeft

/-!
# The ladybug matching is a bijection

Let the crossings `a` and `b` of a planar code form a ladybug configuration in the state `s`,
given by its clauses as in `Canon.Lemmas.Khovanov.LadybugFace`.  After the surgery at `a` two
circles pass through `a`, after the surgery at `b` two circles pass through `b`, and the relation
"the two circles contain one and the same arc of the right pair" is the graph of exactly one
bijection between these two sets of circles.

* `KhovanovB.existsUnique_equiv_of_existsUnique`: a relation that is the graph of a function in
  both directions is the graph of exactly one bijection.
* `KhovanovB.LadybugFace.card_through`: the surgery at a crossing of a ladybug configuration
  leaves exactly two circles through that crossing.
* `KhovanovB.LadybugFace.existsUnique_equiv_matched`: the bijection given by the right pair.
* `KhovanovB.LadybugFace.exists_equiv_matched_left`: the left pair gives a bijection as well, and
  it sends no circle to its partner under the right pair.

The hypotheses are spelled out on the circles through darts, so that the file does not depend on
the definition of ladybug configurations or of the matching.
-/

namespace KhovanovB

/-- A relation under which every element on either side has exactly one partner is the graph of
exactly one bijection. -/
theorem existsUnique_equiv_of_existsUnique {α β : Type*} (R : α → β → Prop)
    (h₁ : ∀ x, ∃! y, R x y) (h₂ : ∀ y, ∃! x, R x y) : ∃! e : α ≃ β, ∀ x, R x (e x) := by
  choose f hf hf' using h₁
  choose g hg hg' using h₂
  refine ⟨⟨f, g, fun x => (hg' (f x) x (hf x)).symm, fun y => (hf' (g y) y (hg y)).symm⟩, hf,
    fun e he => Equiv.ext fun x => hf' x (e x) (he x)⟩

namespace LadybugFace

open Diagram

variable {D : Diagram.PD}

/-- If the circles of a state through the darts `0` and `2` of a crossing differ, then exactly
two circles of the state pass through the crossing. -/
theorem card_through {t : D.State} {c : D.Crossing}
    (hc : D.dartCircle t (c, 0) ≠ D.dartCircle t (c, 2)) :
    Nat.card {Z : D.Circle t // ∃ i : ZMod 4, Z = D.dartCircle t (c, i)} = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨_, 0, rfl⟩, ⟨_, 2, rfl⟩, fun e => hc (congrArg Subtype.val e), ?_⟩
  refine Set.eq_univ_of_forall ?_
  rintro ⟨Z, i, rfl⟩
  rcases dartCircle_eq_or t c i with e | e
  · exact Or.inl (Subtype.ext e)
  · exact Or.inr (Subtype.ext e)

section Face

variable (h : D.IsPlanar) {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (hsa : s a = false)
  (hsb : s b = false) (hZ : ∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j))
  (hne : D.dartCircle (Function.update s a true) (b, 0) ≠
    D.dartCircle (Function.update s a true) (b, 2))

include h hab hsa hsb hZ hne in
/-- **The ladybug matching is a bijection.**  In a ladybug configuration of a planar code,
exactly one bijection from the circles through the first crossing after the surgery there to the
circles through the second crossing after the surgery there sends every circle to a circle that
contains the same arc of the right pair. -/
theorem existsUnique_equiv_matched :
    ∃! e : {Z : D.Circle (Function.update s a true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s a true) (a, i)} ≃
        {Z : D.Circle (Function.update s b true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s b true) (b, i)},
      ∀ Z, ∃ i : ZMod 4, D.smooth s (a, i) = (a, i + 1) ∧
        Z.1 = D.dartCircle (Function.update s a true) (a, i) ∧
        (e Z).1 = D.dartCircle (Function.update s b true) (a, i) := by
  refine existsUnique_equiv_of_existsUnique
    (fun (Z₁ : {Z : D.Circle (Function.update s a true) //
        ∃ i : ZMod 4, Z = D.dartCircle (Function.update s a true) (a, i)})
      (Z₂ : {Z : D.Circle (Function.update s b true) //
        ∃ i : ZMod 4, Z = D.dartCircle (Function.update s b true) (b, i)}) =>
      ∃ i : ZMod 4, D.smooth s (a, i) = (a, i + 1) ∧
        Z₁.1 = D.dartCircle (Function.update s a true) (a, i) ∧
        Z₂.1 = D.dartCircle (Function.update s b true) (a, i)) ?_ ?_
  · rintro ⟨Z₁, i, rfl⟩
    obtain ⟨j, hj, e⟩ := exists_right_fst hsa i
    obtain ⟨r, hr⟩ := through_snd h hab hsa hsb hZ hne j
    refine ⟨⟨_, r, hr⟩, ⟨j, hj, e, rfl⟩, ?_⟩
    rintro ⟨Z₂, -⟩ ⟨j', hj', e', rfl⟩
    apply Subtype.ext
    change D.dartCircle (Function.update s b true) (a, j') =
      D.dartCircle (Function.update s b true) (a, j)
    rw [right_inj_fst h hsa hZ hj hj' (e.symm.trans e')]
  · rintro ⟨Z₂, j, rfl⟩
    obtain ⟨r, hr, e⟩ := exists_right_snd h hab hsa hsb hZ hne j
    refine ⟨⟨_, r, rfl⟩, ⟨r, hr, rfl, e⟩, ?_⟩
    rintro ⟨Z₁, -⟩ ⟨r', hr', rfl, e'⟩
    apply Subtype.ext
    change D.dartCircle (Function.update s a true) (a, r') =
      D.dartCircle (Function.update s a true) (a, r)
    rw [right_inj_snd h hab hsa hsb hZ hne hr hr' (e.symm.trans e')]

include h hab hsa hsb hZ hne in
/-- **The left pair gives the other bijection.**  In a ladybug configuration of a planar code
there is a bijection from the circles through the first crossing after the surgery there to the
circles through the second crossing after the surgery there that sends every circle to a circle
containing the same arc of the left pair; it sends no circle to a circle that contains the same
arc of the right pair. -/
theorem exists_equiv_matched_left :
    ∃ e : {Z : D.Circle (Function.update s a true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s a true) (a, i)} ≃
        {Z : D.Circle (Function.update s b true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s b true) (b, i)},
      (∀ Z, ∃ i : ZMod 4, D.smooth s (a, i) = (a, i - 1) ∧
        Z.1 = D.dartCircle (Function.update s a true) (a, i) ∧
        (e Z).1 = D.dartCircle (Function.update s b true) (a, i)) ∧
      ∀ Z, ¬ ∃ i : ZMod 4, D.smooth s (a, i) = (a, i + 1) ∧
        Z.1 = D.dartCircle (Function.update s a true) (a, i) ∧
        (e Z).1 = D.dartCircle (Function.update s b true) (a, i) := by
  obtain ⟨e, he, -⟩ := existsUnique_equiv_of_existsUnique
    (fun (Z₁ : {Z : D.Circle (Function.update s a true) //
        ∃ i : ZMod 4, Z = D.dartCircle (Function.update s a true) (a, i)})
      (Z₂ : {Z : D.Circle (Function.update s b true) //
        ∃ i : ZMod 4, Z = D.dartCircle (Function.update s b true) (b, i)}) =>
      ∃ i : ZMod 4, D.smooth s (a, i) = (a, i - 1) ∧
        Z₁.1 = D.dartCircle (Function.update s a true) (a, i) ∧
        Z₂.1 = D.dartCircle (Function.update s b true) (a, i))
    (by
      rintro ⟨Z₁, i, rfl⟩
      obtain ⟨j, hj, e⟩ := exists_left_fst hsa i
      obtain ⟨r, hr⟩ := through_snd h hab hsa hsb hZ hne j
      refine ⟨⟨_, r, hr⟩, ⟨j, hj, e, rfl⟩, ?_⟩
      rintro ⟨Z₂, -⟩ ⟨j', hj', e', rfl⟩
      apply Subtype.ext
      change D.dartCircle (Function.update s b true) (a, j') =
        D.dartCircle (Function.update s b true) (a, j)
      rw [left_inj_fst h hsa hZ hj hj' (e.symm.trans e')])
    (by
      rintro ⟨Z₂, j, rfl⟩
      obtain ⟨r, hr, e⟩ := exists_left_snd h hab hsa hsb hZ hne j
      refine ⟨⟨_, r, rfl⟩, ⟨r, hr, rfl, e⟩, ?_⟩
      rintro ⟨Z₁, -⟩ ⟨r', hr', rfl, e'⟩
      apply Subtype.ext
      change D.dartCircle (Function.update s a true) (a, r') =
        D.dartCircle (Function.update s a true) (a, r)
      rw [left_inj_snd h hab hsa hsb hZ hne hr hr' (e.symm.trans e')])
  exact ⟨e, he, fun Z hr => not_right_and_left h hab hsa hsb hZ hne hr (he Z)⟩

end Face

end LadybugFace

end KhovanovB
