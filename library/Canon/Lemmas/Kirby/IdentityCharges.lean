/-
The charges of the identity diagram of one pair of ends.
-/
import Canon.Kirby.HandlebodyCategory
import Canon.Lemmas.Kirby.ChargeRelation

/-!
# Charges through the identity diagram

The identity diagram of one pair of ends passes exactly the opposite charges `a`, `-a` of a pair,
with value zero: the dotted unknot forces the charge of the top arc to be that of the bottom arc.

## Main results

* `Kirby.KirbyDiagram.charges_idDiagram_one`.
-/

namespace Kirby.KirbyDiagram

/-- The identity diagram of one pair passes opposite charges, unchanged and with value zero. -/
theorem charges_idDiagram_one {V S : Type*} [AddCommGroup V] [AddCommGroup S] (β : V →+ V →+ S)
    (X Y : List V) (s : S) :
    charges β (idDiagram 1) X Y s ↔ ∃ a, X = [a, -a] ∧ Y = [a, -a] ∧ s = 0 := by
  constructor
  · rintro ⟨X₁, X₂, Y₁, Y₂, s₁, s₂, rfl, rfl, rfl, ⟨rfl, h₁, rfl⟩,
      Z, _, _, rfl, ⟨P, Q, P', Q', _, _, rfl, rfl, rfl, ⟨rfl, hP, rfl⟩, rfl, ⟨c, rfl⟩, rfl⟩,
      A, B, A', B', _, _, e, rfl, rfl, ⟨W, _, _, rfl,
        ⟨S', T, _, T', _, _, rfl, rfl, rfl, ⟨rfl, hS, rfl⟩, hT, hs, rfl, rfl⟩,
        U, U', _, _, _, _, e', rfl, rfl, ⟨rfl, ⟨x, rfl⟩, rfl⟩, rfl, hV, rfl⟩, rfl, hB, rfl⟩
    obtain rfl := List.eq_nil_of_length_eq_zero h₁
    obtain ⟨p₁, p₂, rfl⟩ := List.length_eq_two.1 hP
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hS
    obtain ⟨t₁, t₂, rfl⟩ := List.length_eq_two.1 hT
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hV
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hB
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨rfl, rfl, rfl⟩ := e'
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    obtain rfl : c = p₁ := (neg_add_eq_zero.1 hs).symm
    exact ⟨c, by simp, by simp, by simp⟩
  · rintro ⟨a, rfl, rfl, rfl⟩
    exact ⟨[], [a, -a], [], [a, -a], 0, 0, rfl, rfl, (add_zero 0).symm, ⟨rfl, rfl, rfl⟩,
      [a, -a, a, -a], 0, 0, (add_zero 0).symm,
      ⟨[a, -a], [], [a, -a], [a, -a], 0, 0, rfl, rfl, (add_zero 0).symm, ⟨rfl, rfl, rfl⟩,
        rfl, ⟨a, rfl⟩, rfl⟩,
      [a, -a, a], [-a], [a], [-a], 0, 0, rfl, rfl, (add_zero 0).symm,
      ⟨[a, -a, a], 0, 0, (add_zero 0).symm,
        ⟨[a], [-a, a], [a], [-a, a], 0, 0, rfl, rfl, (add_zero 0).symm, ⟨rfl, rfl, rfl⟩,
          rfl, by simp, rfl, rfl⟩,
        [a, -a], [a], [], [a], 0, 0, rfl, rfl, (add_zero 0).symm, ⟨rfl, ⟨a, rfl⟩, rfl⟩,
        rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

end Kirby.KirbyDiagram
