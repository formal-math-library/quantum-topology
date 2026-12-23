/-
A division ring with independent cosets for a group inside a right-angled Artin group.
-/
import Canon.Lemmas.GroupTheory.BiOrder.MalcevNeumannField
import Canon.Lemmas.GroupTheory.BiOrder.RightAngledArtin
import Canon.Lemmas.GroupTheory.VirtualFibring.CosetSpan
import Mathlib.Algebra.Field.Rat

/-!
# Independent cosets in Malcev–Neumann series

A bi-orderable group, in particular a subgroup of a right-angled Artin group, embeds in the
multiplicative monoid of a division ring of characteristic zero in which its cosets are independent
over the division closures of subgroups (`VirtualFibring.CosetIndependent`): the ring of
Malcev–Neumann series with rational coefficients.
-/

namespace VirtualFibring

universe u

open Group.BiOrder

/-- The rational Malcev–Neumann series of a bi-orderable group: a division ring of characteristic
zero with independent cosets. -/
theorem exists_cosetIndependent {Γ : Type u} [Group Γ] (h : Group.BiOrderable Γ) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : CharZero D) (ι : Γ →* D),
      Function.Injective ι ∧ CosetIndependent ι := by
  obtain ⟨o, hl, hr⟩ := exists_linearOrder h
  let : LinearOrder Γ := o
  refine ⟨Series Γ ℚ, inferInstance, inferInstance, Series.ofGroup, Series.ofGroup_injective, ?_⟩
  exact fun H s x hx hg hsum => Series.eq_zero_of_sum_mul (g := id) hg
    (fun g hgs => Series.closure_le_subfield H (hx g hgs)) hsum

/-- A group inside a finitely generated right-angled Artin group has such a division ring. -/
theorem exists_cosetIndependent_of_injective {Γ : Type u} [Group Γ] {n : ℕ}
    {G : SimpleGraph (Fin n)} (f : Γ →* G.RightAngledArtinGroup) (hf : Function.Injective f) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : CharZero D) (ι : Γ →* D),
      Function.Injective ι ∧ CosetIndependent ι :=
  exists_cosetIndependent
    (biOrderable_of_injective f hf (SimpleGraph.RightAngledArtinGroup.biOrderable G))

end VirtualFibring
