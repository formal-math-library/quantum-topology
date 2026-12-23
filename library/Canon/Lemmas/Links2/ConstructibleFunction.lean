import Canon.Published2.ConstructibleFunction
import Mathlib.Topology.NoetherianSpace

/-!
# Constructible functions on subsets

In a Noetherian space, a function on a constructible subset is constructible for the subspace
topology exactly when it takes finitely many values, each on a constructible set of the whole space.

## Main results

* `Published2.isConstructible_image_val_iff`: constructible subsets of a constructible subspace.
* `Published2.isConstructibleFunction_domRestrict_iff`: constructible functions on a constructible
  subspace.
-/

namespace Published2

open Topology TopologicalSpace

variable {X A : Type*} [TopologicalSpace X] [NoetherianSpace X] {S : Set X}

/-- The constructible subsets of a constructible subspace are its subsets that are constructible in
the whole space. -/
theorem isConstructible_image_val_iff (hS : IsConstructible S) (t : Set S) :
    IsConstructible (Subtype.val '' t : Set X) ↔ IsConstructible t := by
  constructor
  · intro h
    rw [← Set.preimage_image_eq t Subtype.val_injective]
    exact h.preimage continuous_subtype_val fun s _ _ _ _ _ => NoetherianSpace.isCompact _
  · intro h
    induction h using BooleanSubalgebra.closure_bot_sup_induction with
    | mem U hU =>
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU.1
      rw [Subtype.image_preimage_coe]
      exact hS.inter ((NoetherianSpace.isCompact V).isConstructible hV)
    | bot => simp
    | sup U _ V _ hU hV =>
      have e : Subtype.val '' (U ⊔ V) = Subtype.val '' U ∪ Subtype.val '' V := Set.image_union ..
      rw [e]
      exact hU.union hV
    | compl U _ hU =>
      have e : Subtype.val '' Uᶜ = S \ (Subtype.val '' U) := by
        ext x
        simp
      rw [e]
      exact hS.sdiff hU

/-- A function is constructible on a constructible subspace exactly when it takes finitely many
values there, each on a constructible set. -/
theorem isConstructibleFunction_domRestrict_iff (hS : IsConstructible S) (f : X → A) :
    IsConstructibleFunction (S.domRestrict f) ↔
      (f '' S).Finite ∧ ∀ a, IsConstructible (S ∩ f ⁻¹' {a}) := by
  rw [IsConstructibleFunction, Set.range_domRestrict]
  refine and_congr_right fun _ => forall_congr' fun a => ?_
  rw [← isConstructible_image_val_iff hS, Set.domRestrict_eq, Set.preimage_comp, Subtype.image_preimage_coe]

end Published2
