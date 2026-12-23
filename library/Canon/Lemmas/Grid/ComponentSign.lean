import Canon.Lemmas.Grid.Diagram
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The sign of the permutation of the columns of a grid diagram

The permutation `Grid.Diagram.next` of the columns of a grid diagram of grid number `n` has no
fixed point, so its cycles are the components of the link drawn by the diagram and the lengths of
the cycles add up to `n`.  Hence its sign is `(-1) ^ (n + ℓ)`, where `ℓ` is the number of
components.

## Main results

* `Grid.Diagram.support_next`: every column is moved by `next`.
* `Grid.Diagram.card_component`: the number of components is the number of cycles of `next`.
* `Grid.Diagram.sign_next`: the sign of `next` is `(-1) ^ (n + ℓ)`.
-/

namespace Grid.Diagram

open Equiv

variable {n : ℕ}

/-- Every column is moved by the permutation `next`. -/
theorem support_next (G : Diagram n) : G.next.support = Finset.univ :=
  Finset.eq_univ_of_forall fun i => Perm.mem_support.mpr (G.next_ne i)

/-- The lengths of the cycles of the permutation `next` add up to the grid number. -/
theorem sum_cycleType_next (G : Diagram n) : G.next.cycleType.sum = n := by
  rw [Perm.sum_cycleType, support_next, Finset.card_univ, Fintype.card_fin]

/-- The number of components of the link drawn by a grid diagram is the number of cycles of the
permutation `next`. -/
theorem card_component (G : Diagram n) :
    Fintype.card G.Component = Multiset.card G.next.cycleType := by
  have hmem : ∀ i : Fin n, G.next.cycleOf i ∈ G.next.cycleFactorsFinset := fun i =>
    Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr (G.next_ne i))
  let φ : G.Component → G.next.cycleFactorsFinset :=
    Quotient.lift (s := Perm.SameCycle.setoid G.next) (fun i => ⟨G.next.cycleOf i, hmem i⟩)
      fun i j (h : G.next.SameCycle i j) => Subtype.ext h.cycleOf_eq
  have hφ : Function.Bijective φ := by
    constructor
    · intro c d
      induction c using Quotient.inductionOn with | _ i
      induction d using Quotient.inductionOn with | _ j
      intro h
      exact Quotient.sound (s := Perm.SameCycle.setoid G.next)
        ((Perm.sameCycle_iff_cycleOf_eq_of_mem_support (Perm.mem_support.mpr (G.next_ne i))
          (Perm.mem_support.mpr (G.next_ne j))).mpr (congrArg Subtype.val h))
    · rintro ⟨c, hc⟩
      obtain ⟨a, ha⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      exact ⟨Quotient.mk (Perm.SameCycle.setoid G.next) a,
        Subtype.ext (Perm.cycle_is_cycleOf ha hc).symm⟩
  rw [Fintype.card_of_bijective hφ, Fintype.card_coe, Perm.cycleType_def, Multiset.card_map]
  rfl

/-- The sign of the permutation `next` of the columns of a grid diagram of grid number `n` with
`ℓ` components is `(-1) ^ (n + ℓ)`. -/
theorem sign_next (G : Diagram n) :
    ((Perm.sign G.next : ℤˣ) : ℤ) = (-1) ^ (n + Fintype.card G.Component) := by
  rw [Perm.sign_of_cycleType, sum_cycleType_next, card_component]
  simp

end Grid.Diagram

