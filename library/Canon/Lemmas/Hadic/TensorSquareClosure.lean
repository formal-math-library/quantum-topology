/-
The completed tensor square of a subalgebra inside the closure of the span of its tensors.
-/
import Canon.Hadic.Convergent
import Canon.Lemmas.Hadic.Completion

/-!
# The completed tensor square of a subalgebra

Let `B` be a subalgebra of a `k⟦X⟧`-algebra `A`, and `h = X`.  The image of `B ⊗̂ B` in `A ⊗̂ A`
under the map induced by the inclusion lies in the closure, for the `h`-adic topology, of the
span of the tensors `x ⊗̂ y` with `x` and `y` in `B`
(`Hadic.mem_closure_of_mem_range_completedTensorMap_val`): an element of `B ⊗̂ B` is a finite sum
of tensors up to a multiple of `hⁿ`, for every `n`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The image in `A ⊗̂ A` of the completed tensor square of a subalgebra `B` of `A` lies in the
closure of the span of the tensors `x ⊗̂ y` with `x` and `y` in `B`. -/
theorem mem_closure_of_mem_range_completedTensorMap_val {B : Subalgebra k⟦X⟧ A}
    {z : completedTensor k A A} (hz : z ∈ (completedTensorMap k B.val B.val).range) :
    z ∈ closure k (Submodule.span k⟦X⟧ {z | ∃ x ∈ B, ∃ y ∈ B, tmul k x y = z}) := by
  have hspan : ∀ s : TensorProduct k⟦X⟧ B B,
      completedTensorMap k B.val B.val (toCompletion k _ s) ∈
        Submodule.span k⟦X⟧ {z | ∃ x ∈ B, ∃ y ∈ B, tmul k x y = z} := fun s => by
    induction s using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact zero_mem _
    | tmul a b => exact Submodule.subset_span ⟨a, a.2, b, b.2, rfl⟩
    | add s t hs ht =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hs ht
  obtain ⟨ζ, rfl⟩ := (AlgHom.mem_range _).1 hz
  intro n
  obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k _ ζ n
  exact ⟨_, hspan s, completedTensorMap k B.val B.val y, by
    rw [map_add, map_smul, add_sub_cancel_left]⟩

end Hadic
