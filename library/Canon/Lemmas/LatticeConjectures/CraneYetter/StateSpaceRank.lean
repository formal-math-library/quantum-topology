/-
The state space of the Crane–Yetter theory as the range of the state sum.
-/
import Canon.CraneYetter.StateSpace
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The state space and the rank of the state sum

The dimension of the state space of a cylinder is the rank of its state sum, and cylinders with
equal state sums have linearly equivalent state spaces. The definition of the state space is used
in `nonempty_stateSpace_linearEquiv_range` alone.

## Main results

* `LatticeConjectures.finrank_stateSpace_eq_rank`: the dimension is the rank.
* `LatticeConjectures.nonempty_stateSpace_linearEquiv`: equal state sums give equivalent state
  spaces.
-/

open CategoryTheory MonoidalCategory CraneYetter TensorCat

universe w v u

namespace LatticeConjectures

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} [Finite I] (S : I → C)
  (hS : IsSimpleLabelling k θ S)
  {ι : I → I → I → I → Type*} [∀ a b c d, Finite (ι a b c d)]
  (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
  (Z : T.Cylinder) {o : T.Orientation 3} (ε : Z.Orientation o)

open Classical in
/-- The state space is the range of the state sum. -/
theorem nonempty_stateSpace_linearEquiv_range (hC : IsPremodular k θ := by assumption) :
    Nonempty (stateSpace k θ S hS B Z ε ≃ₗ[k]
      LinearMap.range (Matrix.toLin' (cylinderOperator k θ S B Z ε))) :=
  ⟨LinearEquiv.refl k _⟩

/-- The state space has finite dimension. -/
theorem finite_stateSpace (hC : IsPremodular k θ := by assumption) :
    Module.Finite k (stateSpace k θ S hS B Z ε) :=
  let ⟨e⟩ := nonempty_stateSpace_linearEquiv_range θ S hS B Z ε
  Module.Finite.equiv e.symm

/-- The dimension of the state space is the rank of the state sum. -/
theorem finrank_stateSpace_eq_rank {hC : IsPremodular k θ} :
    Module.finrank k (stateSpace k θ S hS B Z ε) = (cylinderOperator k θ S B Z ε).rank := by
  obtain ⟨e⟩ := nonempty_stateSpace_linearEquiv_range θ S hS B Z ε
  rw [e.finrank_eq]
  rfl

/-- Cylinders with equal state sums have linearly equivalent state spaces. -/
theorem nonempty_stateSpace_linearEquiv {Z' : T.Cylinder} {o' : T.Orientation 3}
    {ε' : Z'.Orientation o'} (h : cylinderOperator k θ S B Z ε = cylinderOperator k θ S B Z' ε')
    (hC : IsPremodular k θ := by assumption) :
    Nonempty (stateSpace k θ S hS B Z ε ≃ₗ[k] stateSpace k θ S hS B Z' ε') := by
  obtain ⟨e⟩ := nonempty_stateSpace_linearEquiv_range θ S hS B Z ε
  obtain ⟨e'⟩ := nonempty_stateSpace_linearEquiv_range θ S hS B Z' ε'
  exact ⟨e.trans ((LinearEquiv.ofEq _ _ (by rw [h])).trans e'.symm)⟩

end LatticeConjectures
