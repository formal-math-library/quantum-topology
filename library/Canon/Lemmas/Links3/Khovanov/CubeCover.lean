/-
The flow category of a diagram on the cube covers the cube flow category.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Composites
import Canon.Published3.Khovanov.FlowCover
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The cover of the cube flow category

* `Published3.isFlowCover_toCube`: the functor from the flow category of a diagram on the cube to
  the cube flow category is a cover.
-/

universe u

open CategoryTheory StatementNotions StatementNotions.FlowCategory
open scoped ContDiff

namespace Published3

variable {n : ℕ}
  (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u})

/-- Discretely many copies of a space cover the space. -/
theorem isCoveringMap_copies {A B P : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [Subsingleton B] [TopologicalSpace P] (s : A → B) :
    IsCoveringMap fun q : A × P => (s q.1, q.2) := fun _ => by
  have hs : Continuous s := continuous_of_discreteTopology
  let H : ((fun q : A × P => (s q.1, q.2)) ⁻¹' Set.univ) ≃ₜ ↥(Set.univ : Set (B × P)) × A :=
    { toFun := fun q => (⟨(s q.1.1, q.1.2), trivial⟩, q.1.1)
      invFun := fun q => ⟨(q.2, q.1.1.2), trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun q => Prod.ext (Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage ⟨inferInstance, Set.univ, trivial, isOpen_univ,
    isOpen_univ, H, fun _ => rfl⟩

/-- Every space covers itself. -/
theorem isCoveringMap_self (P : Type*) [TopologicalSpace P] : IsCoveringMap fun p : P => p :=
  fun _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, Set.univ,
    trivial, isOpen_univ, isOpen_univ, (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩

/-- **The flow category of a diagram on the cube covers the cube flow category.** -/
theorem isFlowCover_toCube : IsFlowCover (toCube F) :=
  ⟨fun _ => rfl, fun x y => ⟨isCoveringMap_copies (A := x.Sheet y)
      (B := ((toCube F).obj x).Sheet ((toCube F).obj y))
      (P := permutohedron (dropped x.vertex y.vertex)) fun s => pointSheet s.1,
    fun f _ g h e => by
      obtain ⟨w, k, k', hw, hk⟩ := exists_comp_eq_of_toCube f g h e
      exact ⟨w, k, k', congrArg Burnside.Cube.weight hw, hk⟩,
    fun s => ⟨Set.univ, id, isOpen_univ, contDiffOn_id, fun p => ⟨trivial, rfl, by
      rw [fderiv_id]; exact Set.bijOn_id _⟩⟩⟩⟩

end Published3
