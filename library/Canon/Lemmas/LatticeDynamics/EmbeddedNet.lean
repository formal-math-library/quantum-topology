/-
Operators of a subsystem as operators of the whole system.
-/
import Canon.Lemmas.LatticeDynamics.OperatorNet
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Embedding the operators of a subsystem

For an injection `f` of sites `X` into sites `Y`, an operator on the system `X` with basis states
`L (f x)` becomes an operator on the system `Y` by tensoring with the identity at the sites
outside the range of `f`.

* `LatticeDynamics.embedOperator`: this homomorphism of star algebras.
-/

open scoped Kronecker
open Quantum

namespace LatticeDynamics

/-- Renaming the indices of square matrices, as an isomorphism of star algebras. -/
def reindexStarHom {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) : Matrix m m ℂ →⋆ₐ[ℂ] Matrix n n ℂ :=
  { (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom with
    map_star' := fun A => (Matrix.conjTranspose_reindex e e A).symm }

section Injective

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)] [∀ x, Nonempty (L x)]

/-- `A ↦ A ⊗ Id` is injective when every site has a state. -/
theorem localOpHom_injective (S : Finset X) : Function.Injective (localOpHom (L := L) S) := by
  intro A B h
  simp only [localOpHom_apply, localOpOn, EmbeddingLike.apply_eq_iff_eq] at h
  ext u v
  obtain ⟨z⟩ : Nonempty (∀ x, L x) := inferInstance
  simpa +contextual using congrFun (congrFun h fun i => if hi : i ∈ S then u ⟨i, hi⟩ else z i)
    fun i => if hi : i ∈ S then v ⟨i, hi⟩ else z i

end Injective

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {L : Y → Type*}
  [∀ y, Fintype (L y)] [∀ y, DecidableEq (L y)]

variable (L)

/-- Configurations on a set of sites of the subsystem and on its image. -/
noncomputable def configEquiv (f : X ↪ Y) (S : Finset X) :
    (∀ i : S, L (f i)) ≃ ∀ j : S.map f, L j :=
  Equiv.piCongrLeft (fun j : S.map f => L j)
    (Equiv.ofBijective (fun i : S => (⟨f i, Finset.mem_map_of_mem f i.2⟩ : S.map f))
      ⟨fun i j h => Subtype.ext (f.injective (congrArg Subtype.val h)), fun j => by
        obtain ⟨i, hi, hij⟩ := Finset.mem_map.1 j.2
        exact ⟨⟨i, hi⟩, Subtype.ext hij⟩⟩)

/-- An operator of the subsystem as an operator of the whole system, tensored with the identity
off the range of `f`. -/
noncomputable def embedOperator (f : X ↪ Y) :
    (EuclideanSpace ℂ (∀ x, L (f x)) →L[ℂ] EuclideanSpace ℂ (∀ x, L (f x))) →⋆ₐ[ℂ]
      (EuclideanSpace ℂ (∀ y, L y) →L[ℂ] EuclideanSpace ℂ (∀ y, L y)) :=
  ((localOpHom (Finset.univ.map f)).comp (reindexStarHom
      (({ toFun := fun u i => u i
          invFun := fun w x => w ⟨x, Finset.mem_univ x⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } :
        (∀ x, L (f x)) ≃ ∀ i : (Finset.univ : Finset X), L (f i)).trans
          (configEquiv L f Finset.univ)))).comp
    ((Matrix.toEuclideanCLM (n := ∀ x, L (f x)) (𝕜 := ℂ)).symm :
      _ →⋆ₐ[ℂ] Matrix (∀ x, L (f x)) (∀ x, L (f x)) ℂ)

/-- The matrix of an embedded operator. -/
theorem toEuclideanCLM_symm_embedOperator (f : X ↪ Y)
    (O : EuclideanSpace ℂ (∀ x, L (f x)) →L[ℂ] EuclideanSpace ℂ (∀ x, L (f x))) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (embedOperator L f O) =
      Matrix.of fun u v : ∀ y, L y =>
        if ∀ y, y ∉ Finset.univ.map f → u y = v y then
          (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O (fun x => u (f x)) (fun x => v (f x))
        else 0 :=
  StarAlgEquiv.symm_apply_apply _ _

/-- The embedding sends `A ⊗ Id` to `A ⊗ Id`. -/
theorem embedOperator_localOpOn (f : X ↪ Y) (S : Finset X)
    (A : Matrix (∀ i : S, L (f i)) (∀ i : S, L (f i)) ℂ) :
    embedOperator L f (localOpOn (L := fun x => L (f x)) S A)
      = localOpOn (S.map f) (A.reindex (configEquiv L f S) (configEquiv L f S)) := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
  rw [toEuclideanCLM_symm_embedOperator, localOpOn, localOpOn, StarAlgEquiv.symm_apply_apply,
    StarAlgEquiv.symm_apply_apply]
  ext u v
  simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, ← ite_and]
  refine if_congr ⟨fun h y hy => ?_, fun h => ⟨fun y hy => ?_, fun x hx => ?_⟩⟩ rfl rfl
  · by_cases hy' : y ∈ Finset.univ.map f
    · obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hy'
      exact h.2 x fun hx => hy (Finset.mem_map_of_mem f hx)
    · exact h.1 y hy'
  · exact h y fun hy' => hy (Finset.map_subset_map.2 (Finset.subset_univ S) hy')
  · exact h (f x) ((Finset.mem_map' f).not.2 hx)

end LatticeDynamics
