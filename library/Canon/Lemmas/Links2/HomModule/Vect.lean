/-
The one-object 2-category of vector spaces.
-/
import Canon.Lemmas.Bicategory.Presemisimple.VectDeloop
import Canon.Lemmas.TensorCat.VecFusion

/-!
# The one-object 2-category of vector spaces

The 1-endomorphisms of the one object are the finite-dimensional vector spaces, composed by the
tensor product. They form a finite semisimple category.

## Main definitions

* `Published2.HomModule.pt K`: the object.
* `Published2.HomModule.dim K V`: the dimension of a 1-endomorphism.
-/

namespace Published2.HomModule

open CategoryTheory

variable (K : Type) [Field K]

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The object of the one-object 2-category of vector spaces. -/
abbrev pt : MonoidalSingleObj (FGModuleCat.{0} K) := .star _

/-- The dimension of a 1-endomorphism, which is a vector space. -/
noncomputable def dim (V : pt K ⟶ pt K) : ℕ :=
  Module.finrank K (show FGModuleCat.{0} K from V)

/-- The dimensions of vector spaces multiply under composition. -/
theorem dim_comp (V W : pt K ⟶ pt K) : dim K (V ≫ W) = dim K V * dim K W :=
  DeloopVect.finrank_tensorObj _ _

/-- There are vector spaces of each dimension. -/
theorem exists_dim_eq (n : ℕ) : ∃ V, dim K V = n :=
  ⟨DeloopVect.oneCell K (.of K (Fin n → K)), Module.finrank_fin_fun K⟩

/-- The category of vector spaces is finite. -/
theorem isFiniteAbelian_hom (a b : MonoidalSingleObj (FGModuleCat.{0} K)) :
    TensorCat.IsFiniteAbelian K (a ⟶ b) :=
  TensorCat.fgModuleCat_isFiniteAbelian

/-- The category of vector spaces is semisimple. -/
theorem isSemisimple_hom (a b : MonoidalSingleObj (FGModuleCat.{0} K)) :
    TensorCat.IsSemisimple (a ⟶ b) :=
  TensorCat.fgModuleCat_isSemisimple

end Published2.HomModule
