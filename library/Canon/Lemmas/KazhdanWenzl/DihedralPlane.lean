/-
Examples for braided categorifications: categories that categorify their own Grothendieck
ring, exact pairings of a matrix representation with itself from an invariant bilinear form,
the plane representation of the dihedral group of order six, and the matrices that commute
with the orthogonal and symplectic groups.
-/
import Canon.Lemmas.Grothendieck.PerronValues
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.RepDihedral
import Canon.Lemmas.TensorCat.RepParity
import Canon.Lemmas.TensorCat.SignRep
import Canon.TensorCat.Categorification
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Character
import Canon.TensorCat.Categorification

/-!
# The plane representation of the dihedral group of order six, and related examples

This file holds no notion of the library. It supplies the facts behind the tests of braided
categorifications and of the self-duality scalar.

## Categories that categorify their own Grothendieck ring

Every semisimple tensor category `C` is a semisimple categorification of the ring
`TensorCat.GrothendieckRing C` with the classes of its simple objects as distinguished set,
through the identity isomorphism (`TubaWenzl.isSemisimpleCategorification_refl`); this is
recorded for the finite-dimensional complex representations of the dihedral group of order
six.

## The tensor square of the plane representation

The dihedral group of order six is a finite subgroup of the orthogonal group of the plane, and
its plane representation `V` behaves like the vector representation of an orthogonal group:
`V ⊗ V` is the sum of three simple representations, a copy of `V` inside the symmetric
tensors, the determinant representation spanned by the antisymmetric tensor, and the unit
representation spanned by an invariant symmetric tensor. In the symmetric braided category
`FDRep ℂ (DihedralGroup 3)`:

* each of the three spaces of morphisms `Y ⟶ V ⊗ V`, for `Y` the plane, the determinant
  representation and the unit, has dimension one (`TubaWenzl.finrank_plane_hom`,
  `TubaWenzl.finrank_sign_hom`, `TubaWenzl.finrank_unit_hom`), by the inner product of
  characters;
* the braiding of `V` with itself fixes the morphisms from the plane and from the unit and
  negates those from the determinant representation (`TubaWenzl.plane_hom_comp_braiding`,
  `TubaWenzl.unit_hom_comp_braiding`, `TubaWenzl.sign_hom_comp_braiding`);
* the invariant symmetric form, with Gram matrix `TubaWenzl.cartanForm`, makes `V` its own
  dual (`TubaWenzl.exists_exactPairing_dihedralPlane`).

## Exact pairings of an object with itself

* `TubaWenzl.exactPairing_scalar_unique`: when all endomorphisms of an object `X` of a linear
  monoidal category are scalar, the composite of the coevaluation with the evaluation is the
  same for all exact pairings of `X` with itself.
* `TubaWenzl.repPairing`: a representation of a monoid on a space of column vectors by matrices
  `A g`, a Gram matrix `M` with `(A g)ᵀ * M * A g = M` and a matrix `N` with `M * N = 1` and
  `A g * N * (A g)ᵀ = N` give an exact pairing of the representation with itself. Its
  evaluation is the bilinear form of `M`, its coevaluation the tensor with coefficients `N`,
  and the composite is the scalar `∑ i j, N i j * M i j` (`TubaWenzl.repPairing_comp`): the
  dimension for a symmetric form, minus the dimension for an alternating one.

## Matrices that commute with the orthogonal and symplectic groups

* `TubaWenzl.exists_eq_smul_one_of_commute_orthogonal`,
  `TubaWenzl.exists_eq_smul_one_of_commute_symplectic`: a matrix that commutes with all
  orthogonal matrices, or with all symplectic matrices, is scalar. So the endomorphisms of the
  vector representations of these groups are scalar.
-/

open CategoryTheory MonoidalCategory TensorProduct TensorCat TensorCat.RepParity
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TubaWenzl

/-! ### Categories that categorify their own Grothendieck ring -/

section SelfCategorification

universe w v u

/-- A semisimple tensor category is a categorification of its own Grothendieck ring, with
the classes of simple objects as distinguished set, through the identity isomorphism. -/
theorem isSemisimpleCategorification_refl (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (h : IsTensor k C)
    (hs : IsSemisimple C) :
    IsSemisimpleCategorification k C (GrothendieckRing.simpleClasses C)
      (RingEquiv.refl (GrothendieckRing C)) :=
  ⟨h, hs, Set.image_id _⟩

/-- The finite-dimensional complex representations of the dihedral group of order six form a
tensor category over the complex numbers. -/
theorem isTensor_fdRep_dihedralThree : IsTensor ℂ (FDRep ℂ (DihedralGroup 3)) :=
  (fdRep_isFusion ℂ (DihedralGroup 3)).toIsTensor

/-- The finite-dimensional complex representations of the dihedral group of order six
categorify their own Grothendieck ring. -/
theorem isSemisimpleCategorification_fdRep_dihedralThree :
    IsSemisimpleCategorification ℂ (FDRep ℂ (DihedralGroup 3))
      (GrothendieckRing.simpleClasses (FDRep ℂ (DihedralGroup 3)))
      (RingEquiv.refl (GrothendieckRing (FDRep ℂ (DihedralGroup 3)))) :=
  isSemisimpleCategorification_refl ℂ _ isTensor_fdRep_dihedralThree
    (fdRep_isFusion ℂ (DihedralGroup 3)).toIsSemisimple

end SelfCategorification

/-! ### Exact pairings of an object with itself -/

section ScalarUnique

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Two exact pairings of an object with itself, all of whose endomorphisms are scalar, have
the same composite of the coevaluation with the evaluation. -/
theorem exactPairing_scalar_unique {X : C} (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (p p' : ExactPairing X X) :
    p.coevaluation' ≫ p.evaluation' = p'.coevaluation' ≫ p'.evaluation' := by
  let h : HasRightDual X := { rightDual := X, exact := p }
  let h' : HasRightDual X := { rightDual := X, exact := p' }
  obtain ⟨c, hc⟩ := hX (@rightAdjointMate C _ _ X X h' h (𝟙 X))
  have h1 := @coevaluation_comp_rightAdjointMate C _ _ X X h' h (𝟙 X)
  have h2 := @rightAdjointMate_comp_evaluation C _ _ X X h' h (𝟙 X)
  rw [hc] at h1 h2
  have e1 : p'.coevaluation' = c • p.coevaluation' := by
    have h3 : p.coevaluation' ≫ X ◁ (c • 𝟙 X) = p'.coevaluation' ≫ 𝟙 X ▷ X := h1
    rw [id_whiskerRight, Category.comp_id] at h3
    rw [← h3, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.comp_smul,
      Category.comp_id]
  have e2 : p.evaluation' = c • p'.evaluation' := by
    have h3 : (c • 𝟙 X) ▷ X ≫ p'.evaluation' = X ◁ 𝟙 X ≫ p.evaluation' := h2
    rw [whiskerLeft_id, Category.id_comp] at h3
    rw [← h3, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Category.id_comp]
  rw [e1, e2, Linear.smul_comp, Linear.comp_smul]

end ScalarUnique

section ActionPairing

universe w v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {G : Type w} [Monoid G]

/-- An exact pairing of the underlying object of an action of a monoid with itself, whose
coevaluation and evaluation are invariant under the monoid, is an exact pairing of the action
with itself. -/
abbrev actionPairing (X : Action V G) (p : ExactPairing X.V X.V)
    (hc : ∀ g : G, p.coevaluation' ≫ (X.ρ g ⊗ₘ X.ρ g) = p.coevaluation')
    (he : ∀ g : G, (X.ρ g ⊗ₘ X.ρ g) ≫ p.evaluation' = p.evaluation') : ExactPairing X X where
  coevaluation' :=
    { hom := p.coevaluation'
      comm := fun g => by
        change 𝟙 _ ≫ p.coevaluation' = p.coevaluation' ≫ (X.ρ g ⊗ₘ X.ρ g)
        rw [hc, Category.id_comp] }
  evaluation' :=
    { hom := p.evaluation'
      comm := fun g => by
        change (X.ρ g ⊗ₘ X.ρ g) ≫ p.evaluation' = p.evaluation' ≫ 𝟙 _
        rw [he, Category.comp_id] }
  coevaluation_evaluation' := by
    ext
    simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom,
      Action.associator_inv_hom, Action.rightUnitor_hom_hom, Action.leftUnitor_inv_hom]
    exact p.coevaluation_evaluation'
  evaluation_coevaluation' := by
    ext
    simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom,
      Action.associator_hom_hom, Action.leftUnitor_hom_hom, Action.rightUnitor_inv_hom]
    exact p.evaluation_coevaluation'

end ActionPairing

noncomputable section MatrixPairing

universe u

section Vec

variable (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- The exact pairing of a finite-dimensional vector space `V` with itself given by a tensor
`t` of `V ⊗ V`, the image of `1` under the coevaluation, and a linear form `B` on `V ⊗ V`, the
evaluation, that satisfy the two triangle identities. -/
abbrev vecPairing (t : V ⊗[k] V) (B : V ⊗[k] V →ₗ[k] k)
    (h1 : ∀ y : V, (LinearMap.rTensor V B) ((TensorProduct.assoc k V V V).symm (y ⊗ₜ[k] t)) =
      (1 : k) ⊗ₜ[k] y)
    (h2 : ∀ x : V, (LinearMap.lTensor V B) ((TensorProduct.assoc k V V V) (t ⊗ₜ[k] x)) =
      x ⊗ₜ[k] (1 : k)) :
    ExactPairing (FGModuleCat.of k V) (FGModuleCat.of k V) where
  coevaluation' := FGModuleCat.ofHom (LinearMap.toSpanSingleton k (V ⊗[k] V) t)
  evaluation' := FGModuleCat.ofHom B
  coevaluation_evaluation' := by
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro y c
    change (LinearMap.rTensor V B) ((TensorProduct.assoc k V V V).symm (y ⊗ₜ[k] (c • t))) =
      (1 : k) ⊗ₜ[k] (c • y)
    rw [tmul_smul, map_smul, map_smul, h1, tmul_smul]
  evaluation_coevaluation' := by
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro c x
    change (LinearMap.lTensor V B) ((TensorProduct.assoc k V V V) ((c • t) ⊗ₜ[k] x)) =
      (c • x) ⊗ₜ[k] (1 : k)
    rw [← smul_tmul', map_smul, map_smul, h2, smul_tmul']

/-- The coevaluation of `vecPairing` followed by its evaluation is the value of the linear
form on the tensor. -/
theorem vecPairing_comp (t : V ⊗[k] V) (B : V ⊗[k] V →ₗ[k] k)
    (h1 : ∀ y : V, (LinearMap.rTensor V B) ((TensorProduct.assoc k V V V).symm (y ⊗ₜ[k] t)) =
      (1 : k) ⊗ₜ[k] y)
    (h2 : ∀ x : V, (LinearMap.lTensor V B) ((TensorProduct.assoc k V V V) (t ⊗ₜ[k] x)) =
      x ⊗ₜ[k] (1 : k)) :
    (vecPairing k V t B h1 h2).coevaluation' ≫ (vecPairing k V t B h1 h2).evaluation' =
      B t • 𝟙 (𝟙_ (FGModuleCat k)) := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext_ring
  change B ((1 : k) • t) = B t • (1 : k)
  rw [one_smul, smul_eq_mul, mul_one]

end Vec

variable {k : Type u} [Field k] {n : Type u} [Fintype n] [DecidableEq n]

/-- The tensor `∑ i j, N i j • e i ⊗ e j` of the space of column vectors with a given matrix
of coefficients in the standard basis. -/
def matrixTensor (N : Matrix n n k) : (n → k) ⊗[k] (n → k) :=
  ∑ p : n × n, N p.1 p.2 • (Pi.single p.1 (1 : k) ⊗ₜ[k] Pi.single p.2 (1 : k))

/-- The bilinear form with a given Gram matrix in the standard basis, as a linear form on the
tensor square of the space of column vectors. -/
def matrixForm (M : Matrix n n k) : (n → k) ⊗[k] (n → k) →ₗ[k] k :=
  TensorProduct.lift (Matrix.toBilin' M)

/-- The form of `M` on two standard basis vectors is an entry of `M`. -/
theorem matrixForm_tmul_single (M : Matrix n n k) (i j : n) :
    matrixForm M (Pi.single i (1 : k) ⊗ₜ[k] Pi.single j (1 : k)) = M i j :=
  (lift.tmul _ _).trans (Matrix.toBilin'_single M i j)

/-- The form of `M` on the tensor of `N` is the sum of the products of their entries. -/
theorem matrixForm_matrixTensor (M N : Matrix n n k) :
    matrixForm M (matrixTensor N) = ∑ i, ∑ j, N i j * M i j := by
  simp only [matrixTensor, map_sum, map_smul, matrixForm_tmul_single, smul_eq_mul]
  exact Fintype.sum_prod_type' fun i j => N i j * M i j

/-- A pure tensor of two column vectors in terms of the standard basis. -/
theorem tmul_eq_sum (v w : n → k) :
    v ⊗ₜ[k] w =
      ∑ p : n × n, (v p.1 * w p.2) • (Pi.single p.1 (1 : k) ⊗ₜ[k] Pi.single p.2 (1 : k)) := by
  conv_lhs => rw [pi_eq_sum_univ' v, pi_eq_sum_univ' w]
  rw [Fintype.sum_prod_type]
  simp only [sum_tmul, tmul_sum, smul_tmul_smul]
  exact Finset.sum_comm

/-- A matrix `A` acting on both factors carries the tensor of `N` to the tensor of
`A * N * Aᵀ`. -/
theorem map_matrixTensor (A N : Matrix n n k) :
    TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' A) (matrixTensor N) =
      matrixTensor (A * N * A.transpose) := by
  simp only [matrixTensor, map_sum, map_smul, map_tmul, Matrix.toLin'_apply,
    Matrix.mulVec_single_one, tmul_eq_sum (A.col _) (A.col _), Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply, Matrix.col_apply]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The form of `M` after a matrix `A` acting on both factors is the form of `Aᵀ * M * A`. -/
theorem matrixForm_map (A M : Matrix n n k) (x : (n → k) ⊗[k] (n → k)) :
    matrixForm M (TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' A) x) =
      matrixForm (A.transpose * M * A) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    rw [map_tmul, matrixForm, lift.tmul, matrixForm, lift.tmul, ← Matrix.toBilin'_comp]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- First triangle identity for the tensor of `N` and the form of `M` when `M * N = 1`. -/
theorem matrix_snake_left (M N : Matrix n n k) (h : M * N = 1) (y : n → k) :
    LinearMap.rTensor (n → k) (matrixForm M)
        ((TensorProduct.assoc k (n → k) (n → k) (n → k)).symm (y ⊗ₜ[k] matrixTensor N)) =
      (1 : k) ⊗ₜ[k] y := by
  have key : LinearMap.rTensor (n → k) (matrixForm M) ∘ₗ
      (TensorProduct.assoc k (n → k) (n → k) (n → k)).symm.toLinearMap ∘ₗ
        (TensorProduct.mk k (n → k) ((n → k) ⊗[k] (n → k))).flip (matrixTensor N) =
      TensorProduct.mk k k (n → k) 1 := by
    refine LinearMap.pi_ext' fun l => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single,
      LinearMap.flip_apply, mk_apply, LinearEquiv.coe_coe]
    simp only [matrixTensor, tmul_sum, tmul_smul, map_sum, map_smul, assoc_symm_tmul,
      LinearMap.rTensor_tmul, matrixForm_tmul_single]
    have h1 : ∀ p : n × n, M l p.1 ⊗ₜ[k] (Pi.single p.2 (1 : k) : n → k) =
        M l p.1 • ((1 : k) ⊗ₜ[k] (Pi.single p.2 (1 : k) : n → k)) := fun p => by
      rw [smul_tmul', smul_eq_mul, mul_one]
    simp only [h1, smul_smul]
    rw [Fintype.sum_prod_type_right]
    have h2 : ∀ j : n,
        ∑ i : n, (N i j * M l i) • ((1 : k) ⊗ₜ[k] (Pi.single j (1 : k) : n → k)) =
          (if l = j then (1 : k) else 0) • ((1 : k) ⊗ₜ[k] (Pi.single j (1 : k) : n → k)) :=
      fun j => by
        rw [← Finset.sum_smul]
        congr 1
        have h3 := congrFun (congrFun h l) j
        rw [Matrix.mul_apply, Matrix.one_apply] at h3
        rw [← h3]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [h2, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact LinearMap.congr_fun key y

/-- Second triangle identity for the tensor of `N` and the form of `M` when `N * M = 1`. -/
theorem matrix_snake_right (M N : Matrix n n k) (h : N * M = 1) (x : n → k) :
    LinearMap.lTensor (n → k) (matrixForm M)
        ((TensorProduct.assoc k (n → k) (n → k) (n → k)) (matrixTensor N ⊗ₜ[k] x)) =
      x ⊗ₜ[k] (1 : k) := by
  have key : LinearMap.lTensor (n → k) (matrixForm M) ∘ₗ
      (TensorProduct.assoc k (n → k) (n → k) (n → k)).toLinearMap ∘ₗ
        TensorProduct.mk k ((n → k) ⊗[k] (n → k)) (n → k) (matrixTensor N) =
      (TensorProduct.mk k (n → k) k).flip 1 := by
    refine LinearMap.pi_ext' fun l => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single,
      LinearMap.flip_apply, mk_apply, LinearEquiv.coe_coe]
    simp only [matrixTensor, sum_tmul, ← smul_tmul', map_sum, map_smul, assoc_tmul,
      LinearMap.lTensor_tmul, matrixForm_tmul_single]
    have h1 : ∀ p : n × n, (Pi.single p.1 (1 : k) : n → k) ⊗ₜ[k] M p.2 l =
        M p.2 l • ((Pi.single p.1 (1 : k) : n → k) ⊗ₜ[k] (1 : k)) := fun p => by
      rw [← tmul_smul, smul_eq_mul, mul_one]
    simp only [h1, smul_smul]
    rw [Fintype.sum_prod_type]
    have h2 : ∀ i : n,
        ∑ j : n, (N i j * M j l) • ((Pi.single i (1 : k) : n → k) ⊗ₜ[k] (1 : k)) =
          (if i = l then (1 : k) else 0) • ((Pi.single i (1 : k) : n → k) ⊗ₜ[k] (1 : k)) :=
      fun i => by
        rw [← Finset.sum_smul]
        congr 1
        have h3 := congrFun (congrFun h i) l
        rw [Matrix.mul_apply, Matrix.one_apply] at h3
        exact h3
    simp only [h2, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact LinearMap.congr_fun key x

/-- The exact pairing of the space of column vectors with itself given by a Gram matrix `M` and
its inverse `N`: the evaluation is the form of `M`, the coevaluation sends `1` to the tensor
of `N`. -/
abbrev matrixPairing (M N : Matrix n n k) (hMN : M * N = 1) :
    ExactPairing (FGModuleCat.of k (n → k)) (FGModuleCat.of k (n → k)) :=
  vecPairing k (n → k) (matrixTensor N) (matrixForm M) (matrix_snake_left M N hMN)
    (matrix_snake_right M N (mul_eq_one_comm.1 hMN))

/-- The coevaluation of `matrixPairing` followed by its evaluation is the scalar
`∑ i j, N i j * M i j`. -/
theorem matrixPairing_comp (M N : Matrix n n k) (hMN : M * N = 1) :
    (matrixPairing M N hMN).coevaluation' ≫ (matrixPairing M N hMN).evaluation' =
      (∑ i, ∑ j, N i j * M i j) • 𝟙 (𝟙_ (FGModuleCat k)) := by
  rw [← matrixForm_matrixTensor]
  exact vecPairing_comp k (n → k) (matrixTensor N) (matrixForm M) _ _

variable {G : Type u} [Monoid G]

/-- The exact pairing with itself of a representation of a monoid on a space of column vectors
by matrices `A g`, given by a Gram matrix `M` and its inverse `N` that are invariant:
`(A g)ᵀ * M * A g = M` and `A g * N * (A g)ᵀ = N`. -/
abbrev repPairing (ρ : Representation k G (n → k)) (A : G → Matrix n n k)
    (hρ : ∀ g, ρ g = Matrix.toLin' (A g)) (M N : Matrix n n k) (hMN : M * N = 1)
    (hN : ∀ g, A g * N * (A g).transpose = N) (hM : ∀ g, (A g).transpose * M * A g = M) :
    ExactPairing (FDRep.of ρ) (FDRep.of ρ) :=
  actionPairing (V := FGModuleCat k) (FDRep.of ρ) (matrixPairing M N hMN)
    (fun g => by
      apply FGModuleCat.hom_ext
      apply LinearMap.ext_ring
      change TensorProduct.map (ρ g) (ρ g) ((1 : k) • matrixTensor N) = (1 : k) • matrixTensor N
      rw [one_smul, hρ, map_matrixTensor, hN])
    (fun g => by
      apply FGModuleCat.hom_ext
      ext x
      change matrixForm M (TensorProduct.map (ρ g) (ρ g) x) = matrixForm M x
      rw [hρ, matrixForm_map, hM])

/-- The coevaluation of `repPairing` followed by its evaluation is the scalar
`∑ i j, N i j * M i j`. -/
theorem repPairing_comp (ρ : Representation k G (n → k)) (A : G → Matrix n n k)
    (hρ : ∀ g, ρ g = Matrix.toLin' (A g)) (M N : Matrix n n k) (hMN : M * N = 1)
    (hN : ∀ g, A g * N * (A g).transpose = N) (hM : ∀ g, (A g).transpose * M * A g = M) :
    (repPairing ρ A hρ M N hMN hN hM).coevaluation' ≫
        (repPairing ρ A hρ M N hMN hN hM).evaluation' =
      (∑ i, ∑ j, N i j * M i j) • 𝟙 (𝟙_ (FDRep k G)) := by
  apply Action.Hom.ext
  exact matrixPairing_comp M N hMN

end MatrixPairing

/-! ### The plane representation -/

noncomputable section

/-- The plane representation of the dihedral group of order six. -/
def dihedralPlane : FDRep ℂ (DihedralGroup 3) := FDRep.of dihedralThreeRep

/-- The determinant character of the dihedral group of order six: the determinant of the integer
matrix of a group element, `1` on rotations and `-1` on reflections. -/
def dihedralDet : DihedralGroup 3 →* ℂ where
  toFun g := ((dihedralThreeMatrix g).det : ℤ)
  map_one' := by rw [dihedralThreeMatrix_one, Matrix.det_one, Int.cast_one]
  map_mul' a b := by rw [dihedralThreeMatrix_mul, Matrix.det_mul, Int.cast_mul]

/-- The determinant representation of the dihedral group of order six, of dimension one. -/
def dihedralSign : FDRep ℂ (DihedralGroup 3) := characterLine dihedralDet

/-- The antisymmetric tensor `e₀ ⊗ e₁ - e₁ ⊗ e₀` of the plane. -/
def wedge : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 1 1 - Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 0 1

/-- A vector of the plane in terms of the two coordinate vectors. -/
theorem vec_eq (v : Fin 2 → ℂ) : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp

/-- The antisymmetric part of a pure tensor of two combinations of the coordinate vectors. -/
theorem tmul_sub_tmul_aux (a b c d : ℂ) :
    (a • (Pi.single 0 1 : Fin 2 → ℂ) + b • Pi.single 1 1) ⊗ₜ[ℂ]
        (c • (Pi.single 0 1 : Fin 2 → ℂ) + d • Pi.single 1 1) -
      (c • (Pi.single 0 1 : Fin 2 → ℂ) + d • Pi.single 1 1) ⊗ₜ[ℂ]
        (a • (Pi.single 0 1 : Fin 2 → ℂ) + b • Pi.single 1 1) = (a * d - b * c) • wedge := by
  simp only [wedge, add_tmul, tmul_add, ← smul_tmul', tmul_smul]
  module

/-- The antisymmetric part of a pure tensor of the plane is a multiple of `wedge`. -/
theorem tmul_sub_tmul (v u : Fin 2 → ℂ) :
    v ⊗ₜ[ℂ] u - u ⊗ₜ[ℂ] v = (v 0 * u 1 - v 1 * u 0) • wedge := by
  have h := tmul_sub_tmul_aux (v 0) (v 1) (u 0) (u 1)
  rwa [← vec_eq v, ← vec_eq u] at h

/-- The linear functional `v ⊗ u ↦ v 0 * u 1` on tensors of the plane. -/
def coeffZeroOne : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1))

/-- The functional `coeffZeroOne` takes the value `1` on `wedge`. -/
theorem coeffZeroOne_wedge : coeffZeroOne wedge = 1 := by
  simp [coeffZeroOne, wedge]

/-- The antisymmetric tensor `wedge` is not zero. -/
theorem wedge_ne_zero : wedge ≠ 0 := fun h => by
  have h1 := coeffZeroOne_wedge
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Exchanging the two factors negates `wedge`. -/
theorem comm_wedge : TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) wedge = -wedge := by
  simp [wedge]

/-- The antisymmetric part of every tensor of the plane is a multiple of `wedge`. -/
theorem exists_sub_comm_eq (t : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :
    ∃ c : ℂ, t - TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) t = c • wedge := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul v u => exact ⟨_, tmul_sub_tmul v u⟩
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [map_add, add_smul, ← hc, ← hd]; abel⟩

/-- A linear endomorphism of the plane acts on `wedge` through its determinant. -/
theorem map_wedge (A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) :
    TensorProduct.map A A wedge =
      (A (Pi.single 0 1) 0 * A (Pi.single 1 1) 1 - A (Pi.single 0 1) 1 * A (Pi.single 1 1) 0) •
        wedge := by
  conv_lhs => rw [wedge, map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul, tmul_sub_tmul]

/-- A group element acts on `wedge` by its determinant. -/
theorem dihedralThreeRep_wedge (g : DihedralGroup 3) :
    TensorProduct.map (dihedralThreeRep g) (dihedralThreeRep g) wedge = dihedralDet g • wedge := by
  rw [map_wedge]
  congr 1
  change _ = (((dihedralThreeMatrix g).det : ℤ) : ℂ)
  rw [Matrix.det_fin_two]
  simp [dihedralThreeRep, Matrix.toLin'_apply]
  ring

/-! ### Characters and dimensions of spaces of morphisms -/

/-- The character of the plane representation is the trace of the integer matrix. -/
theorem character_dihedralPlane (g : DihedralGroup 3) :
    dihedralPlane.character g = ((dihedralThreeMatrix g).trace : ℤ) :=
  dihedralThreeRep_character g

/-- The character of the unit representation is constantly `1`. -/
theorem character_unit (g : DihedralGroup 3) :
    (𝟙_ (FDRep ℂ (DihedralGroup 3))).character g = 1 := by
  change LinearMap.trace ℂ ℂ LinearMap.id = 1
  rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]

/-- The character of the determinant representation is the determinant character. -/
theorem character_dihedralSign (g : DihedralGroup 3) :
    dihedralSign.character g = dihedralDet g := by
  change LinearMap.trace ℂ ℂ (characterRep dihedralDet g) = _
  have h : characterRep dihedralDet g = dihedralDet g • LinearMap.id := by
    ext
    simp [characterRep_apply]
  rw [h, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- The squares of the traces of the six matrices add up to `6`. -/
theorem sum_trace_sq :
    ∑ g : DihedralGroup 3, (dihedralThreeMatrix g).trace * (dihedralThreeMatrix g).trace = 6 := by
  decide

/-- The sum over the group of `t g ^ 2 * t g⁻¹`, for the traces `t g` of the six matrices,
is `6`. -/
theorem sum_trace_sq_mul_trace :
    ∑ g : DihedralGroup 3, (dihedralThreeMatrix g).trace * (dihedralThreeMatrix g).trace *
      (dihedralThreeMatrix g⁻¹).trace = 6 := by
  decide

/-- The sum over the group of `t g ^ 2 * d g⁻¹`, for the traces `t g` and the determinants
`d g` of the six matrices, is `6`. -/
theorem sum_trace_sq_mul_det :
    ∑ g : DihedralGroup 3, (dihedralThreeMatrix g).trace * (dihedralThreeMatrix g).trace *
      (dihedralThreeMatrix g⁻¹).det = 6 := by
  decide

/-- The dihedral group of order six has six elements. -/
theorem card_dihedralThree : (Nat.card (DihedralGroup 3) : ℂ) = 6 := by
  rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  norm_num

/-- The space of morphisms from the unit representation to the tensor square of the plane has
dimension one. -/
theorem finrank_unit_hom :
    Module.finrank ℂ (𝟙_ (FDRep ℂ (DihedralGroup 3)) ⟶ dihedralPlane ⊗ dihedralPlane) = 1 := by
  have h := FDRep.scalar_product_char_eq_finrank_equivariant
    (𝟙_ (FDRep ℂ (DihedralGroup 3))) (dihedralPlane ⊗ dihedralPlane)
  simp only [FDRep.char_tensor, Pi.mul_apply, character_unit, character_dihedralPlane,
    mul_one, card_dihedralThree] at h
  have h2 := congrArg (Int.cast : ℤ → ℂ) sum_trace_sq
  push_cast at h2
  rw [h2] at h
  have h3 : ((Module.finrank ℂ (𝟙_ (FDRep ℂ (DihedralGroup 3)) ⟶ dihedralPlane ⊗ dihedralPlane) :
      ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
    rw [← h]
    norm_num
  exact_mod_cast h3

/-- The space of morphisms from the plane to its tensor square has dimension one. -/
theorem finrank_plane_hom :
    Module.finrank ℂ (dihedralPlane ⟶ dihedralPlane ⊗ dihedralPlane) = 1 := by
  have h := FDRep.scalar_product_char_eq_finrank_equivariant
    dihedralPlane (dihedralPlane ⊗ dihedralPlane)
  simp only [FDRep.char_tensor, Pi.mul_apply, character_dihedralPlane, card_dihedralThree] at h
  have h2 := congrArg (Int.cast : ℤ → ℂ) sum_trace_sq_mul_trace
  push_cast at h2
  rw [h2] at h
  have h3 : ((Module.finrank ℂ (dihedralPlane ⟶ dihedralPlane ⊗ dihedralPlane) : ℕ) : ℂ) =
      ((1 : ℕ) : ℂ) := by
    rw [← h]
    norm_num
  exact_mod_cast h3

/-- The space of morphisms from the determinant representation to the tensor square of the
plane has dimension one. -/
theorem finrank_sign_hom :
    Module.finrank ℂ (dihedralSign ⟶ dihedralPlane ⊗ dihedralPlane) = 1 := by
  have h := FDRep.scalar_product_char_eq_finrank_equivariant
    dihedralSign (dihedralPlane ⊗ dihedralPlane)
  simp only [FDRep.char_tensor, Pi.mul_apply, character_dihedralPlane, character_dihedralSign,
    card_dihedralThree] at h
  have h2 := congrArg (Int.cast : ℤ → ℂ) sum_trace_sq_mul_det
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at h2
  have h4 : ∀ g : DihedralGroup 3, dihedralDet g = (((dihedralThreeMatrix g).det : ℤ) : ℂ) :=
    fun _ => rfl
  simp only [h4] at h
  rw [h2] at h
  have h3 : ((Module.finrank ℂ (dihedralSign ⟶ dihedralPlane ⊗ dihedralPlane) : ℕ) : ℂ) =
      ((1 : ℕ) : ℂ) := by
    rw [← h]
    norm_num
  exact_mod_cast h3

/-- The plane representation is not isomorphic to the unit representation: their dimensions
are two and one. -/
theorem not_iso_dihedralPlane_unit (e : dihedralPlane ≅ 𝟙_ (FDRep ℂ (DihedralGroup 3))) :
    False := by
  have h := congrFun (FDRep.char_iso e) 1
  rw [character_unit, FDRep.char_one] at h
  have h2 : Module.finrank ℂ dihedralPlane = 2 := dihedralThreeRep_finrank
  rw [h2] at h
  norm_num at h

/-- The classes of the plane representation and of the determinant representation in the
Grothendieck ring are different: the dimension character separates them. -/
theorem mk_dihedralPlane_ne_mk_dihedralSign :
    (GrothendieckRing.mk dihedralPlane : GrothendieckRing (FDRep ℂ (DihedralGroup 3))) ≠
      GrothendieckRing.mk dihedralSign := fun h => by
  have h1 := congrArg
    (GrothendieckRing.fibreDimHom (Action.forget (FGModuleCat ℂ) (DihedralGroup 3))) h
  rw [GrothendieckRing.fibreDimHom_mk, GrothendieckRing.fibreDimHom_mk] at h1
  have h2 : Module.finrank ℂ
      ((Action.forget (FGModuleCat ℂ) (DihedralGroup 3)).obj dihedralPlane) = 2 :=
    dihedralThreeRep_finrank
  have h3 : Module.finrank ℂ
      ((Action.forget (FGModuleCat ℂ) (DihedralGroup 3)).obj dihedralSign) = 1 :=
    Module.finrank_self ℂ
  rw [h2, h3] at h1
  norm_num at h1

/-! ### The braiding on the three spaces of morphisms -/

/-- The reflection `sr 0` has determinant `-1`. -/
theorem dihedralDet_sr_zero : dihedralDet (DihedralGroup.sr 0) = -1 := by
  have h : (dihedralThreeMatrix (DihedralGroup.sr 0)).det = -1 := by decide
  change (((dihedralThreeMatrix (DihedralGroup.sr 0)).det : ℤ) : ℂ) = -1
  rw [h]
  norm_num

/-- The plane representation is a simple object. -/
theorem simple_dihedralPlane : Simple dihedralPlane := dihedralThreeRep_simple

/-- There is a non-zero morphism from the unit representation to the tensor square of the
plane. -/
theorem exists_unit_hom_ne_zero :
    ∃ f : 𝟙_ (FDRep ℂ (DihedralGroup 3)) ⟶ dihedralPlane ⊗ dihedralPlane, f ≠ 0 := by
  have h : Nontrivial (𝟙_ (FDRep ℂ (DihedralGroup 3)) ⟶ dihedralPlane ⊗ dihedralPlane) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_unit_hom]; exact one_pos)
  exact exists_ne 0

/-- There is a non-zero morphism from the plane to its tensor square. -/
theorem exists_plane_hom_ne_zero :
    ∃ f : dihedralPlane ⟶ dihedralPlane ⊗ dihedralPlane, f ≠ 0 := by
  have h : Nontrivial (dihedralPlane ⟶ dihedralPlane ⊗ dihedralPlane) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_plane_hom]; exact one_pos)
  exact exists_ne 0

/-- The braiding of the plane with itself fixes every morphism from the unit representation to
the tensor square: the invariant tensors are symmetric. -/
theorem unit_hom_comp_braiding
    (f : 𝟙_ (FDRep ℂ (DihedralGroup 3)) ⟶ dihedralPlane ⊗ dihedralPlane) :
    f ≫ (β_ dihedralPlane dihedralPlane).hom = f := by
  apply hom_ext_lin
  refine LinearMap.ext_ring (R := ℂ) ?_
  change TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) (lin f (1 : ℂ)) = lin f (1 : ℂ)
  set t : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) := lin f (1 : ℂ) with ht
  have hinv : TensorProduct.map (dihedralThreeRep (DihedralGroup.sr 0))
      (dihedralThreeRep (DihedralGroup.sr 0)) t = t :=
    (lin_comm f (DihedralGroup.sr 0) (1 : ℂ)).symm
  obtain ⟨c, hc⟩ := exists_sub_comm_eq t
  have h1 := congrArg (TensorProduct.map (dihedralThreeRep (DihedralGroup.sr 0))
      (dihedralThreeRep (DihedralGroup.sr 0))) hc
  rw [map_sub, map_smul, dihedralThreeRep_wedge, dihedralDet_sr_zero, hinv] at h1
  have h2 : TensorProduct.map (dihedralThreeRep (DihedralGroup.sr 0))
      (dihedralThreeRep (DihedralGroup.sr 0)) (TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) t) =
      TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) t := by
    have h3 : ∀ x : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ),
        TensorProduct.map (dihedralThreeRep (DihedralGroup.sr 0))
          (dihedralThreeRep (DihedralGroup.sr 0)) (TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) x) =
        TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)
          (TensorProduct.map (dihedralThreeRep (DihedralGroup.sr 0))
            (dihedralThreeRep (DihedralGroup.sr 0)) x) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul v u => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [h3, hinv]
  rw [h2, hc] at h1
  have h4 : (2 * c) • wedge = 0 := by
    have h5 : c • wedge = -(c • wedge) := h1.trans (by module)
    rw [mul_smul, two_smul]
    nth_rewrite 1 [h5]
    exact neg_add_cancel _
  have hc0 : c = 0 := by
    rcases smul_eq_zero.1 h4 with h | h
    · simpa using h
    · exact absurd h wedge_ne_zero
  rw [hc0, zero_smul, sub_eq_zero] at hc
  exact hc.symm

/-- No injective linear map from the plane to its tensor square takes all its values in the
line spanned by `wedge`. -/
theorem not_injective_of_forall_exists_smul_wedge
    (L : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) (hinj : Function.Injective L)
    (hval : ∀ v : Fin 2 → ℂ, ∃ c : ℂ, L v = c • wedge) : False := by
  obtain ⟨a, ha⟩ := hval (Pi.single 0 1)
  obtain ⟨b, hb⟩ := hval (Pi.single 1 1)
  have h0 : L (b • (Pi.single 0 1 : Fin 2 → ℂ) - a • (Pi.single 1 1 : Fin 2 → ℂ)) = 0 := by
    rw [map_sub, map_smul, map_smul, ha, hb, smul_smul, smul_smul, mul_comm, sub_self]
  have h1 : b • (Pi.single 0 1 : Fin 2 → ℂ) - a • (Pi.single 1 1 : Fin 2 → ℂ) = 0 :=
    hinj (h0.trans (map_zero _).symm)
  have hb0 : b = 0 := by simpa using congrFun h1 0
  have ha0 : a = 0 := by simpa using congrFun h1 1
  have h2 : L (Pi.single 0 1 : Fin 2 → ℂ) = 0 := by rw [ha, ha0, zero_smul]
  have h3 : (Pi.single 0 1 : Fin 2 → ℂ) = 0 := hinj (h2.trans (map_zero _).symm)
  simpa using congrFun h3 0

/-- The braiding of the plane with itself fixes every morphism from the plane to its tensor
square: the copy of the plane in the tensor square consists of symmetric tensors, because the
antisymmetric tensors form a line. -/
theorem plane_hom_comp_braiding (f : dihedralPlane ⟶ dihedralPlane ⊗ dihedralPlane) :
    f ≫ (β_ dihedralPlane dihedralPlane).hom = f := by
  by_contra hne
  have hg : f - f ≫ (β_ dihedralPlane dihedralPlane).hom ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hs := simple_dihedralPlane
  have hm : Mono (f - f ≫ (β_ dihedralPlane dihedralPlane).hom) := mono_of_nonzero_from_simple hg
  exact not_injective_of_forall_exists_smul_wedge
    (fdRepLin (f - f ≫ (β_ dihedralPlane dihedralPlane).hom))
    (fdRep_injective_of_mono (f - f ≫ (β_ dihedralPlane dihedralPlane).hom))
    fun v => exists_sub_comm_eq (lin f v)

/-- Multiplication of `wedge` by scalars intertwines the determinant character with the action
on the tensor square of the plane. -/
theorem smul_wedge_equivariant (g : DihedralGroup 3) (v : ℂ) :
    (dihedralDet g * v) • wedge =
      TensorProduct.map (dihedralThreeRep g) (dihedralThreeRep g) (v • wedge) := by
  rw [map_smul, dihedralThreeRep_wedge, smul_smul, mul_comm]

/-- The morphism from the determinant representation to the tensor square of the plane that
sends `1` to the antisymmetric tensor `wedge`. -/
def wedgeHom : dihedralSign ⟶ dihedralPlane ⊗ dihedralPlane :=
  mkHom (V := dihedralSign) (W := dihedralPlane ⊗ dihedralPlane)
    (LinearMap.toSpanSingleton ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) wedge) smul_wedge_equivariant

/-- The morphism `wedgeHom` sends `1` to `wedge`. -/
theorem lin_wedgeHom_one : lin wedgeHom (1 : ℂ) = wedge := one_smul ℂ wedge

/-- The morphism `wedgeHom` is not zero. -/
theorem wedgeHom_ne_zero : wedgeHom ≠ 0 := fun h => by
  have h1 := lin_wedgeHom_one
  rw [h] at h1
  exact wedge_ne_zero h1.symm

/-- The braiding of the plane with itself negates `wedgeHom`. -/
theorem wedgeHom_comp_braiding :
    wedgeHom ≫ (β_ dihedralPlane dihedralPlane).hom = -wedgeHom := by
  apply hom_ext_lin
  refine LinearMap.ext_ring (R := ℂ) ?_
  change TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) (lin wedgeHom (1 : ℂ)) =
    -lin wedgeHom (1 : ℂ)
  rw [lin_wedgeHom_one, comm_wedge]
  rfl

/-- The braiding of the plane with itself negates every morphism from the determinant
representation to the tensor square: its image is the line of antisymmetric tensors. -/
theorem sign_hom_comp_braiding (f : dihedralSign ⟶ dihedralPlane ⊗ dihedralPlane) :
    f ≫ (β_ dihedralPlane dihedralPlane).hom = -f := by
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' wedgeHom wedgeHom_ne_zero).1
    finrank_sign_hom f
  rw [Linear.smul_comp, wedgeHom_comp_braiding, smul_neg]

/-! ### The invariant form of the plane -/

/-- The Gram matrix of the invariant symmetric form of the plane representation, in the basis
in which the group acts by the integer matrices. -/
def cartanForm : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- Three times the inverse of the Gram matrix of the invariant form. -/
def cartanAdj : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 2]

/-- The product of the Gram matrix and the matrix `cartanAdj` is three times the identity. -/
theorem cartanForm_mul_cartanAdj :
    cartanForm * cartanAdj = 3 • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide

/-- The matrix `cartanAdj` is invariant under the six matrices of the group. -/
theorem dihedralThreeMatrix_mul_cartanAdj (g : DihedralGroup 3) :
    dihedralThreeMatrix g * cartanAdj * (dihedralThreeMatrix g).transpose = cartanAdj := by
  revert g
  decide

/-- The form with Gram matrix `cartanForm` is invariant under the six matrices of the group. -/
theorem dihedralThreeMatrix_transpose_mul_cartanForm (g : DihedralGroup 3) :
    (dihedralThreeMatrix g).transpose * cartanForm * dihedralThreeMatrix g = cartanForm := by
  revert g
  decide

/-- A group element acts on the plane by its integer matrix. -/
theorem dihedralThreeRep_eq_toLin' (g : DihedralGroup 3) :
    dihedralThreeRep g = Matrix.toLin' ((Int.castRingHom ℂ).mapMatrix (dihedralThreeMatrix g)) :=
  rfl

/-- The plane representation is its own dual through its invariant symmetric form: there is an
exact pairing of the plane with itself whose coevaluation followed by the evaluation is the
scalar `2`, the dimension of the plane. -/
theorem exists_exactPairing_dihedralPlane :
    ∃ p : ExactPairing dihedralPlane dihedralPlane,
      p.coevaluation' ≫ p.evaluation' = (2 : ℂ) • 𝟙 (𝟙_ (FDRep ℂ (DihedralGroup 3))) := by
  have hMN : (Int.castRingHom ℂ).mapMatrix cartanForm *
      ((3 : ℂ)⁻¹ • (Int.castRingHom ℂ).mapMatrix cartanAdj) = 1 := by
    rw [Matrix.mul_smul, ← map_mul, cartanForm_mul_cartanAdj, map_nsmul, map_one,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have hN : ∀ g : DihedralGroup 3, (Int.castRingHom ℂ).mapMatrix (dihedralThreeMatrix g) *
      ((3 : ℂ)⁻¹ • (Int.castRingHom ℂ).mapMatrix cartanAdj) *
        ((Int.castRingHom ℂ).mapMatrix (dihedralThreeMatrix g)).transpose =
      (3 : ℂ)⁻¹ • (Int.castRingHom ℂ).mapMatrix cartanAdj := fun g => by
    have h1 := congrArg (Int.castRingHom ℂ).mapMatrix (dihedralThreeMatrix_mul_cartanAdj g)
    rw [map_mul, map_mul] at h1
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun t => (3 : ℂ)⁻¹ • t) h1
  have hM : ∀ g : DihedralGroup 3,
      ((Int.castRingHom ℂ).mapMatrix (dihedralThreeMatrix g)).transpose *
        (Int.castRingHom ℂ).mapMatrix cartanForm *
          (Int.castRingHom ℂ).mapMatrix (dihedralThreeMatrix g) =
      (Int.castRingHom ℂ).mapMatrix cartanForm := fun g => by
    have h1 := congrArg (Int.castRingHom ℂ).mapMatrix
      (dihedralThreeMatrix_transpose_mul_cartanForm g)
    rw [map_mul, map_mul] at h1
    exact h1
  refine ⟨repPairing _ _ dihedralThreeRep_eq_toLin' _ _ hMN hN hM,
    (repPairing_comp _ _ dihedralThreeRep_eq_toLin' _ _ hMN hN hM).trans ?_⟩
  congr 1
  simp only [Fin.sum_univ_two, cartanForm, cartanAdj, Matrix.smul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one, smul_eq_mul, eq_intCast]
  norm_num

/-- Every endomorphism of the plane representation is a scalar. -/
theorem exists_eq_smul_id_dihedralPlane (f : dihedralPlane ⟶ dihedralPlane) :
    ∃ c : ℂ, f = c • 𝟙 dihedralPlane := by
  have hs := simple_dihedralPlane
  have h1 : Module.finrank ℂ (dihedralPlane ⟶ dihedralPlane) = 1 :=
    finrank_endomorphism_simple_eq_one ℂ dihedralPlane
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 dihedralPlane) (id_nonzero _)).1 h1 f
  exact ⟨c, hc.symm⟩

end

/-! ### Matrices that commute with the orthogonal and symplectic groups -/

section Commutant

open Matrix

variable {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n]

/-- A matrix that commutes with a diagonal matrix has a zero entry wherever the two diagonal
entries differ. -/
theorem eq_zero_of_commute_diagonal {M : Matrix n n k} {d : n → k}
    (h : M * diagonal d = diagonal d * M) {i j : n} (hij : d i ≠ d j) : M i j = 0 := by
  have h1 := congrFun (congrFun h i) j
  rw [mul_diagonal, diagonal_mul] at h1
  have h2 : (d j - d i) * M i j = 0 := by
    rw [sub_mul, ← h1, mul_comm, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm hij))

omit [Fintype n] in
/-- A matrix with vanishing off-diagonal entries and equal diagonal entries is scalar. -/
theorem exists_eq_smul_one_of_diagonal {M : Matrix n n k}
    (hd : ∀ i j, i ≠ j → M i j = 0) (he : ∀ i j, M i i = M j j) : ∃ c : k, M = c • 1 := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · exact ⟨0, Matrix.ext fun i => isEmptyElim i⟩
  · refine ⟨M i₀ i₀, Matrix.ext fun i j => ?_⟩
    rw [Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, smul_eq_mul, mul_one, he]
    · rw [if_neg hij, smul_zero, hd i j hij]

/-- Over a field of characteristic not two, a matrix that commutes with all orthogonal
matrices is scalar. -/
theorem exists_eq_smul_one_of_commute_orthogonal (h2 : (2 : k) ≠ 0) {M : Matrix n n k}
    (h : ∀ g : Matrix n n k, g * gᵀ = 1 → M * g = g * M) : ∃ c : k, M = c • 1 := by
  refine exists_eq_smul_one_of_diagonal (fun i j hij => ?_) fun i j => ?_
  · have hD : (diagonal fun a => if a = j then (-1 : k) else 1) *
        (diagonal fun a => if a = j then (-1 : k) else 1)ᵀ = 1 := by
      rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext a
      split_ifs <;> simp
    refine eq_zero_of_commute_diagonal (h _ hD) ?_
    rw [if_neg hij, if_pos rfl]
    intro h1
    apply h2
    have h3 : (1 : k) + 1 = 0 := by
      nth_rewrite 1 [h1]
      ring
    rw [← h3]
    norm_num
  · have hP : ((Equiv.swap i j).permMatrix k) * ((Equiv.swap i j).permMatrix k)ᵀ = 1 := by
      rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
    have h1 := congrFun (congrFun (h _ hP) i) j
    rw [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul] at h1
    simpa only [submatrix_apply, id_eq, Equiv.symm_swap, Equiv.swap_apply_right,
      Equiv.swap_apply_left] using h1

/-- The diagonal matrix with entries `d` in the first block and their inverses in the second
block is symplectic. -/
theorem diagonal_mem_symplecticGroup {l : Type} [Fintype l] [DecidableEq l] (d : l → k)
    (hd : ∀ i, d i ≠ 0) :
    diagonal (Sum.elim d fun i => (d i)⁻¹) ∈ symplecticGroup l k := by
  rw [SymplecticGroup.mem_iff, diagonal_transpose, ← fromBlocks_diagonal, J, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg, zero_add,
    add_zero, diagonal_mul_diagonal, neg_zero]
  have e1 : (diagonal fun i => d i * (d i)⁻¹) = (1 : Matrix l l k) := by
    rw [← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd i)
  have e2 : (diagonal fun i => (d i)⁻¹ * d i) = (1 : Matrix l l k) := by
    rw [← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hd i)
  rw [Matrix.neg_mul, diagonal_mul_diagonal, e1, e2]

/-- The matrix with blocks `1`, `S`, `0`, `1` is symplectic when `S` is symmetric. -/
theorem shear_mem_symplecticGroup {l : Type} [Fintype l] [DecidableEq l] (S : Matrix l l k)
    (hS : Sᵀ = S) : fromBlocks 1 S 0 1 ∈ symplecticGroup l k := by
  rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [hS]

/-- Over a field of characteristic zero, a matrix that commutes with all symplectic matrices is
scalar. -/
theorem exists_eq_smul_one_of_commute_symplectic [CharZero k] {l : Type} [Fintype l]
    [DecidableEq l] {M : Matrix (l ⊕ l) (l ⊕ l) k}
    (h : ∀ g ∈ symplecticGroup l k, M * g = g * M) : ∃ c : k, M = c • 1 := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have h21 : (2 : k) ≠ 1 := by norm_num
  have h22 : (2 : k) ≠ 2⁻¹ := by norm_num
  have hd : ∀ x y, x ≠ y → M x y = 0 := by
    intro x y hxy
    have key : ∀ d : l → k, (∀ i, d i ≠ 0) →
        (Sum.elim d fun i => (d i)⁻¹) x ≠ (Sum.elim d fun i => (d i)⁻¹) y → M x y = 0 :=
      fun d hd0 hne => eq_zero_of_commute_diagonal (h _ (diagonal_mem_symplecticGroup d hd0)) hne
    rcases x with i | i <;> rcases y with j | j
    · have hij : i ≠ j := fun e => hxy (congrArg Sum.inl e)
      refine key (fun a => if a = i then 2 else 1) (fun a => by split_ifs <;> simp) ?_
      simp only [Sum.elim_inl, if_true, if_neg (Ne.symm hij)]
      exact h21
    · refine key (fun _ => 2) (fun _ => h2) ?_
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact h22
    · refine key (fun _ => 2) (fun _ => h2) ?_
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact h22.symm
    · have hij : i ≠ j := fun e => hxy (congrArg Sum.inr e)
      refine key (fun a => if a = i then 2 else 1) (fun a => by split_ifs <;> simp) ?_
      simp only [Sum.elim_inr, if_true, if_neg (Ne.symm hij), inv_one]
      norm_num
  have hM : M = diagonal fun x => M x x := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hxy, hd x y hxy]
  have hlr : ∀ i j, M (Sum.inl i) (Sum.inl i) = M (Sum.inr j) (Sum.inr j) := by
    intro i j
    have h1 := congrFun (congrFun (h _ (shear_mem_symplecticGroup (Matrix.of fun _ _ => (1 : k))
      (by ext a b; rfl))) (Sum.inl i)) (Sum.inr j)
    rw [hM, diagonal_mul, mul_diagonal] at h1
    simpa using h1
  refine exists_eq_smul_one_of_diagonal hd fun x y => ?_
  rcases x with i | i <;> rcases y with j | j
  · rw [hlr i i, hlr j i]
  · exact hlr i j
  · exact (hlr j i).symm
  · rw [← hlr i i, ← hlr i j]

end Commutant

end TubaWenzl
