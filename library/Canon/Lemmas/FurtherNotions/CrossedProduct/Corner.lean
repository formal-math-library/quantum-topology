/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossedProduct.InvariantFunctions

/-!
# Matrix algebras inside the convolution algebra

Let a compact group `G` act on a Banach algebra `A`, and let `V` be a finite-dimensional translation
invariant space of functions on `G`, with the orthonormal basis `e` and the representation `π`.  The
matrices `T` over `A` with `π(g) α_g(T) π(g)⁻¹ = T` form an algebra, and the functions
`s ↦ ∑ e_i(1) conj(e_j(s⁻¹)) T_ij` multiply under convolution as these matrices do.

## Main definitions

* `FurtherNotions.CrossedProduct.sandwich`: the product of a matrix over `A` with two scalar matrices.
* `FurtherNotions.CrossedProduct.fixedMatrices`: the algebra of the fixed matrices.
* `FurtherNotions.CrossedProduct.corner`: the function of a matrix.

## Main results

* `FurtherNotions.CrossedProduct.convolve_corner`: the functions multiply as the matrices do.
* `FurtherNotions.CrossedProduct.involution_corner`: they have the involution of the matrices.
-/

open MeasureTheory KTheory KTheory.AlgAction Matrix
open scoped ComplexConjugate

noncomputable section

namespace FurtherNotions.CrossedProduct

section Sandwich

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  {ι ι' κ κ' μ μ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

/-- The product `a T b` of a matrix `T` over an algebra, which need not have a unit, with scalar
matrices `a` and `b`. -/
def sandwich (a : Matrix κ ι ℂ) (T : Matrix ι ι' A) (b : Matrix ι' κ' ℂ) : Matrix κ κ' A :=
  of fun k l => ∑ i, ∑ j, (a k i * b j l) • T i j

omit [Fintype κ] [Fintype κ'] in
/-- The entries of the product with scalar matrices. -/
theorem sandwich_apply (a : Matrix κ ι ℂ) (T : Matrix ι ι' A) (b : Matrix ι' κ' ℂ) (k : κ)
    (l : κ') : sandwich a T b k l = ∑ i, ∑ j, (a k i * b j l) • T i j := rfl

omit [Fintype κ] [Fintype κ'] in
/-- The product with scalar matrices is additive in the matrix over the algebra. -/
theorem sandwich_add (a : Matrix κ ι ℂ) (T S : Matrix ι ι' A) (b : Matrix ι' κ' ℂ) :
    sandwich a (T + S) b = sandwich a T b + sandwich a S b := by
  ext k l
  simp [sandwich_apply, Finset.sum_add_distrib]

omit [Fintype κ] [Fintype κ'] in
/-- The product with scalar matrices commutes with scalars. -/
theorem sandwich_smul (c : ℂ) (a : Matrix κ ι ℂ) (T : Matrix ι ι' A) (b : Matrix ι' κ' ℂ) :
    sandwich a (c • T) b = c • sandwich a T b := by
  ext k l
  simp [sandwich_apply, Finset.smul_sum, smul_comm c]

omit [Fintype κ] [Fintype κ'] in
/-- The product with scalar matrices is additive in the left one. -/
theorem sandwich_add_left (a a' : Matrix κ ι ℂ) (T : Matrix ι ι' A) (b : Matrix ι' κ' ℂ) :
    sandwich (a + a') T b = sandwich a T b + sandwich a' T b := by
  ext k l
  simp [sandwich_apply, Finset.sum_add_distrib, add_mul, add_smul]

omit [Fintype κ] [Fintype κ'] in
/-- The product with scalar matrices commutes with scalars on the left. -/
theorem sandwich_smul_left (c : ℂ) (a : Matrix κ ι ℂ) (T : Matrix ι ι' A) (b : Matrix ι' κ' ℂ) :
    sandwich (c • a) T b = c • sandwich a T b := by
  ext k l
  simp [sandwich_apply, Finset.smul_sum, smul_smul, mul_assoc]

variable [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

omit [Fintype κ] [Fintype κ'] in
/-- The product with scalar matrices is the product of matrices over the algebra with a unit
adjoined. -/
theorem map_inr_sandwich (a : Matrix κ ι ℂ) (T : Matrix ι ι' A) (b : Matrix ι' κ' ℂ) :
    (sandwich a T b).map (fun x => (x : Unitization ℂ A)) =
      a.map (algebraMap ℂ (Unitization ℂ A)) * T.map (fun x => (x : Unitization ℂ A)) *
        b.map (algebraMap ℂ (Unitization ℂ A)) := by
  ext k l
  · simp [Matrix.mul_apply, Unitization.algebraMap_eq_inl, fst_finsetSum]
  · simp only [Matrix.map_apply, sandwich_apply, Matrix.mul_apply, Unitization.snd_inr,
      Unitization.algebraMap_eq_inl, Finset.sum_mul, snd_finsetSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp [smul_smul, mul_comm (a k i)]

omit [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- Matrices over an algebra are equal when they are over the algebra with a unit adjoined. -/
theorem map_inr_injective {m n A : Type*} :
    Function.Injective fun M : Matrix m n A => M.map fun x => (x : Unitization ℂ A) :=
  Matrix.map_injective Unitization.inr_injective

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype ι'] [Fintype κ] [Fintype κ'] in
/-- The product of matrices over an algebra is that over the algebra with a unit adjoined. -/
theorem map_inr_mul (M : Matrix κ ι A) (N : Matrix ι κ' A) :
    (M * N).map (fun x => (x : Unitization ℂ A)) =
      M.map (fun x => (x : Unitization ℂ A)) * N.map (fun x => (x : Unitization ℂ A)) := by
  ext i j
  · simp [Matrix.mul_apply, fst_finsetSum]
  · simp [Matrix.mul_apply, snd_finsetSum]

/-- Products with scalar matrices compose. -/
theorem sandwich_sandwich (a : Matrix μ κ ℂ) (c : Matrix κ ι ℂ) (T : Matrix ι ι' A)
    (d : Matrix ι' κ' ℂ) (b : Matrix κ' μ' ℂ) :
    sandwich a (sandwich c T d) b = sandwich (a * c) T (d * b) :=
  map_inr_injective (by simp only [map_inr_sandwich, Matrix.map_mul, Matrix.mul_assoc])

omit [Fintype κ] [Fintype κ'] in
/-- The product with identity matrices. -/
@[simp]
theorem sandwich_one [DecidableEq ι] [DecidableEq ι'] (T : Matrix ι ι' A) :
    sandwich 1 T 1 = T :=
  map_inr_injective (by simp [map_inr_sandwich, Matrix.map_one _ (map_zero _) (map_one _)])

omit [Fintype κ'] in
/-- A scalar matrix on the right can be taken out of a product. -/
theorem mul_sandwich [DecidableEq ι] [DecidableEq κ] (T : Matrix κ ι A) (S : Matrix ι ι' A)
    (b : Matrix ι' κ' ℂ) :
    T * sandwich (1 : Matrix ι ι ℂ) S b = sandwich (1 : Matrix κ κ ℂ) (T * S) b :=
  map_inr_injective (by
    simp only [map_inr_mul, map_inr_sandwich, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.map_one _ (map_zero (algebraMap ℂ (Unitization ℂ A))) (map_one _)])

/-- The product of two products with scalar matrices. -/
theorem sandwich_mul_sandwich {ν : Type*} [Fintype μ] [DecidableEq μ] (a : Matrix μ' ι ℂ)
    (T : Matrix ι ι' A) (b : Matrix ι' κ ℂ) (c : Matrix κ κ' ℂ) (S : Matrix κ' μ A)
    (d : Matrix μ ν ℂ) :
    sandwich a T b * sandwich c S d = sandwich a (T * sandwich (b * c) S (1 : Matrix μ μ ℂ)) d :=
  map_inr_injective (by
    simp only [map_inr_mul, map_inr_sandwich, Matrix.map_mul, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.map_one _ (map_zero (algebraMap ℂ (Unitization ℂ A))) (map_one _)])

end Sandwich

namespace InvariantSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (V : InvariantSpace G)

/-- The row of the values of the basis at a point. -/
def values (t : G) : Matrix Unit (Fin V.dim) ℂ :=
  of fun _ i => V.basis i t

/-- The values of the basis at a product. -/
theorem values_mul (t g : G) : V.values (t * g) = V.values t * V.rep g := by
  ext _ j
  exact V.basis_mul_eq j t g

/-- The adjoint of the row of values at an inverse. -/
theorem rep_mul_values (g : G) : V.rep g * (V.values 1)ᴴ = (V.values g⁻¹)ᴴ := by
  conv_rhs => rw [← one_mul g⁻¹, values_mul, rep_inv, conjTranspose_mul,
    conjTranspose_conjTranspose]

/-- The integral over the group of the products of the values of the basis. -/
theorem integral_values (t : G) (j k : Fin V.dim) :
    ∫ s, ((V.values s⁻¹)ᴴ * V.values (s⁻¹ * t)) j k ∂probHaar G = V.rep t j k := by
  rw [rep_apply, ← integral_inv_eq_self]
  simp [values, Matrix.mul_apply]

/-- The matrix of the inclusion of an invariant space in a larger one. -/
def inclusion (V V' : InvariantSpace G) : Matrix (Fin V'.dim) (Fin V.dim) ℂ :=
  of fun k i => ∫ t, conj (V'.basis k t) * V.basis i t ∂probHaar G

variable {V} {V' : InvariantSpace G} (h : V ≤ V')
include h

/-- The values of the basis of a space in terms of those of the basis of a larger one. -/
theorem values_mul_inclusion (t : G) : V'.values t * inclusion V V' = V.values t := by
  ext _ i
  simp only [values, inclusion, Matrix.mul_apply, of_apply]
  rw [V'.apply_eq_sum (h (V.basis_mem i))]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The inclusion is an isometry. -/
theorem conjTranspose_inclusion_mul : (inclusion V V')ᴴ * inclusion V V' = 1 := by
  ext i j
  have hj : ∀ t, conj (V.basis i t) * V.basis j t =
      ∑ k, inclusion V V' k j * (conj (V.basis i t) * V'.basis k t) := fun t => by
    rw [V'.apply_eq_sum (h (V.basis_mem j)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [Matrix.one_apply, ← V.integral_basis i j]
  simp only [hj]
  rw [integral_finsetSum _ fun k _ => integrable_of_continuous (by fun_prop), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, mul_comm, conjTranspose_apply, Complex.star_def]
  congr 1
  rw [inclusion, of_apply, ← integral_conj]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp [mul_comm]

/-- The inclusion commutes with the translations. -/
theorem rep_mul_inclusion (g : G) : V'.rep g * inclusion V V' = inclusion V V' * V.rep g := by
  ext k i
  refine congrFun (V'.eq_of_sum_basis (c := fun k => (V'.rep g * inclusion V V') k i)
    (d := fun k => (inclusion V V' * V.rep g) k i) fun t => ?_) k
  have key : V'.values t * (V'.rep g * inclusion V V') =
      V'.values t * (inclusion V V' * V.rep g) := by
    rw [← Matrix.mul_assoc, ← values_mul, values_mul_inclusion h, ← Matrix.mul_assoc,
      values_mul_inclusion h, values_mul]
  have h1 := congrFun (congrFun key ()) i
  simpa only [values, Matrix.mul_apply (M := of _), of_apply, mul_comm] using h1

end InvariantSpace

section Fixed

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (α : AlgAction G A)
  {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype κ] [DecidableEq κ] in
/-- An element of the group acts on products with scalar matrices through the matrix over the
algebra. -/
theorem map_sandwich {ι ι' μ : Type*} [Fintype ι] [Fintype ι'] (g : G) (a : Matrix κ ι ℂ)
    (T : Matrix ι ι' A) (b : Matrix ι' μ ℂ) :
    (sandwich a T b).map (α.toFun g) = sandwich a (T.map (α.toFun g)) b := by
  ext k l
  simp [sandwich_apply]

/-- The algebra of the matrices `T` over `A` with `π(g) α_g(T) π(g)⁻¹ = T` for all `g`. -/
def fixedMatrices (π : G →* Matrix κ κ ℂ) : NonUnitalSubalgebra ℂ (Matrix κ κ A) where
  carrier := {T | ∀ g, α.twist π π g T = T}
  add_mem' {T S} hT hS g := by
    conv_rhs => rw [← hT g, ← hS g]
    ext i j
    simp [twist_apply, Finset.sum_add_distrib]
  zero_mem' g := by
    ext i j
    simp [twist_apply]
  smul_mem' c T hT g := by
    conv_rhs => rw [← hT g]
    ext i j
    simp [twist_apply, Finset.smul_sum, smul_comm c]
  mul_mem' {T S} hT hS g := by
    refine (intertwines_map_inr_iff α π π _).1 ?_ g
    rw [map_inr_mul]
    exact ((intertwines_map_inr_iff α π π T).2 hT).mul ((intertwines_map_inr_iff α π π S).2 hS)

variable {α}

/-- The condition on a fixed matrix. -/
theorem mem_fixedMatrices {π : G →* Matrix κ κ ℂ} {T : Matrix κ κ A} :
    T ∈ fixedMatrices α π ↔ ∀ g, sandwich (π g) (T.map (α.toFun g)) (π g⁻¹) = T :=
  Iff.rfl

end Fixed

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  (V : InvariantSpace G)

/-- The function `s ↦ ∑ e_i(1) conj(e_j(s⁻¹)) T_ij` on the group given by a matrix `T` over the
algebra. -/
def corner : Matrix (Fin V.dim) (Fin V.dim) A →ₗ[ℂ] C(G, A) where
  toFun T := ⟨fun s => sandwich (V.values 1) T (V.values s⁻¹)ᴴ () (), by
    simp only [sandwich_apply, InvariantSpace.values, conjTranspose_apply, of_apply]
    fun_prop⟩
  map_add' T S := by
    ext s
    simp [sandwich_apply, Finset.sum_add_distrib]
  map_smul' c T := by
    ext s
    simp [sandwich_apply, Finset.smul_sum, smul_comm c]

/-- The values of the function of a matrix. -/
theorem corner_apply (T : Matrix (Fin V.dim) (Fin V.dim) A) (s : G) :
    corner V T s = sandwich (V.values 1) T (V.values s⁻¹)ᴴ () () := rfl

variable [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {α : AlgAction G A}

/-- The values of the function of a fixed matrix, with the action of the group. -/
theorem corner_apply_of_mem {T : Matrix (Fin V.dim) (Fin V.dim) A}
    (hT : T ∈ fixedMatrices α V.rep) (s : G) :
    corner V T s = sandwich (V.values s) (T.map (α.toFun s)) (V.values 1)ᴴ () () := by
  rw [corner_apply]
  conv_lhs => rw [← mem_fixedMatrices.1 hT s, sandwich_sandwich, ← V.values_mul, one_mul,
    V.rep_inv, ← conjTranspose_mul, ← V.values_mul, inv_mul_cancel]

variable [CompleteSpace A]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- A linear function of a scalar matrix can be taken out of an integral over the group. -/
theorem integral_linearMap_comp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (Φ : Matrix m n ℂ →ₗ[ℂ] A) {M : G → Matrix m n ℂ}
    (hM : ∀ i j, Continuous fun s => M s i j) :
    ∫ s, Φ (M s) ∂probHaar G = Φ (of fun i j => ∫ s, M s i j ∂probHaar G) := by
  have h : ∀ N : Matrix m n ℂ, Φ N = ∑ i, ∑ j, N i j • Φ (single i j 1) := fun N => by
    conv_lhs => rw [matrix_eq_sum_single N]
    simp only [map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one]
  simp only [h (M _)]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_of_continuous (hM i j)).smul_const _, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_of_continuous (hM i j)).smul_const _]
  exact Finset.sum_congr rfl fun j _ => integral_smul_const _ _

/-- The functions of fixed matrices multiply under convolution as the matrices do. -/
theorem convolve_corner (T : Matrix (Fin V.dim) (Fin V.dim) A)
    {S : Matrix (Fin V.dim) (Fin V.dim) A} (hS : S ∈ fixedMatrices α V.rep) :
    convolve α (corner V T) (corner V S) = corner V (T * S) := by
  ext t
  let Φ : Matrix (Fin V.dim) (Fin V.dim) ℂ →ₗ[ℂ] A :=
    { toFun := fun M => sandwich (V.values 1) (T * sandwich M (S.map (α.toFun t))
        (1 : Matrix (Fin V.dim) (Fin V.dim) ℂ)) (V.values 1)ᴴ () ()
      map_add' := fun M N => by
        rw [sandwich_add_left, Matrix.mul_add, sandwich_add, Matrix.add_apply]
      map_smul' := fun c M => by
        rw [sandwich_smul_left, Matrix.mul_smul, sandwich_smul, Matrix.smul_apply]
        rfl }
  have h : ∀ s, corner V T s * α.toFun s (corner V S (s⁻¹ * t)) =
      Φ ((V.values s⁻¹)ᴴ * V.values (s⁻¹ * t)) := fun s => by
    have h' : α.toFun s (corner V S (s⁻¹ * t)) =
        sandwich (V.values (s⁻¹ * t)) (S.map (α.toFun t)) (V.values 1)ᴴ () () := by
      have hst : (S.map (α.toFun (s⁻¹ * t))).map (α.toFun s) = S.map (α.toFun t) := by
        ext i j
        rw [Matrix.map_apply, Matrix.map_apply, ← α.map_mul, mul_inv_cancel_left,
          Matrix.map_apply]
      rw [corner_apply_of_mem V hS, ← Matrix.map_apply (f := α.toFun s), map_sandwich, hst]
    rw [h']
    have := congrFun (congrFun (sandwich_mul_sandwich (V.values 1) T (V.values s⁻¹)ᴴ
      (V.values (s⁻¹ * t)) (S.map (α.toFun t)) (V.values 1)ᴴ) ()) ()
    rw [Matrix.mul_apply, Fintype.sum_unique] at this
    exact this
  have hS' : sandwich (V.rep t) (S.map (α.toFun t)) (1 : Matrix (Fin V.dim) (Fin V.dim) ℂ) =
      sandwich (1 : Matrix (Fin V.dim) (Fin V.dim) ℂ) S (V.rep t) := by
    conv_rhs => rw [← mem_fixedMatrices.1 hS t, sandwich_sandwich, ← map_mul, inv_mul_cancel,
      map_one, one_mul]
  have hM : (of fun i j => ∫ s, ((V.values s⁻¹)ᴴ * V.values (s⁻¹ * t)) i j ∂probHaar G) =
      V.rep t := by
    ext i j
    exact V.integral_values t i j
  rw [convolve_apply]
  simp only [h]
  rw [integral_linearMap_comp Φ fun i j => ?_, hM, corner_apply]
  · change sandwich (V.values 1) (T * sandwich (V.rep t) (S.map (α.toFun t)) 1)
      (V.values 1)ᴴ () () = _
    rw [hS', ← V.rep_mul_values, mul_sandwich, sandwich_sandwich, Matrix.mul_one]
  · simp only [InvariantSpace.values, Matrix.mul_apply, conjTranspose_apply, of_apply]
    fun_prop

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- A vector over the algebra is zero when all its combinations with the values of the basis
vanish. -/
theorem eq_zero_of_sum_basis {a : Fin V.dim → A} (h : ∀ t, ∑ i, V.basis i t • a i = 0) :
    a = 0 := by
  funext k
  have hc : ∀ i, Integrable (fun t => (conj (V.basis k t) * V.basis i t) • a i) (probHaar G) :=
    fun i => integrable_of_continuous (by fun_prop)
  have h' : ∫ t, conj (V.basis k t) • ∑ i, V.basis i t • a i ∂probHaar G = a k := by
    simp only [Finset.smul_sum, smul_smul]
    rw [integral_finsetSum _ fun i _ => hc i]
    simp [integral_smul_const, V.integral_basis]
  simpa [h] using h'.symm

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- A vector over the algebra is zero when all its combinations with the conjugates of the values of
the basis vanish. -/
theorem eq_zero_of_sum_conj_basis {a : Fin V.dim → A}
    (h : ∀ t, ∑ i, conj (V.basis i t) • a i = 0) : a = 0 := by
  funext k
  have hc : ∀ i, Integrable (fun t => (V.basis k t * conj (V.basis i t)) • a i) (probHaar G) :=
    fun i => integrable_of_continuous (by fun_prop)
  have h' : ∫ t, V.basis k t • ∑ i, conj (V.basis i t) • a i ∂probHaar G = a k := by
    simp only [Finset.smul_sum, smul_smul]
    rw [integral_finsetSum _ fun i _ => hc i]
    simp only [integral_smul_const, mul_comm (V.basis k _), V.integral_basis]
    simp
  simpa [h] using h'.symm

/-- A fixed matrix is determined by its function. -/
theorem corner_injOn : Set.InjOn (corner V) (fixedMatrices α V.rep : Set (Matrix _ _ A)) := by
  intro T hT S hS h
  rw [← sub_eq_zero] at h ⊢
  rw [← map_sub] at h
  have hU : T - S ∈ fixedMatrices α V.rep := sub_mem hT hS
  generalize T - S = U at h hU
  have hk : ∀ t r, sandwich (V.values t) U (V.values r)ᴴ () () = 0 := fun t r => by
    have h1 : α.toFun t⁻¹ (corner V U (r * t⁻¹)⁻¹) = 0 := by
      rw [h, ContinuousMap.zero_apply, map_zero]
    rw [corner_apply, inv_inv, ← Matrix.map_apply (f := α.toFun t⁻¹), map_sandwich] at h1
    rw [← h1]
    conv_lhs => rw [← mem_fixedMatrices.1 hU t⁻¹, sandwich_sandwich, ← V.values_mul,
      mul_inv_cancel, V.rep_inv, ← conjTranspose_mul, ← V.values_mul]
  ext i j
  refine congrFun (eq_zero_of_sum_conj_basis V (a := fun j => U i j) fun r => ?_) j
  refine congrFun (eq_zero_of_sum_basis V (a := fun i => ∑ j, conj (V.basis j r) • U i j)
    fun t => ?_) i
  have := hk t r
  simpa [sandwich_apply, InvariantSpace.values, Finset.smul_sum, smul_smul] using this

omit [CompleteSpace A] in
/-- The function of a fixed matrix for an invariant space is that of a fixed matrix for a larger
one. -/
theorem corner_sandwich_inclusion {V' : InvariantSpace G} (h : V ≤ V')
    (T : Matrix (Fin V.dim) (Fin V.dim) A) :
    corner V' (sandwich (V.inclusion V') T (V.inclusion V')ᴴ) = corner V T := by
  ext s
  rw [corner_apply, sandwich_sandwich, InvariantSpace.values_mul_inclusion h, ← conjTranspose_mul,
    InvariantSpace.values_mul_inclusion h, corner_apply]

omit [CompleteSpace A] in
/-- The image of a fixed matrix for an invariant space in a larger one is fixed. -/
theorem sandwich_inclusion_mem {V' : InvariantSpace G} (h : V ≤ V')
    {T : Matrix (Fin V.dim) (Fin V.dim) A} (hT : T ∈ fixedMatrices α V.rep) :
    sandwich (V.inclusion V') T (V.inclusion V')ᴴ ∈ fixedMatrices α V'.rep := by
  refine mem_fixedMatrices.2 fun g => ?_
  rw [map_sandwich, sandwich_sandwich, InvariantSpace.rep_mul_inclusion h, V'.rep_inv,
    ← conjTranspose_mul, InvariantSpace.rep_mul_inclusion h, conjTranspose_mul, ← V.rep_inv,
    ← sandwich_sandwich, mem_fixedMatrices.1 hT]

section Star

variable [StarRing A] [NormedStarGroup A] [StarModule ℂ A]

omit [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [NormedStarGroup A] in
/-- The adjoint of a product with scalar matrices. -/
theorem conjTranspose_sandwich {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] (a : Matrix κ ι ℂ)
    (T : Matrix ι ι' A) (b : Matrix ι' κ' ℂ) : (sandwich a T b)ᴴ = sandwich bᴴ Tᴴ aᴴ := by
  ext k l
  simp only [conjTranspose_apply, sandwich_apply, star_sum, star_smul, star_mul']
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

variable (hα : ∀ g a, α.toFun g (star a) = star (α.toFun g a))
include hα

omit [CompleteSpace A] [NormedStarGroup A] in
/-- The adjoint of a fixed matrix is fixed. -/
theorem conjTranspose_mem_fixedMatrices {T : Matrix (Fin V.dim) (Fin V.dim) A}
    (hT : T ∈ fixedMatrices α V.rep) : Tᴴ ∈ fixedMatrices α V.rep := by
  refine mem_fixedMatrices.2 fun g => ?_
  have h : Tᴴ.map (α.toFun g) = (T.map (α.toFun g))ᴴ := by
    ext i j
    simp [hα]
  conv_rhs => rw [← mem_fixedMatrices.1 hT g, conjTranspose_sandwich, V.rep_inv,
    conjTranspose_conjTranspose, ← V.rep_inv]
  rw [h]

omit [CompleteSpace A] in
/-- The functions of fixed matrices have the involution of the matrices. -/
theorem involution_corner {T : Matrix (Fin V.dim) (Fin V.dim) A}
    (hT : T ∈ fixedMatrices α V.rep) : involution α (corner V T) = corner V Tᴴ := by
  ext t
  rw [corner_apply_of_mem V (conjTranspose_mem_fixedMatrices V hα hT), involution_apply,
    corner_apply, inv_inv, ← map_sandwich, Matrix.map_apply]
  congr 1
  rw [← conjTranspose_conjTranspose (V.values t), ← conjTranspose_sandwich, conjTranspose_apply,
    conjTranspose_conjTranspose]

end Star

end FurtherNotions.CrossedProduct
