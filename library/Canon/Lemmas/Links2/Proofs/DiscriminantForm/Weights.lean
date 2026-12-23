import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Discriminant
import Canon.Published2.DiscriminantForm

/-!
# Gauss sums of integral matrices

The proofs on invariants of surgery use, for a symmetric integral matrix `A` with non-zero
determinant, the function `exp (2πi yᵀ A⁻¹ y)` on the cokernel of `A` and the function
`exp (πi yᵀ A⁻¹ y / 2)` on the cokernel of `2 A`.  The first is the official exponential of the
linking form of `A`.  The second is the exponential of the official discriminant form of the lattice
of integral vectors with the quadratic function `x ↦ xᵀ A x`.  Its sum is the complex conjugate of
the official Gauss sum, up to the square root of the order of the group.

* `Published2.Links.DiscriminantForm.linkingWeight_eq`: the linking form.
* `Published2.Links.DiscriminantForm.cokernelEquiv`: the cokernel of `2 A` as a discriminant group.
* `Published2.Links.DiscriminantForm.exp_discriminantForm_cokernelEquiv`: the discriminant form.
* `Published2.Links.DiscriminantForm.gaussSum_matrixForm`: the Gauss sum.
-/

noncomputable section

open Matrix Published2.DiscriminantForm

namespace Published2.Links.DiscriminantForm

variable {n : Type*} [Fintype n]

/-- The number `exp (2πi x)` of a rational number `x`. -/
private theorem exp_coe (x : ℚ) : exp (x : AddCircle (1 : ℚ)) = Canon.expPiI (2 * x) := by
  have h : exp (x : AddCircle (1 : ℚ)) =
      AddCircle.toCircle (T := 1) (((x : ℝ) : AddCircle (1 : ℝ))) := rfl
  rw [h, AddCircle.toCircle_apply_mk, Circle.coe_exp, Canon.expPiI_apply]
  congr 1
  push_cast
  ring

/-- **The exponential of the linking form** of the proofs is the official one, for every symmetric
integral matrix with non-zero determinant. -/
theorem linkingWeight_eq [DecidableEq n] {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0) :
    Canon.linkingWeight hA h = linkingWeight A hA h := by
  funext y
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact (exp_coe _).symm

variable (n) in
/-- The lattice of the integral vectors in the rational vectors. -/
def integralVectors : AddSubgroup (n → ℚ) :=
  ((Int.castAddHom ℚ).compLeft n).range

/-- The quadratic function `x ↦ xᵀ A x` of an integral matrix on the rational vectors. -/
def matrixForm (A : Matrix n n ℤ) : QuadraticFunction (n → ℚ) ℚ where
  toFun x := x ⬝ᵥ A.map (Int.cast : ℤ → ℚ) *ᵥ x
  polar_add_left x y z := by
    simp only [mulVec_add, add_dotProduct, dotProduct_add]
    ring

/-- The quadratic function of an integral matrix is integral on integral vectors. -/
theorem exists_matrixForm_eq (A : Matrix n n ℤ) :
    ∀ x ∈ integralVectors n, ∃ m : ℤ, matrixForm A x = m := by
  rintro _ ⟨y, rfl⟩
  refine ⟨y ⬝ᵥ A *ᵥ y, ?_⟩
  change Canon.ratVec y ⬝ᵥ _ *ᵥ Canon.ratVec y = _
  rw [← Canon.ratVec_mulVec]
  exact (RingHom.map_dotProduct (Int.castRingHom ℚ) y (A *ᵥ y)).symm

/-- The polar form of the quadratic function of a symmetric matrix. -/
private theorem polar_matrixForm {A : Matrix n n ℤ} (hA : A.IsSymm) (x y : n → ℚ) :
    QuadraticMap.polar (matrixForm A) x y = 2 * ((A.map (Int.cast : ℤ → ℚ) *ᵥ x) ⬝ᵥ y) := by
  have h : x ⬝ᵥ A.map (Int.cast : ℤ → ℚ) *ᵥ y = (A.map (Int.cast : ℤ → ℚ) *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hA.map (Int.cast : ℤ → ℚ)).eq]
  change (x + y) ⬝ᵥ _ *ᵥ (x + y) - x ⬝ᵥ _ *ᵥ x - y ⬝ᵥ _ *ᵥ y = _
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h, dotProduct_comm y (_ *ᵥ x)]
  ring

variable [DecidableEq n] {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0)

include h in
/-- Half the inverse matrix is inverse to twice the matrix. -/
private theorem mulVec_half (y : n → ℚ) :
    A.map (Int.cast : ℤ → ℚ) *ᵥ ((2⁻¹ : ℚ) • (A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ y) =
      (2⁻¹ : ℚ) • y := by
  rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (Canon.isUnit_det_map h), one_mulVec]

/-- The vector `(2 A)⁻¹ y` of the dual lattice for an integral vector `y`. -/
def dualVector : (n → ℤ) →+ dualLattice (matrixForm A) (integralVectors n) :=
  AddMonoidHom.mk' (fun y => ⟨(2⁻¹ : ℚ) • (A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ Canon.ratVec y, by
    rintro _ ⟨z, rfl⟩
    refine ⟨y ⬝ᵥ z, ?_⟩
    rw [polar_matrixForm hA, mulVec_half h, smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀
      two_ne_zero]
    exact (RingHom.map_dotProduct (Int.castRingHom ℚ) y z).symm⟩) fun y y' => Subtype.ext (by
      change (2⁻¹ : ℚ) • _ *ᵥ Canon.ratVec (y + y') = _
      rw [Canon.ratVec_add, mulVec_add, smul_add]
      rfl)

/-- The class of the vector `(2 A)⁻¹ y` in the discriminant group. -/
private def dualClass : (n → ℤ) →ₗ[ℤ] dualLattice (matrixForm A) (integralVectors n) ⧸
    (integralVectors n).addSubgroupOf (dualLattice (matrixForm A) (integralVectors n)) :=
  ((QuotientAddGroup.mk' _).comp (dualVector hA h)).toIntLinearMap

private theorem range_mulVecLin_eq_ker :
    LinearMap.range ((2 : ℤ) • A).mulVecLin = LinearMap.ker (dualClass hA h) := by
  ext y
  have h0 : y ∈ LinearMap.ker (dualClass hA h) ↔
      (dualVector hA h y : n → ℚ) ∈ integralVectors n :=
    QuotientAddGroup.eq_zero_iff (dualVector hA h y)
  rw [h0, Canon.mem_range_mulVecLin]
  refine exists_congr fun z => ?_
  have hu := Canon.isUnit_det_map h
  change _ ↔ Canon.ratVec z = (2⁻¹ : ℚ) • (A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ Canon.ratVec y
  constructor
  · rintro rfl
    rw [smul_mulVec, Canon.ratVec_smul, Canon.ratVec_mulVec, mulVec_smul, mulVec_mulVec,
      nonsing_inv_mul _ hu, one_mulVec, smul_smul]
    norm_num
  · intro hz
    refine funext fun i => Int.cast_injective (α := ℚ) ?_
    have h1 : Canon.ratVec (((2 : ℤ) • A) *ᵥ z) = Canon.ratVec y := by
      rw [smul_mulVec, Canon.ratVec_smul, Canon.ratVec_mulVec, hz, mulVec_half h, smul_smul]
      norm_num
    exact congrFun h1 i

private theorem dualClass_surjective : Function.Surjective (dualClass hA h) := by
  intro x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hx (i : n) : ∃ m : ℤ, 2 * (A.map (Int.cast : ℤ → ℚ) *ᵥ x.1) i = m := by
    obtain ⟨m, hm⟩ := x.2 (Pi.single i 1) ⟨Pi.single i 1, by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]⟩
    rw [polar_matrixForm hA, dotProduct_single_one] at hm
    exact ⟨m, hm⟩
  choose y hy using hx
  refine ⟨y, congrArg QuotientAddGroup.mk (Subtype.ext ?_)⟩
  change (2⁻¹ : ℚ) • (A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ Canon.ratVec y = x.1
  have h1 : Canon.ratVec y = (2 : ℚ) • A.map (Int.cast : ℤ → ℚ) *ᵥ x.1 :=
    funext fun i => (hy i).symm
  rw [h1, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (Canon.isUnit_det_map h), one_mulVec,
    smul_smul]
  norm_num

/-- The cokernel of `2 A` is the discriminant group of the lattice of integral vectors with the
quadratic function `x ↦ xᵀ A x`: the class of `y` corresponds to that of `(2 A)⁻¹ y`. -/
def cokernelEquiv : Canon.MatrixCokernel ((2 : ℤ) • A) ≃+
    dualLattice (matrixForm A) (integralVectors n) ⧸
      (integralVectors n).addSubgroupOf (dualLattice (matrixForm A) (integralVectors n)) :=
  ((Submodule.quotEquivOfEq _ _ (range_mulVecLin_eq_ker hA h)).trans
    ((dualClass hA h).quotKerEquivOfSurjective (dualClass_surjective hA h))).toAddEquiv

/-- **The exponential of the discriminant form** of the proofs is the one of the official form of
the lattice of integral vectors with the quadratic function `x ↦ xᵀ A x`, for every symmetric
integral matrix `A` with non-zero determinant. -/
theorem exp_discriminantForm_cokernelEquiv (y : Canon.MatrixCokernel ((2 : ℤ) • A)) :
    exp (discriminantForm (matrixForm A) (integralVectors n) (exists_matrixForm_eq A)
      (cokernelEquiv hA h y)) = Canon.discriminantWeight hA h y := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine (exp_coe (matrixForm A (dualVector hA h y))).trans (congrArg Canon.expPiI ?_)
  change 2 * (((2⁻¹ : ℚ) • _ *ᵥ Canon.ratVec y) ⬝ᵥ _ *ᵥ ((2⁻¹ : ℚ) • _ *ᵥ Canon.ratVec y)) = _
  rw [mulVec_half h, smul_dotProduct, dotProduct_smul, dotProduct_comm, smul_eq_mul, smul_eq_mul,
    Canon.dualPairing]
  ring

/-- **The Gauss sum**: the official one is the complex conjugate of the sum of the proofs, divided
by the square root of the order of the cokernel of `2 A`. -/
theorem gaussSum_matrixForm [Fintype (Canon.MatrixCokernel ((2 : ℤ) • A))]
    [Fintype (dualLattice (matrixForm A) (integralVectors n) ⧸
      (integralVectors n).addSubgroupOf (dualLattice (matrixForm A) (integralVectors n)))] :
    gaussSum (matrixForm A) (integralVectors n) (exists_matrixForm_eq A) =
      starRingEnd ℂ (∑ y, Canon.discriminantWeight hA h y) /
        √(Fintype.card (Canon.MatrixCokernel ((2 : ℤ) • A))) := by
  rw [gaussSum, ← Equiv.sum_comp (cokernelEquiv hA h).toEquiv, map_sum,
    Fintype.card_congr (cokernelEquiv hA h).toEquiv]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← exp_discriminantForm_cokernelEquiv, exp, exp, map_neg, AddCircle.toCircle_neg,
    Circle.coe_inv_eq_conj]
  rfl

end Published2.Links.DiscriminantForm
