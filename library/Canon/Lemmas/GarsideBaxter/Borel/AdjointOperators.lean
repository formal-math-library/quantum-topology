/-
The adjoint operators on an algebra with an action of the quantum affine algebra.
-/
import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.QuantumAffine.LoopExistence.RootTriples
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# The adjoint operators of the finite nodes

For an algebra map `π` of central charge one from the quantum affine algebra to any algebra `A`,
which may be of infinite dimension, the adjoint operators `e y ↦ (e y - y e) k⁻¹` and
`f y ↦ f y - k⁻¹ y k f` form a degree one system on the images of the `x⁻_{i,1}`. The lowering
operators are twisted derivations.

## Main statements

* `GarsideBaxter.Adjoint.degreeOne`: the degree one system.
* `GarsideBaxter.Adjoint.adE_adF_sub`: the commutator on a weight space.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Adjoint

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]
  (π : QuantumAffine C q →ₐ[ℂ] A)

/-- The raising adjoint operator `y ↦ (e_i y - y e_i) k_i⁻¹`. -/
noncomputable def adE (i : I) : End ℂ A :=
  adRaise (π (x C q 1 i 0)) (kImage π i)

/-- The lowering adjoint operator `y ↦ f_i y - k_i⁻¹ y k_i f_i`. -/
noncomputable def adF (i : I) : End ℂ A :=
  adLower (π (x C q (-1) i 0)) (kImage π i)

/-- The value of `adE`. -/
theorem adE_apply (i : I) (y : A) :
    adE π i y = (π (x C q 1 i 0) * y - y * π (x C q 1 i 0)) * π (k C q (-1) i) := by
  rw [adE, adRaise_apply, kImage_inv_val]

/-- The value of `adF`. -/
theorem adF_apply (i : I) (y : A) :
    adF π i y = π (x C q (-1) i 0) * y -
      π (k C q (-1) i) * y * π (k C q 1 i) * π (x C q (-1) i 0) := by
  rw [adF, adLower_apply, kImage_inv_val, kImage_val, mul_assoc (_ * y)]

/-- `k_i^s k_i^{-s} = 1` in the algebra. -/
theorem map_k_mul_k_neg (s : ℤˣ) (i : I) : π (k C q s i) * π (k C q (-s) i) = 1 := by
  rw [← map_mul, k_mul_k_neg, map_one]

/-- The lowering operator is a twisted derivation. -/
theorem adF_mul (i : I) (y z : A) : adF π i (y * z) = adF π i y * z +
    π (k C q (-1) i) * y * π (k C q 1 i) * adF π i z := by
  have h : ∀ w : A, π (k C q 1 i) * (π (k C q (-1) i) * w) = w := fun w => by
    rw [← mul_assoc, map_k_mul_k_neg, one_mul]
  simp only [adF_apply, sub_mul, mul_sub, mul_assoc, h]
  abel

variable [Fintype I]

/-- The weight spaces of the adjoint action of the Cartan generators. -/
noncomputable def weight (μ : I → ℤ) : Submodule ℂ A :=
  adWeight C (qPow C q) (kImage π) μ

/-- Conjugation on a weight space. -/
theorem k_inv_mul_mul_k {μ : I → ℤ} {y : A} (hy : y ∈ weight π μ) (i : I) :
    π (k C q (-1) i) * y * π (k C q 1 i) =
      ((qPow C q i ^ (-C.toWeight μ i) : ℂˣ) : ℂ) • y := by
  rw [← kImage_inv_val, inv_mul_smul (mem_adWeight.1 hy i), smul_mul_assoc, ← kImage_val,
    Units.inv_mul_cancel_right, ← zpow_neg]

/-- The weight spaces are independent. -/
theorem iSupIndep_weight (hC : C.IsFiniteType) (hv : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    iSupIndep (weight π) := by
  have hk := kImage_comm π
  have hcomm : Pairwise fun i j => Commute (adCartan (kImage π i)) (adCartan (kImage π j)) :=
    fun i j _ => by
      refine LinearMap.ext fun y => ?_
      simp only [adCartan, End.mul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply]
      simp only [← mul_assoc, ← Units.val_mul, (hk i j).eq]
      simp only [mul_assoc, ← Units.val_mul, ((hk i j).inv_left.inv_right).eq]
  have hind := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun i => adCartan (kImage π i)) fun i j φ => by
      rcases eq_or_ne j i with rfl | h
      · exact End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) φ
      · exact End.mapsTo_maxGenEigenspace_of_comm (hcomm h) φ
  refine (hind.comp (f := fun μ i => ((qPow C q i ^ C.toWeight μ i : ℂˣ) : ℂ)) ?_).mono
    fun μ => iInf_mono fun i => End.eigenspace_le_maxGenEigenspace
  intro μ ν h
  refine hC.toWeight_injective (funext fun i => ?_)
  exact injective_zpow_iff_not_isOfFinOrder.2 (hv i) (Units.ext (congrFun h i))

variable [DecidableEq I]

/-- The weight of a current. -/
theorem map_x_mem_weight (s : ℤˣ) (i : I) (r : ℤ) :
    π (x C q s i r) ∈ weight π ((s : ℤ) • Pi.single i 1) :=
  map_x_mem_adWeight π s i r

/-- The lowering operator lowers the weight. -/
theorem adF_mem_weight (i : I) {μ : I → ℤ} {y : A} (hy : y ∈ weight π μ) :
    adF π i y ∈ weight π (μ - Pi.single i 1) :=
  (chevalleyTriples π).adLower_mem i hy

/-- Powers of the lowering operator lower the weight. -/
theorem pow_adF_mem_weight (i : I) {μ : I → ℤ} {y : A} (hy : y ∈ weight π μ) (m : ℕ) :
    (adF π i ^ m) y ∈ weight π (μ - (m : ℤ) • Pi.single i 1) :=
  (chevalleyTriples π).lower_pow_mem i hy m

variable {π} (hπ : π (cHalf C q 1) = 1) (hC : C.IsFiniteType)
  (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hπ

omit [Fintype I] [DecidableEq I] in
/-- `ad e_i` takes `x⁻_{i,1}` to `h_{i,1}`. -/
theorem adE_x (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (i : I) :
    adE π i (π (x C q (-1) i 1)) = π (h C q i ⟨1, one_ne_zero⟩) :=
  adRaise_lowering hπ hq i

omit [Fintype I] [DecidableEq I] in
/-- `ad f_i` takes `h_{l,1}` to a multiple of `x⁻_{i,1}`. -/
theorem adF_h (i l : I) : adF π i (π (h C q l ⟨1, one_ne_zero⟩)) =
    qInt (qPow C q l) (C.cartan l i) • π (x C q (-1) i 1) := by
  rw [adF_apply]
  have hc : π (k C q (-1) i) * π (h C q l ⟨1, one_ne_zero⟩) * π (k C q 1 i) =
      π (h C q l ⟨1, one_ne_zero⟩) := by
    rw [← map_mul, ← map_mul, (commute_k_of_commute (k_mul_h_comm i l _) (-1)).eq, mul_assoc,
      show k C q (-1) i * k C q 1 i = 1 by simpa using k_mul_k_neg (C := C) (q := q) (-1) i,
      mul_one]
  rw [hc, ← neg_sub, map_h_commutator_x hπ]
  simp

omit [Fintype I] [DecidableEq I] in
/-- `ad e_i` takes `h_{i,1}` to `-[2] x⁺_{i,1} k_i⁻¹`. -/
theorem adE_h_self (i : I) : adE π i (π (h C q i ⟨1, one_ne_zero⟩)) =
    (-qInt (qPow C q i) 2) • (π (x C q 1 i 1) * π (k C q (-1) i)) := by
  rw [adE_apply, ← neg_sub, map_h_commutator_x hπ, C.cartan_diag]
  simp

omit hπ in
/-- The raising operator raises the weight. -/
theorem adE_mem_weight (i : I) {μ : I → ℤ} {y : A} (hy : y ∈ weight π μ) :
    adE π i y ∈ weight π (μ + Pi.single i 1) :=
  (chevalleyTriples π).adRaise_mem i hy

include hq

omit hπ in
/-- The commutator of the two operators of a node on a weight space. -/
theorem adE_adF_sub (i : I) {μ : I → ℤ} {y : A} (hy : y ∈ weight π μ) :
    adE π i (adF π i y) - adF π i (adE π i y) = qInt (qPow C q i) (C.toWeight μ i) • y :=
  (chevalleyTriples π).comm_adjoint hq i hy

include hC

/-- **The degree one system of the `x⁻_{i,1}`**, in an algebra of any dimension. Its weight
spaces consist of the weight vectors on which all adjoint operators are nilpotent. -/
theorem degreeOne : DegreeOne C (qPow C q)
    (adIntegrable C (qPow C q) (kImage π) (fun i => π (x C q 1 i 0))
      (fun i => π (x C q (-1) i 0))) (adE π) (adF π) (fun i => π (x C q (-1) i 1)) :=
  degreeOne_lowering hπ hC hq

end GarsideBaxter.Adjoint
