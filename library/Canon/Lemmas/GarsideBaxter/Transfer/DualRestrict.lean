/-
The dual of a module over the quantum affine algebra, restricted to the finite quantum group.
-/
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep
import Canon.Lemmas.QuantumGroup.HopfOpposite
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The restriction of a dual module

For the coproduct `Δ e = e ⊗ 1 + k ⊗ e` the dual `W*` has `e ↦ -(k⁻¹ e)ᵗ`, `f ↦ -(f k)ᵗ` and
`k ↦ (k⁻¹)ᵗ`.  On the finite quantum group this is the transpose after `Uq.antipodeOp`; the
transposes of `-e_0` and `-f_0` are two vectors over the two top vectors of degree `±1`, the input
of the extension to the loop algebra.

## Main declarations

* `GarsideBaxter.Transfer.transposeHom`, `dualRestrict`.
* `GarsideBaxter.Transfer.isTypeOne_dualRestrict`, `dual_top_lowering`, `dual_top_raising`,
  `dual_top_commutator`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Transfer

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {W : Type*} [AddCommGroup W] [Module ℂ W]

variable (W) in
/-- Transposition, as an algebra map from the opposite algebra. -/
noncomputable def transposeHom : (End ℂ W)ᵐᵒᵖ →ₐ[ℂ] End ℂ (Dual ℂ W) :=
  AlgHom.ofLinearMap
    ((Dual.transpose (R := ℂ)).comp (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap)
    (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
    fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

/-- The dual of the restriction to the finite quantum group. -/
noncomputable def dualRestrict (π : QuantumAffine C q →ₐ[ℂ] End ℂ W) :
    Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] End ℂ (Dual ℂ W) :=
  (transposeHom W).comp
    ((AlgHom.op (π.comp (ofFinite C q))).comp (Uq.antipodeOp ℂ q (RootDatum.rootLattice C)))

variable {π : QuantumAffine C q →ₐ[ℂ] End ℂ W}

/-- The image of `K μ`. -/
theorem dualRestrict_K (μ : I →₀ ℤ) :
    dualRestrict π (Uq.K ℂ q _ μ) =
      transposeHom W (MulOpposite.op (π (kMonomial C q (-μ) : QuantumAffine C q))) := by
  simp [dualRestrict, ofFinite_K_eq]

/-- The image of `E i`. -/
theorem dualRestrict_E (i : I) :
    dualRestrict π (Uq.E ℂ q _ i) =
      transposeHom W (MulOpposite.op (-(π (k C q (-1) i) * π (x C q 1 i 0)))) := by
  simp [dualRestrict, ofFinite_E_eq, ofFinite_K_eq, ← Finsupp.single_neg, kMonomial_single]
  rfl

/-- The image of `F i`. -/
theorem dualRestrict_F (i : I) :
    dualRestrict π (Uq.F ℂ q _ i) =
      transposeHom W (MulOpposite.op (-(π (x C q (-1) i 0) * π (k C q 1 i)))) := by
  simp [dualRestrict, ofFinite_F_eq, ofFinite_K_eq, kMonomial_single]
  rfl

section Units

variable {kd : I → (End ℂ (Dual ℂ W))ˣ}
  (hk : ∀ i, dualRestrict π (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) = kd i)
include hk

/-- The units on the dual. -/
theorem dual_k_val (i : I) : (kd i : End ℂ (Dual ℂ W)) =
    transposeHom W (MulOpposite.op (π (k C q (-1) i))) := by
  rw [← hk, dualRestrict_K, LatticeDatum.rootLattice_root, ← Finsupp.single_neg,
    kMonomial_single, zpow_neg_one]
  rfl

/-- Their inverses. -/
theorem dual_k_inv_val (i : I) : (((kd i)⁻¹ : (End ℂ (Dual ℂ W))ˣ) : End ℂ (Dual ℂ W)) =
    transposeHom W (MulOpposite.op (π (k C q 1 i))) := by
  refine left_inv_eq_right_inv (Units.inv_mul (kd i)) ?_
  rw [dual_k_val hk, ← map_mul, ← MulOpposite.op_mul, ← map_mul,
    show k C q 1 i * k C q (-1) i = 1 from k_mul_k_neg 1 i, map_one, MulOpposite.op_one, map_one]

variable [Fintype I]

/-- The transpose of a weight vector has the same weight. -/
theorem transpose_mem_adWeight {μ : I → ℤ} {y : End ℂ W}
    (hy : y ∈ adWeight C (qPow C q) (kImage π) μ) :
    transposeHom W (MulOpposite.op y) ∈ adWeight C (qPow C q) kd μ := mem_adWeight.2 fun i => by
  have h := mem_adWeight.1 hy i
  have hinv : π (k C q 1 i) * π (k C q (-1) i) = 1 := by
    rw [← map_mul, show k C q 1 i * k C q (-1) i = 1 from k_mul_k_neg 1 i, map_one]
  have hinv' : π (k C q (-1) i) * π (k C q 1 i) = 1 := by
    rw [← map_mul, show k C q (-1) i * k C q 1 i = 1 by simpa using k_mul_k_neg (-1) i, map_one]
  rw [kImage_val] at h
  have h' : y * π (k C q (-1) i) =
      ((qPow C q i ^ C.toWeight μ i : ℂˣ) : ℂ) • (π (k C q (-1) i) * y) := by
    calc y * π (k C q (-1) i)
        = π (k C q (-1) i) * (π (k C q 1 i) * y) * π (k C q (-1) i) := by
          rw [← mul_assoc (π (k C q (-1) i)), hinv', one_mul]
      _ = _ := by
          rw [h, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, hinv, mul_one]
  rw [dual_k_val hk, ← map_mul, ← map_mul, ← map_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
    h', MulOpposite.op_smul]

end Units

section Weights

variable [Fintype I] [FiniteDimensional ℂ W]

omit [Fintype I] [FiniteDimensional ℂ W] in
/-- A monomial acts on a weight vector by the value of the weight. -/
theorem kMonomial_smul_of_mem_weightSpace {W : TypeOneModule C q} {y : I → ℤ} {v : W}
    (hv : v ∈ QuantumAffine.weightSpace C q W y) (μ : I →₀ ℤ) :
    (kMonomial C q μ : QuantumAffine C q) • v = ((q ^ C.weight y μ : ℂˣ) : ℂ) • v := by
  classical
  have h := (mem_weightSpace_restrict_iff y v).2 hv μ
  rw [← ofFinite_K_eq]
  exact h

omit [FiniteDimensional ℂ W] in
/-- The dual of a module of type one has a finite spanning family of eigenvectors of the
transposes of all monomials. -/
theorem exists_dual_eigenfamily (hq : ¬ IsOfFinOrder q) (W : TypeOneModule C q) :
    ∃ S : Set (Dual ℂ W), Submodule.span ℂ S = ⊤ ∧ ∀ ξ ∈ S, ∃ y : I → ℤ, ∀ μ : I →₀ ℤ,
      transposeHom W (MulOpposite.op (Algebra.lsmul ℂ ℂ W
        (kMonomial C q (-μ) : QuantumAffine C q))) ξ =
        ((q ^ C.weight y μ : ℂˣ) : ℂ) • ξ := by
  classical
  have hq' : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h => hq (h.of_pow (C.d_pos i).ne')
  have hint : DirectSum.IsInternal (QuantumAffine.weightSpace C q W) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_weightSpace hq') W.typeOne.2
  set b := hint.collectedBasis fun y =>
    Module.Free.chooseBasis ℂ (QuantumAffine.weightSpace C q W y)
  have : Finite (Σ y, Module.Free.ChooseBasisIndex ℂ (QuantumAffine.weightSpace C q W y)) :=
    Module.Finite.finite_basis b
  have :=
    Fintype.ofFinite (Σ y, Module.Free.ChooseBasisIndex ℂ (QuantumAffine.weightSpace C q W y))
  refine ⟨Set.range b.coord, eq_top_iff.2 fun η _ => ?_, ?_⟩
  · rw [← b.sum_dual_apply_smul_coord η]
    exact sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  rintro _ ⟨p, rfl⟩
  refine ⟨-p.1, fun μ => b.ext fun p' => ?_⟩
  have hk := kMonomial_smul_of_mem_weightSpace (W := W) (hint.collectedBasis_mem _ p' :
    b p' ∈ QuantumAffine.weightSpace C q W p'.1) (-μ)
  change b.coord p ((kMonomial C q (-μ) : QuantumAffine C q) • b p') = _
  rw [hk, map_smul, LinearMap.smul_apply]
  by_cases hpp : p' = p
  · subst hpp
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
    simp [CartanDatum.weight_neg]
  · rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hpp), smul_zero,
      smul_zero]

/-- The dual of the restriction of a type one module is of type one. -/
theorem isTypeOne_dualRestrict (hq : ¬ IsOfFinOrder q) (W : TypeOneModule C q) :
    QuantumGroup.IsTypeOne q (RootDatum.rootLattice C)
      (RepModule (dualRestrict
        (Algebra.lsmul ℂ ℂ W : QuantumAffine C q →ₐ[ℂ] End ℂ W))) := by
  classical
  obtain ⟨S, hS, hy⟩ := exists_dual_eigenfamily hq W
  set σ := dualRestrict (Algebra.lsmul ℂ ℂ W : QuantumAffine C q →ₐ[ℂ] End ℂ W)
  unfold QuantumGroup.IsTypeOne
  refine eq_top_iff.2 fun u _ => ?_
  obtain ⟨η, rfl⟩ := (RepModule.of σ).surjective u
  have hη : η ∈ Submodule.span ℂ S := hS ▸ Submodule.mem_top
  induction hη using Submodule.span_induction with
  | mem ξ hξ =>
    obtain ⟨y, hy⟩ := hy ξ hξ
    refine Submodule.subset_span ⟨C.weight y, fun i =>
      ⟨y i, LatticeDatum.weight_rootLattice_root ..⟩, fun μ => ?_⟩
    change RepModule.of σ (σ (Uq.K ℂ q _ μ) ξ) = _ • RepModule.of σ ξ
    rw [← map_smul, show σ (Uq.K ℂ q _ μ) = _ from dualRestrict_K μ, hy μ]
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c (ha trivial)

end Weights

section Tops

variable [FiniteDimensional ℂ W] [Fintype I] [DecidableEq I] {kd : I → (End ℂ (Dual ℂ W))ˣ}
  (hk : ∀ i, dualRestrict π (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) = kd i)
  (hπ : π (cHalf C q 1) = 1) (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
  (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {l : List I} {j : I} (hpath : IsHighestRootPath C l j)
include hk hπ hC hind hq hpath

omit hk in
/-- `e_0` commutes with the `f_i`, and `f_0` with the `e_i`, on a finite-dimensional action. -/
theorem commute_eZero_f_and_fZero_e (i : I) :
    Commute (π (eZero C q l j)) (π (x C q (-1) i 0)) ∧
      Commute (π (fZero C q l j)) (π (x C q 1 i 0)) := by
  obtain ⟨-, hZ, hZ'⟩ := top_lowering hπ hC hind hq hpath
  obtain ⟨-, hB, hB'⟩ := top_raising hπ hC hind hq hpath
  have hKK : kTheta C q l j 1 * kTheta C q l j (-1) = 1 := by
    rw [kTheta_one, kTheta_neg_one, kWeight_mul_neg]
  set K := π (kTheta C q l j 1)
  set K' := π (kTheta C q l j (-1))
  have hK : K * K' = 1 := by rw [← map_mul, hKK, map_one]
  have hK' : K' * K = 1 := by
    rw [← map_mul, kTheta_one, kTheta_neg_one, kWeight_neg_mul, map_one]
  set c : ℂˣ := qPow C q i ^ C.toWeight (pathSum l j) i
  have hw : -C.toWeight (-pathSum l j) i = C.toWeight (pathSum l j) i := by
    rw [C.toWeight_neg, Pi.neg_apply, neg_neg]
  constructor
  · have hf := (adLower_eq_zero_iff hZ i _).1 (hZ' i)
    rw [hw, map_mul] at hf
    have hx : π (x C q (-1) i 0) * K = (c : ℂ) • (K * π (x C q (-1) i 0)) := by
      rw [show K = π (kWeight C q (pathSum l j) : QuantumAffine C q) from
        congrArg π (kTheta_one l j), map_kWeight_mul_x π _ (-1) i, smul_smul, ← Units.val_mul,
        ← zpow_add]
      simp
    have := congrArg (· * K') hf
    simp only [smul_mul_assoc, mul_assoc] at this
    rw [hK, mul_one] at this
    rw [Commute, SemiconjBy, this, ← mul_assoc K, ← mul_smul_comm, ← smul_mul_assoc, ← hx,
      mul_assoc, hK, mul_one]
  · have he := (adLower_inv_eq_zero_iff hB i _).1 (hB' i)
    rw [map_mul] at he
    have hx : π (x C q 1 i 0) * K' = (c : ℂ) • (K' * π (x C q 1 i 0)) := by
      rw [show K' = π (kWeight C q (-pathSum l j) : QuantumAffine C q) from
        congrArg π (kTheta_neg_one l j), map_kWeight_mul_x π _ 1 i, smul_smul, ← Units.val_mul,
        ← zpow_add, C.toWeight_neg]
      simp
    rw [← mul_assoc, hx, smul_mul_assoc] at he
    have := congrArg (K * ·) (smul_right_injective _ c.ne_zero he)
    simp only [← mul_assoc, hK, show K * π (kTheta C q l j (-1)) = 1 from hK, one_mul] at this
    exact this.symm

/-- **The lowest vector on the dual.** -/
theorem dual_top_lowering :
    transposeHom W (MulOpposite.op (-π (eZero C q l j))) ∈
        adWeight C (qPow C q) kd (-pathSum l j) ∧
      ∀ i, adLower (dualRestrict π (Uq.F ℂ q _ i)) (kd i)
        (transposeHom W (MulOpposite.op (-π (eZero C q l j)))) = 0 := by
  refine ⟨transpose_mem_adWeight hk (neg_mem ?_), fun i => ?_⟩
  · obtain ⟨-, hZ, -⟩ := top_lowering hπ hC hind hq hpath
    have hK : π (kWeight C q (-pathSum l j) : QuantumAffine C q) ∈
        adWeight C (qPow C q) (kImage π) 0 := mem_adWeight.2 fun a => by
      rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, kImage_val,
        ← map_mul, ← map_mul, (commute_k_kWeight 1 a _).eq]
    have := mul_mem_adWeight hZ hK
    rwa [← map_mul, mul_assoc, kTheta_one, kWeight_mul_neg, mul_one, add_zero] at this
  · have hc := (commute_eZero_f_and_fZero_e hπ hC hind hq hpath i).1
    have hkk : π (k C q 1 i) * π (k C q (-1) i) = 1 := by
      rw [← map_mul, show k C q 1 i * k C q (-1) i = 1 from k_mul_k_neg 1 i, map_one]
    rw [adLower_apply, dual_k_inv_val hk, dual_k_val hk, dualRestrict_F]
    simp only [← map_mul (transposeHom W), ← MulOpposite.op_mul, ← map_sub (transposeHom W),
      ← MulOpposite.op_sub]
    convert map_zero (transposeHom W) using 2
    rw [← MulOpposite.op_zero]
    congr 1
    simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
    rw [← mul_assoc (π (k C q 1 i)) (π (k C q (-1) i)), hkk, one_mul, ← mul_assoc, hc.eq,
      mul_assoc, sub_self]

/-- **The lowest vector of the mirrored action on the dual.** -/
theorem dual_top_raising :
    transposeHom W (MulOpposite.op (-π (fZero C q l j))) ∈
        adWeight C (qPow C q) kd (pathSum l j) ∧
      ∀ i, adLower (dualRestrict π (Uq.E ℂ q _ i)) (kd i)⁻¹
        (transposeHom W (MulOpposite.op (-π (fZero C q l j)))) = 0 := by
  have hwt : π (fZero C q l j) ∈ adWeight C (qPow C q) (kImage π) (pathSum l j) := by
    obtain ⟨-, hB, -⟩ := top_raising hπ hC hind hq hpath
    have hK : π (kWeight C q (pathSum l j) : QuantumAffine C q) ∈
        adWeight C (qPow C q) (kImage π) 0 := mem_adWeight.2 fun a => by
      rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, kImage_val,
        ← map_mul, ← map_mul, (commute_k_kWeight 1 a _).eq]
    have := mul_mem_adWeight hK hB
    rwa [← map_mul, ← mul_assoc, kTheta_neg_one, kWeight_mul_neg, one_mul, zero_add] at this
  refine ⟨transpose_mem_adWeight hk (neg_mem hwt), fun i => ?_⟩
  · have hkf := mem_adWeight.1 hwt i
    rw [kImage_val] at hkf
    have hc := (commute_eZero_f_and_fZero_e hπ hC hind hq hpath i).2
    have hkk : π (k C q 1 i) * π (k C q (-1) i) = 1 := by
      rw [← map_mul, show k C q 1 i * k C q (-1) i = 1 from k_mul_k_neg 1 i, map_one]
    have hkk' : π (k C q (-1) i) * π (k C q 1 i) = 1 := by
      rw [← map_mul, show k C q (-1) i * k C q 1 i = 1 by simpa using k_mul_k_neg (-1) i, map_one]
    rw [adLower_apply, inv_inv, dual_k_inv_val hk, dual_k_val hk, dualRestrict_E]
    simp only [← map_mul (transposeHom W), ← MulOpposite.op_mul, ← map_sub (transposeHom W),
      ← MulOpposite.op_sub]
    convert map_zero (transposeHom W) using 2
    rw [← MulOpposite.op_zero]
    congr 1
    simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
    have hfk := congrArg (fun z => π (k C q (-1) i) * z * π (k C q (-1) i)) hkf
    simp only [mul_smul_comm, smul_mul_assoc] at hfk
    rw [mul_assoc (π (k C q (-1) i)) (π (fZero C q l j) * π (k C q 1 i)),
      mul_assoc (π (fZero C q l j)) (π (k C q 1 i)), hkk, mul_one, ← mul_assoc (π (k C q (-1) i)),
      hkk', one_mul] at hfk
    rw [← mul_assoc (π (fZero C q l j)), hfk, smul_mul_assoc, mul_assoc (π (k C q (-1) i)), hc.eq,
      mul_smul_comm, ← mul_assoc (π (k C q 1 i)), hkk, one_mul, mul_smul_comm, mul_smul_comm,
      sub_self]

omit [FiniteDimensional ℂ W] hk hπ hC hind hq hpath in
/-- **The commutator of the two lowest vectors on the dual.** -/
theorem dual_top_commutator {c : ℂ}
    (h : π (eZero C q l j) * π (fZero C q l j) - π (fZero C q l j) * π (eZero C q l j) =
      c • (π (kTheta C q l j (-1)) - π (kTheta C q l j 1))) :
    transposeHom W (MulOpposite.op (-π (eZero C q l j))) *
          transposeHom W (MulOpposite.op (-π (fZero C q l j))) -
        transposeHom W (MulOpposite.op (-π (fZero C q l j))) *
          transposeHom W (MulOpposite.op (-π (eZero C q l j))) =
      c • (dualRestrict π (Uq.K ℂ q _ (Finsupp.equivFunOnFinite.symm (-pathSum l j))) -
        dualRestrict π (Uq.K ℂ q _ (Finsupp.equivFunOnFinite.symm (pathSum l j)))) := by
  have e₁ : (-(Finsupp.equivFunOnFinite.symm (-pathSum l j)) : I →₀ ℤ) =
      Finsupp.equivFunOnFinite.symm (pathSum l j) := by ext; simp
  have e₂ : (-(Finsupp.equivFunOnFinite.symm (pathSum l j)) : I →₀ ℤ) =
      Finsupp.equivFunOnFinite.symm (-pathSum l j) := by ext; simp
  rw [dualRestrict_K, dualRestrict_K, e₁, e₂]
  simp only [← map_mul (transposeHom W), ← MulOpposite.op_mul, ← map_sub (transposeHom W),
    ← MulOpposite.op_sub, ← map_smul (transposeHom W), ← MulOpposite.op_smul]
  congr 2
  rw [kTheta_one, kTheta_neg_one] at h
  simp only [kWeight] at h ⊢
  simp only [neg_mul, mul_neg, neg_neg]
  rw [← neg_sub, h, ← smul_neg, neg_sub]

end Tops

end GarsideBaxter.Transfer
