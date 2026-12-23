/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AffineGroup.Cohomological.Coaction
import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.InvariantTheory.Comodule.Integral
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.FurtherProofs.BundleQuotient.Setting
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Groups of invertible matrices in blocks

The invertible matrices in blocks are a product of general linear groups, and the functions on a
general linear group have a normalised integral in characteristic zero.

## Main results

* `BundleQuotient.exists_isBlockLinear`: the group of invertible matrices in blocks is an affine
  group scheme with a normalised integral.
-/

noncomputable section

universe u

open Coalgebra HopfAlgebra TensorProduct RightComodule

variable {k : Type u} [Field k]

namespace RightComodule

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {H' : Type u} [CommRing H'] [HopfAlgebra k H']

/-- An integral on the other side is one after the antipode. -/
theorem isNormalizedIntegral_comp_antipode {μ : H →ₗ[k] k} (h1 : μ 1 = 1)
    (hμ : ∀ h, TensorProduct.lid k H (μ.rTensor H (comul h)) = μ h • (1 : H)) :
    IsNormalizedIntegral (μ ∘ₗ antipode k) := by
  refine ⟨by simp [h1], fun h ↦ ?_⟩
  have key := congrArg (antipode k) (hμ (antipode k h))
  rw [Hopf.comul_antipode, map_smul, antipode_one] at key
  refine Eq.trans ?_ key
  induction comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [antipode_antipode_of_commRing]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The product of two normalised integrals. -/
theorem IsNormalizedIntegral.tensor {μ : H →ₗ[k] k} {ν : H' →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hν : IsNormalizedIntegral ν) :
    IsNormalizedIntegral (LinearMap.mul' k k ∘ₗ TensorProduct.map μ ν) := by
  refine ⟨by simp [Algebra.TensorProduct.one_def, hμ.map_one, hν.map_one], fun x ↦ ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_smul, ha, hb]
  | tmul a b =>
    have key : ∀ (z : H ⊗[k] H) (w : H' ⊗[k] H'), TensorProduct.rid k (H ⊗[k] H')
        ((LinearMap.mul' k k ∘ₗ TensorProduct.map μ ν).lTensor (H ⊗[k] H')
          (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k k k k H H H' H' (z ⊗ₜ w))) =
        TensorProduct.rid k H (μ.lTensor H z) ⊗ₜ TensorProduct.rid k H' (ν.lTensor H' w) := by
      intro z w
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
      | tmul x y =>
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, tmul_add, hu, hv]
        | tmul u v => simp [smul_tmul', tmul_smul, smul_smul, mul_comm]
    rw [TensorProduct.comul_tmul]
    refine (key _ _).trans ?_
    rw [hμ.contract, hν.contract, smul_tmul_smul, ← Algebra.TensorProduct.one_def]
    simp

end RightComodule

namespace BundleQuotient

variable (k) in
/-- The invertible matrices in blocks are an affine group scheme with a normalised integral. -/
def HasBlockGroup {ι : Type} [Fintype ι] [DecidableEq ι] (block : ι → ℕ) : Prop :=
  ∃ (L : Type u) (_ : CommRing L) (_ : HopfAlgebra k L) (g : Matrix ι ι L) (μ : L →ₗ[k] k),
    (∀ i j, comul (R := k) (g i j) = ∑ l, g i l ⊗ₜ[k] g l j) ∧
    (∀ i j, counit (R := k) (g i j) = if i = j then 1 else 0) ∧
    (∀ i j, block i ≠ block j → g i j = 0) ∧
    (∀ (S : Type u) [CommRing S] [Algebra k S] (M : Matrix ι ι S), IsUnit M →
      (∀ i j, block i ≠ block j → M i j = 0) → ∃! ψ : L →ₐ[k] S, ∀ i j, ψ (g i j) = M i j) ∧
    IsNormalizedIntegral μ ∧ Algebra.FiniteType k L ∧ IsDomain L

section GeneralLinear

open Module.GeneralLinearBasis GeneralLinearQuotient

/-- The functions on a general linear group inside its coordinate ring as a localisation. -/
theorem exists_toGLCoord (d : ℕ) : ∃ e : CoordRing k d →ₐ[k] AffineGroup.GLCoord d k,
    Function.Injective e ∧ ∀ i j, e (entry k d i j) = AffineGroup.entry d k (i, j) := by
  have hU : IsUnit (Matrix.of fun i j => AffineGroup.entry d k (i, j)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← AffineGroup.toGLCoord_genDet]
    exact AffineGroup.isUnit_toGLCoord_genDet
  let e := (points k d (AffineGroup.GLCoord d k)).symm hU.unit
  have he : ∀ i j, e (entry k d i j) = AffineGroup.entry d k (i, j) := fun i j => by
    refine (points_symm_apply (k := k) _ _ false i j).trans ?_
    simp
  let q : MvPolynomial (Fin d × Fin d) k →ₐ[k] CoordRing k d :=
    MvPolynomial.aeval fun p => entry k d p.1 p.2
  have hq : IsUnit (q (Matrix.genDet (Fin d) k)) := by
    have h : q (Matrix.genDet (Fin d) k) = (universalMatrix k d).1.det := by
      refine (AlgHom.map_det q _).trans (congrArg Matrix.det (Matrix.ext fun i j => ?_))
      simp [q, universalMatrix_apply]
    rw [h]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (universalMatrix k d).isUnit
  let r := IsLocalization.Away.liftAlgHom (S := AffineGroup.GLCoord d k) _ hq
  have hr : r.comp e = AlgHom.id k _ := GeneralLinearQuotient.algHom_ext fun i j => by
    rw [AlgHom.comp_apply, he, AffineGroup.entry, AffineGroup.toGLCoord_apply,
      IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    simp [q]
  exact ⟨e, Function.LeftInverse.injective (g := r) (DFunLike.congr_fun hr), he⟩

/-- One block. -/
theorem hasBlockGroup_const [CharZero k] (d n : ℕ) : HasBlockGroup k fun _ : Fin d => n := by
  have hc : FDComod.IsComatrix (k := k) (entry k d) := ⟨comul_entry, counit_entry⟩
  obtain ⟨e, he, he'⟩ := exists_toGLCoord (k := k) d
  obtain ⟨φ, h1, hφ⟩ := AffineGroup.exists_invariant_functional hc
  have : IsDomain (AffineGroup.GLCoord d k) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Matrix.det_mvPolynomialX_ne_zero _ _))
  have hcomp : (AffineGroup.coordCoact hc).comp e =
      (Algebra.TensorProduct.map e (AlgHom.id k _)).comp (Bialgebra.comulAlgHom k _) :=
    GeneralLinearQuotient.algHom_ext fun i j => by
      simp [he', AffineGroup.coordCoact_entry, comul_entry]
  refine ⟨CoordRing k d, inferInstance, inferInstance, entry k d, _, comul_entry, counit_entry,
    fun _ _ h => absurd rfl h, fun S _ _ M hM _ => ?_, isNormalizedIntegral_comp_antipode
      (μ := φ ∘ₗ e.toLinearMap) (by simp [h1]) fun h => ?_, inferInstance,
    he.isDomain e.toRingHom⟩
  · refine ⟨(points k d S).symm hM.unit, fun i j => ?_, fun ψ hψ => ?_⟩
    · refine (points_symm_apply (k := k) _ _ false i j).trans ?_
      simp
    · refine GeneralLinearQuotient.algHom_ext fun i j => ?_
      rw [hψ]
      refine (Eq.trans (points_symm_apply (k := k) _ _ false i j) ?_).symm
      simp
  · refine Eq.trans ?_ (hφ (e h))
    rw [LinearMap.rTensor_comp_apply]
    exact congrArg (fun x => TensorProduct.lid k _ (φ.rTensor _ x))
      (DFunLike.congr_fun hcomp h).symm

end GeneralLinear

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {block : ι → ℕ} {block' : ι' → ℕ}

/-- The numbering of the rows does not matter. -/
theorem HasBlockGroup.comp_equiv (h : HasBlockGroup k block) (e : ι' ≃ ι) :
    HasBlockGroup k (block ∘ e) := by
  obtain ⟨L, _, _, g, μ, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨L, _, _, g.submatrix e e, μ, fun i j => ?_, fun i j => ?_, fun i j => h3 _ _,
    fun S _ _ M hM hM' => ?_, h5, h6, h7⟩
  · exact (h1 _ _).trans (e.sum_comp fun l => g (e i) l ⊗ₜ[k] g l (e j)).symm
  · exact (h2 _ _).trans (if_congr e.injective.eq_iff rfl rfl)
  · obtain ⟨ψ, hψ, hu⟩ := h4 S (M.submatrix e.symm e.symm)
      ((Matrix.isUnit_submatrix_equiv e.symm e.symm).2 hM) fun i j hij =>
        hM' _ _ (by simpa using hij)
    refine ⟨ψ, fun i j => (hψ _ _).trans (by simp), fun ψ' h' => hu ψ' fun i j => ?_⟩
    simpa using h' (e.symm i) (e.symm j)

/-- Two groups of matrices in different blocks. -/
theorem HasBlockGroup.sumElim [IsAlgClosed k] (h : HasBlockGroup k block)
    (h' : HasBlockGroup k block') (hb : ∀ i j, block i ≠ block' j) :
    HasBlockGroup k (Sum.elim block block') := by
  obtain ⟨L, _, _, g, μ, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨L', _, _, g', μ', h1', h2', h3', h4', h5', h6', h7'⟩ := h'
  refine ⟨L ⊗[k] L', inferInstance, inferInstance,
    Matrix.fromBlocks (g.map fun x => x ⊗ₜ 1) 0 0 (g'.map fun x => 1 ⊗ₜ x), _, ?_, ?_, ?_,
    fun S _ _ M hM hM' => ?_, h5.tensor h5', .trans h6 (.baseChange L),
    LanglandsSatake.isDomain_tensorProduct L L'⟩
  · rintro (i | i) (j | j)
    · simp [TensorProduct.comul_tmul, h1, sum_tmul, Algebra.TensorProduct.one_def]
    · simp
    · simp
    · simp [TensorProduct.comul_tmul, h1', tmul_sum, Algebra.TensorProduct.one_def]
  · rintro (i | i) (j | j)
    · simp [h2, TensorProduct.counit_tmul]
    · simp
    · simp
    · simp [h2', TensorProduct.counit_tmul]
  · rintro (i | i) (j | j) hij
    · simp [h3 i j hij]
    · simp
    · simp
    · simp [h3' i j hij]
  · have h12 : M.toBlocks₁₂ = 0 := Matrix.ext fun i j => hM' _ _ (hb i j)
    have h21 : M.toBlocks₂₁ = 0 := Matrix.ext fun i j => hM' _ _ (hb j i).symm
    have hU := hM
    rw [← M.fromBlocks_toBlocks, h21, Matrix.isUnit_fromBlocks_zero₂₁] at hU
    obtain ⟨ψ, hψ, hu⟩ := h4 S M.toBlocks₁₁ hU.1 fun i j => hM' (.inl i) (.inl j)
    obtain ⟨ψ', hψ', hu'⟩ := h4' S M.toBlocks₂₂ hU.2 fun i j => hM' (.inr i) (.inr j)
    refine ⟨Algebra.TensorProduct.lift ψ ψ' fun _ _ => Commute.all _ _, ?_, fun χ hχ => ?_⟩
    · rintro (i | i) (j | j)
      · simp [hψ, Matrix.toBlocks₁₁]
      · simpa using (hM' (.inl i) (.inr j) (hb i j)).symm
      · simpa using (hM' (.inr i) (.inl j) (hb j i).symm).symm
      · simp [hψ', Matrix.toBlocks₂₂]
    · refine Algebra.TensorProduct.ext (.trans (hu _ fun i j => ?_) ?_)
        (.trans (hu' _ fun i j => ?_) ?_)
      · simpa [Matrix.toBlocks₁₁] using hχ (.inl i) (.inl j)
      · ext x
        simp
      · simpa [Matrix.toBlocks₂₂] using hχ (.inr i) (.inr j)
      · ext x
        simp

variable [IsAlgClosed k] [CharZero k]

/-- Finitely many blocks. -/
theorem hasBlockGroup (N : ℕ) : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (block : ι → ℕ),
    (∀ i, block i < N) → HasBlockGroup k block := by
  induction N with
  | zero =>
    intro ι _ _ block h
    have : IsEmpty ι := ⟨fun i => Nat.not_lt_zero _ (h i)⟩
    convert (hasBlockGroup_const (k := k) 0 0).comp_equiv (Equiv.equivOfIsEmpty ι (Fin 0))
  | succ N ih =>
    intro ι _ _ block h
    have h1 := ih (fun i : {i // block i < N} => block i) fun i => i.2
    have h2 := (hasBlockGroup_const (k := k) _ N).comp_equiv
      (Fintype.equivFin {i // ¬ block i < N})
    convert (h1.sumElim h2 fun i _ => i.2.ne).comp_equiv (Equiv.sumCompl fun i => block i < N).symm
    refine funext fun i => ?_
    obtain ⟨x, rfl⟩ := (Equiv.sumCompl fun i => block i < N).surjective i
    rcases x with x | x
    · simp
    · simpa using Nat.le_antisymm (Nat.le_of_lt_succ (h x)) (not_lt.1 x.2)

/-- **The invertible matrices in blocks are an affine group scheme with a normalised integral.** -/
theorem exists_isBlockLinear {a : ℕ} (block : Fin a → ℕ) :
    ∃ (L : Type u) (_ : CommRing L) (_ : HopfAlgebra k L) (g : Fin a → Fin a → L) (μ : L →ₗ[k] k),
      IsBlockLinear k block g ∧ IsNormalizedIntegral μ ∧ Algebra.FiniteType k L ∧ IsDomain L := by
  obtain ⟨L, i, i', g, μ, h1, h2, h3, h4, h5⟩ := hasBlockGroup (k := k) (Finset.univ.sup block + 1)
    block fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  exact ⟨L, i, i', g, μ, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩

end BundleQuotient
