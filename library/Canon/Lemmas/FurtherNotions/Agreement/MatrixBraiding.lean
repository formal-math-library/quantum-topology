import Canon.Lemmas.FurtherNotions.Agreement.WeightIdempotent
import Canon.Lemmas.QuantumInvariant.BraidingIntertwiner
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The universal R-matrix of two modules as a matrix

`QuantumGroup.braiding` writes the braiding of two modules of a quantum group as a matrix, for the
opposite coproduct. Its R-matrix is the matrix of the operator `FurtherNotions.universalRMatrix`.

## Main results

* `FurtherNotions.toMatrix_universalRMatrix`
-/

open scoped Kronecker TensorProduct

namespace FurtherNotions

open QuantumGroup RMatrixBraiding QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {s : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Module.Basis ι k V}
  {ρ : Uq k (s ^ C.index) (RootDatum.rootLattice C) →ₐ[k] Matrix ι ι k}
  (hρ : ∀ u, ρ u = LinearMap.toMatrix b b (action C s V u))

include hρ

/-- A vector has a weight exactly when its coordinates form a weight vector of the matrix module. -/
theorem equivFun_mem_weightVectors {μ : I → ℤ} {v : V} :
    b.equivFun v ∈ weightVectors C s ρ μ ↔ v ∈ vectors C s V μ := by
  rw [vectors, mem_weightSpace_rootLattice_iff]
  refine forall_congr' fun i => ?_
  have h : (ρ (Uq.K k (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))).mulVec
      (b.equivFun v) =
        b.equivFun (Uq.K k (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1) • v) := by
    rw [hρ]
    exact LinearMap.toMatrix_mulVec_repr b b _ v
  rw [h, ← map_smul, b.equivFun.injective.eq_iff, CartanDatum.weight_single, one_mul]

/-- The coordinates of the module are the sum of the weight spaces of the matrix module. -/
theorem iSup_weightVectors_eq_top (hV : ⨆ μ, vectors C s V μ = ⊤) :
    ⨆ μ, weightVectors C s ρ μ = ⊤ := by
  refine top_le_iff.1 fun x hx => ?_
  clear hx
  obtain ⟨v, rfl⟩ := b.equivFun.surjective x
  have hv : v ∈ ⨆ μ, vectors C s V μ := hV ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem μ v hv => exact Submodule.mem_iSup_of_mem μ ((equivFun_mem_weightVectors hρ).2 hv)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact Submodule.add_mem _ hv hw

/-- The projections onto the weight spaces as matrices. -/
theorem weightProj_eq_toMatrix (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hV : DirectSum.IsInternal (vectors C s V)) (μ : I → ℤ) :
    weightProj C s ρ μ = LinearMap.toMatrix b b (weightIdempotent C s V μ) := by
  have hW := iSup_weightVectors_eq_top hρ hV.submodule_iSup_eq_top
  refine matrix_ext_of_weightVectors hW fun ν x hx => ?_
  obtain ⟨v, rfl⟩ := b.equivFun.surjective x
  have hv := (equivFun_mem_weightVectors hρ).1 hx
  have h : (LinearMap.toMatrix b b (weightIdempotent C s V μ)).mulVec (b.equivFun v) =
      b.equivFun (weightIdempotent C s V μ v) := LinearMap.toMatrix_mulVec_repr b b _ v
  rw [h]
  by_cases hνμ : ν = μ
  · subst hνμ
    rw [weightProj_mulVec_of_mem hq hW hx, weightIdempotent_apply_self hV hv]
  · rw [weightProj_mulVec_of_mem_of_ne hq hW hx hνμ, weightIdempotent_apply_of_ne hV hνμ hv,
      map_zero]

omit hρ in
/-- The coefficient of a term of the universal R-matrix through divided powers. -/
theorem coeff_eq {v : kˣ} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) :
    (v : k) ^ (n * (n - 1) / 2) * ((v : k) - (v⁻¹ : kˣ)) ^ n / qFactorial v n =
      Uq.quasiCoeff k v n := by
  have hF : qFactorial v n ≠ 0 := KBinomial.qFactorial_ne_zero hv n
  rw [div_eq_iff hF, Uq.quasiCoeff_mul_qFactorial hv]
  have h : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
    rcases n with _ | n
    · rfl
    · rw [show (n + 1) * (n + 1 + 1) = (n + 1) * (n + 1 - 1) + 2 * (n + 1) by
        rw [Nat.add_sub_cancel]; ring, Nat.add_mul_div_left _ _ two_pos]
  have hx0 : (v : k) ≠ 0 := v.ne_zero
  rw [h, Units.val_pow_eq_pow_val, pow_add, mul_assoc, ← mul_pow]
  congr 2
  rw [zpow_neg, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, zpow_ofNat,
    Units.val_pow_eq_pow_val]
  field_simp

variable {W : Type*} [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {b' : Module.Basis ι' k W}
  {ρ' : Uq k (s ^ C.index) (RootDatum.rootLattice C) →ₐ[k] Matrix ι' ι' k}

/-- **The universal R-matrix of two modules as a matrix.** -/
theorem toMatrix_universalRMatrix
    (hρ' : ∀ u, ρ' u = LinearMap.toMatrix b' b' (action C s W u))
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hV : DirectSum.IsInternal (vectors C s V))
    (hW : DirectSum.IsInternal (vectors C s W)) (w : {w : List I // C.IsLongestWord w}) :
    LinearMap.toMatrix (b.tensorProduct b') (b.tensorProduct b') (universalRMatrix C s V W w) =
      Matrix.kroneckerAlgEquiv ι ι' k
        (rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : kˣ) : k))
          (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
          (eDiv C s ρ') (fDiv C s ρ') (weightProj C s ρ') w) := by
  have hC := w.2.isFiniteType
  have hterm (c : k) (X : Matrix ι ι k) (Y : Matrix ι' ι' k) :
      Matrix.kroneckerAlgEquiv ι ι' k (c • (X ⊗ₜ[k] Y)) = c • (X ⊗ₖ Y) := by
    rw [map_smul]
    rfl
  change LinearMap.toMatrixAlgEquiv (b.tensorProduct b') _ = _
  rw [universalRMatrix, rMatrixFormula, map_mul, map_mul, map_list_prod, map_list_prod,
    List.map_ofFn, List.map_ofFn, AddEquivClass.map_finsum, AddEquivClass.map_finsum]
  congr 1
  · refine finsum_congr fun p => ?_
    rw [hterm, weightProj_eq_toMatrix hρ hq hV, weightProj_eq_toMatrix hρ' hq hW, map_smul,
      ← TensorProduct.toMatrix_map]
    rfl
  · refine congrArg List.prod (congrArg List.ofFn (funext fun r => ?_))
    rw [Function.comp_apply, Function.comp_apply, AddEquivClass.map_finsum,
      AddEquivClass.map_finsum]
    refine finsum_congr fun n => ?_
    have hE : Uq.posRootVector k (s ^ C.index) C w r =
        Uq.braidWord k (s ^ C.index) hC hq ((w : List I).take r)
          (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) ((w : List I).get r)) :=
      Uq.rootVectorE_eq_braidWord hC hq _ r
    have hF : Uq.negRootVector k (s ^ C.index) C w r =
        Uq.braidWord k (s ^ C.index) hC hq ((w : List I).take r)
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) ((w : List I).get r)) :=
      Uq.rootVectorF_eq_braidWord hC hq _ r
    have h1 := congrArg
      (fun t => Matrix.kroneckerAlgEquiv ι ι' k (Algebra.TensorProduct.map ρ ρ' t))
      (Uq.quasiTerm_eq_smul_dividedPower (pow_d_pow_ne_one hq ((w : List I).get r))
        (Uq.posRootVector k (s ^ C.index) C w r) (Uq.negRootVector k (s ^ C.index) C w r) n)
    simp only [Uq.quasiTerm, map_smul, Algebra.TensorProduct.map_tmul] at h1
    rw [eDiv, fDiv,
      braidConj_map_dividedPower hC hq (iSup_weightVectors_eq_top hρ hV.submodule_iSup_eq_top),
      braidConj_map_dividedPower hC hq (iSup_weightVectors_eq_top hρ' hW.submodule_iSup_eq_top),
      ← hE, ← hF, map_smul, map_smul]
    refine Eq.trans ?_ h1
    rw [coeff_eq (pow_d_pow_ne_one hq _)]
    refine congrArg _ ((TensorProduct.toMatrix_map b b' b b' _ _).trans ?_)
    rw [hρ, hρ']
    rfl

end FurtherNotions
