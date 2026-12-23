/-
The coefficients of the transfer matrix of a module of category O from the modes on the tensor
product.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.TensorTrace

/-!
# Transfer matrices and modes

For a module `V` with a decomposition into weight spaces, possibly infinite-dimensional, a matrix
coefficient on `W` of the coefficient of `u^y z^m` of the transfer matrix, without its Cartan
factor, is the trace over `V_y` of the matrix coefficient of the mode `θ_m` on `V ⊗ W`.  A linear
relation between the modes is therefore one between the matrices of the transfer matrix.

## Main statements

* `GarsideBaxter.Transfer.sum_smul_transferCoefficient_eq_zero`.
* `GarsideBaxter.Transfer.sum_smul_transferSeriesMatrix_eq_zero`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- A linear relation between the modes on `V ⊗ W` holds between the coefficients of the transfer
matrix. -/
theorem sum_smul_transferCoefficient_eq_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ) {V : ModuleCat.{0} (borel C q)}
    (htop : (⨆ ω, Borel.weightSpace C q V ω) = ⊤) (W : TypeOneModule C q) {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (k : ι → ℕ) (H : ∑ p ∈ s, c p • thetaMode V W Θ (k p) = 0)
    (y : I → ℤ) : ∑ p ∈ s, c p • twistedTrace C q Θ h V W (k p) y = 0 := by
  set part := TensorProduct.lift
    ((LinearMap.lsmul ℂ (End ℂ W)).compl₁₂ (weightTrace C q V y) W.loopEnd.toLinearMap)
  suffices hsum : ∑ p ∈ s, c p • part (Θ (imaginaryDegree C (k p))) = 0 by
    simp only [transferCoefficient_def, ← smul_mul_assoc, ← Finset.sum_mul]
    rw [hsum, zero_mul]
  refine LinearMap.ext fun w => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  let F : End ℂ (V ⊗[ℂ] W) →ₗ[ℂ] ℂ :=
    blockTrace (Borel.weightSpace C q V) (Borel.weightCharacter C q y) ∘ₗ
      ((TensorProduct.rid ℂ V).toLinearMap ∘ₗ φ.lTensor V).compRight ℂ ∘ₗ
        LinearMap.lcomp ℂ (V ⊗[ℂ] W) ((TensorProduct.mk ℂ V W).flip w)
  have hF : ∀ t, F (pairEnd V W t) = φ (part t w) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp [ht, ht']
    | tmul a x =>
      have hM : ((TensorProduct.rid ℂ V).toLinearMap ∘ₗ φ.lTensor V) ∘ₗ
          (pairEnd V W (a ⊗ₜ x) ∘ₗ (TensorProduct.mk ℂ V W).flip w) =
            φ (W.loopEnd x w) • Algebra.lsmul ℂ ℂ V a :=
        LinearMap.ext fun v => by simp [pairEnd_tmul]
      change blockTrace _ _ (((TensorProduct.rid ℂ V).toLinearMap ∘ₗ φ.lTensor V) ∘ₗ
          (pairEnd V W (a ⊗ₜ x) ∘ₗ (TensorProduct.mk ℂ V W).flip w)) = _
      rw [hM, map_smul]
      simp only [part, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.lsmul_apply,
        LinearMap.smul_apply, map_smul, smul_eq_mul, AlgHom.toLinearMap_apply, weightTrace_eq,
        spaceTrace, LinearMap.comp_apply]
      exact mul_comm _ _
  -- only the imaginary degree of a mode has a trace
  have hmode : ∀ m, F (thetaMode V W Θ m) = φ (part (Θ (imaginaryDegree C m)) w) := fun m => by
    refine (F.toAddMonoidHom.map_finsum_mem'
      (finite_pairEnd_ne_zero (V := V) (W := W) hC hq hΘ m)).trans ?_
    rw [finsum_mem_def, finsum_eq_single _ (imaginaryDegree C m) fun β hβ => ?_,
      Set.indicator_of_mem (show imaginaryDegree C m ∈ {β : Option I → ℕ | β none = m} from rfl)]
    · exact hF _
    by_cases hm : β none = m
    · rw [Set.indicator_of_mem (show β ∈ {β : Option I → ℕ | β none = m} from hm)]
      have hγ : degreeRoot C β ≠ 0 := fun h0 =>
        hβ (hm ▸ eq_imaginaryDegree_of_degreeRoot_eq_zero h0)
      change F (pairEnd V W (Θ β)) = 0
      suffices hpart : part (Θ β) = 0 by rw [hF, hpart, LinearMap.zero_apply, map_zero]
      refine (Submodule.span_le (p := LinearMap.ker part)).2 ?_ (rMatrix_mem_span hΘ β)
      rintro _ ⟨l, l', hl, -, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [part, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply]
      rw [weightTrace_eq, spaceTrace_eq_zero_of_adWeight hC hq htop hγ
        (mem_adWeight_of_mem_raisingSpan (rMatrix_nodePair hΘ)
          (Submodule.subset_span ⟨l, hl, rfl⟩))]
      simp
    · exact Set.indicator_of_notMem (s := {β : Option I → ℕ | β none = m}) hm _
  simpa [hmode, LinearMap.sum_apply, LinearMap.smul_apply] using congrArg F H

/-- A linear relation between the modes on `V ⊗ W` holds between the matrices of the transfer
matrix over the series in `y_i`. -/
theorem sum_smul_transferSeriesMatrix_eq_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ) {V : ModuleCat.{0} (borel C q)}
    (htop : (⨆ ω, Borel.weightSpace C q V ω) = ⊤) (W : TypeOneModule C q) {D : ℕ}
    (b : Basis (Fin D) ℂ W) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (k : ι → ℕ)
    (H : ∑ p ∈ s, c p • thetaMode V W Θ (k p) = 0) :
    ∑ p ∈ s, c p • (loweringSeries C b (twistedTrace C q Θ h V W (k p))) = 0 := by
  ext r d n
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_sum, MvPowerSeries.coeff_smul,
    Matrix.zero_apply, map_zero]
  have h' := congrArg (fun T : End ℂ W => b.repr (T (b d)) r)
    (sum_smul_transferCoefficient_eq_zero hC hq hΘ h htop W s c k H
      fun j => -∑ i, C.cartan j i * (n i : ℤ))
  simpa [coeff_transferSeriesMatrix, LinearMap.sum_apply, Finsupp.finsetSum_apply] using h'

end GarsideBaxter.Transfer
