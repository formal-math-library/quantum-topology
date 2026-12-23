/-
The kernel of the deformation operator on a line bundle of constant curvature.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.AdjointBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LineOperator

/-!
# The kernel of the deformation operator on a line bundle

On the product of a round sphere and a flat torus the deformation operator on the one-forms with
values in a line bundle of constant curvature is surjective.  The forms in its kernel have no
components along the sphere and are of one type along the torus.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.HasConstantCurvature.surjective`: the operator is
  surjective.
* `FurtherProofs.InstantonKnot.MetricBundle.HasConstantCurvature.ae_eq_of_mem_ker`: its kernel.
* `FurtherProofs.InstantonKnot.MetricBundle.HasConstantCurvature.norm_le_of_mem_orthogonal`: the
  lower bound on the orthogonal complement of the kernel.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (norm_sq_eq_integral)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {κ c₁ c₂ N : ℝ} {F : MetricBundle T V} {n : V →ₗ[ℝ] V} {J : F.forms.jets}

/-- The forms in the kernel are bounded by their values. -/
theorem norm_le_of_mem_ker (hN : F.forms.IsCurvatureBound N) (hJ : J ∈ F.formDeformation.ker) :
    ‖J‖ ≤ (1 + 16 * N) * ‖F.forms.jetValue J‖ := by
  refine (F.isParallelSymbol_valueSymbol.norm_le_diracOperator isDiracSymbol_valueSymbol hN 0
    J).trans_eq ?_
  rw [show F.forms.diracOperator (valueSymbol V) 0 J = 0 from hJ, norm_zero,
    ContinuousLinearMap.opNorm_zero]
  norm_num

namespace HasConstantCurvature

variable (hF : F.HasConstantCurvature n c₁ c₂) (hT : T.IsSurfaceTimesPlane κ) (h0 : 0 < c₁)
  (h1 : c₁ < κ) (h2 : c₁ ≤ c₂)
include hF hT h0 h1 h2

/-- The adjoint operator is bounded below. -/
private theorem le_norm_formalAdjoint (K : F.values.jets) :
    √c₁ * ‖F.values.jetValue K‖ ≤ ‖F.values.formalAdjoint (valueSymbol V) 0 K‖ := by
  refine jets_induction (isClosed_le (F.values.jetValue.continuous.norm.const_mul _)
    (F.values.formalAdjoint (valueSymbol V) 0).continuous.norm) (fun K u hc hK => ?_) K
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  have e1 : F.values.jetValue K =ᵐ[T.volume] u := hK.fst_ae_eq
  have e2 := hK.coeFn_diracOperator fun i => -ContinuousLinearMap.adjoint (valueSymbol V i)
  have h := hF.integral_le_values hT (h0.trans h1).le h2 hK.isSmooth hc
  rw [mul_pow, Real.sq_sqrt h0.le, norm_sq_eq_integral e1, formalAdjoint, map_zero,
    norm_sq_eq_integral e2]
  simpa using h

/-- **The operator is surjective.** -/
theorem surjective : Function.Surjective F.formDeformation :=
  F.isParallelSymbol_valueSymbol.surjective_of_le isDiracSymbol_valueSymbol (Real.sqrt_pos.2 h0)
    (hF.le_norm_formalAdjoint hT h0 h1 h2)

/-- **The forms in the kernel** have no components on the first plane and one type on the second. -/
theorem ae_eq_of_mem_ker (hJ : J ∈ F.formDeformation.ker) :
    ∀ᵐ x ∂T.volume, F.forms.jetValue J x 0 = 0 ∧ F.forms.jetValue J x 1 = 0 ∧
      F.forms.jetValue J x 3 = n (F.forms.jetValue J x 2) := by
  have h3 : 0 < κ - c₁ := sub_pos.2 h1
  have h4 : 0 < c₁ + c₂ := add_pos h0 (h0.trans_le h2)
  let L : (PiLp 2 fun _ : Fin 4 => V) →ₗ[ℝ] PiLp 2 fun _ : Fin 3 => V :=
    { toFun := fun p => WithLp.toLp 2
        ![√(κ - c₁) • p 0, √(κ - c₁) • p 1, √(c₁ + c₂) • (p 2 + n (p 3))]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp
        abel
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> simp [smul_comm c] }
  have hL (p : PiLp 2 fun _ : Fin 4 => V) : ‖L p‖ ^ 2 =
      (κ - c₁) * (‖p 0‖ ^ 2 + ‖p 1‖ ^ 2) + (c₁ + c₂) * ‖p 2 + n (p 3)‖ ^ 2 := by
    have h (c : ℝ) (hc : 0 < c) (v : V) : ‖√c • v‖ ^ 2 = c * ‖v‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc.le]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, mul_add, ← h _ h3, ← h _ h3, ← h _ h4]
    rfl
  have h5 (K : F.forms.jets) : L.toContinuousLinearMap.compLpL 2 T.volume (F.forms.jetValue K)
      =ᵐ[T.volume] fun x => L (F.forms.jetValue K x) := L.toContinuousLinearMap.coeFn_compLpL _
  have h6 : ‖(L.toContinuousLinearMap.compLpL 2 T.volume ∘L F.forms.jetValue) J‖ ≤
      ‖F.formDeformation J‖ := by
    refine jets_induction (isClosed_le (ContinuousLinearMap.continuous _).norm
      F.formDeformation.continuous.norm) (fun K u hc hK => ?_) J
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have e1 : F.forms.jetValue K =ᵐ[T.volume] u := hK.fst_ae_eq
    rw [ContinuousLinearMap.comp_apply, formDeformation,
      norm_sq_eq_integral ((h5 K).trans (e1.fun_comp L)),
      norm_sq_eq_integral (hK.coeFn_diracOperator _)]
    simpa only [Function.comp_apply, hL] using hF.integral_le_forms hT h4.le hK.isSmooth hc
  rw [show F.formDeformation J = 0 from hJ, norm_zero, norm_le_zero_iff,
    ContinuousLinearMap.comp_apply] at h6
  have h7 := h5 J
  rw [h6] at h7
  filter_upwards [h7.symm.trans (Lp.coeFn_zero _ _ _)] with x hx
  have h8 (i : Fin 3) := congrArg (fun p : PiLp 2 fun _ : Fin 3 => V => p i) hx
  refine ⟨(smul_eq_zero.1 (h8 0)).resolve_left (Real.sqrt_pos.2 h3).ne',
    (smul_eq_zero.1 (h8 1)).resolve_left (Real.sqrt_pos.2 h3).ne', ?_⟩
  have h9 := congrArg n ((smul_eq_zero.1 (h8 2)).resolve_left (Real.sqrt_pos.2 h4).ne')
  rw [map_add, hF.apply_apply, map_zero] at h9
  exact (eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h9)).symm

/-- The dimension of the kernel is the index. -/
theorem finrank_ker : (finrank ℝ F.formDeformation.ker : ℤ) = F.formDeformation.toLinearMap.index :=
  F.isParallelSymbol_valueSymbol.finrank_ker_of_le isDiracSymbol_valueSymbol (Real.sqrt_pos.2 h0)
    (hF.le_norm_formalAdjoint hT h0 h1 h2)

/-- **The lower bound** on the orthogonal complement of the kernel. -/
theorem norm_le_of_mem_orthogonal (hN : F.forms.IsCurvatureBound N)
    (hJ : J ∈ F.formDeformation.kerᗮ) :
    ‖J‖ ≤ (1 + (1 + 16 * N) / √c₁) * ‖F.formDeformation J‖ := by
  refine (F.isParallelSymbol_valueSymbol.norm_le_of_mem_orthogonal isDiracSymbol_valueSymbol
    (Real.sqrt_pos.2 h0) (hF.le_norm_formalAdjoint hT h0 h1 h2) hN hJ).trans_eq ?_
  rw [ContinuousLinearMap.opNorm_zero, formDeformation]
  norm_num

end HasConstantCurvature

end FurtherProofs.InstantonKnot.MetricBundle
