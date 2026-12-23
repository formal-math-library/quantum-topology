/-
Interior estimates for operators of Dirac type with smooth coefficients on open sets of `ℝ⁴`.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Hardy

/-!
# Interior estimates on open sets of `ℝ⁴`

Let `X j` be smooth fields which are a basis at each point of an open subset `U` of `ℝ⁴`, and let
`γ` be a symbol of Dirac type.  On compact subsets of `U` a function `v` and its derivatives are
bounded by the integral of `v` and the operator `∑ j, γ j (X j v)`.

## Main definitions and results

* `FurtherProofs.PropertyP.Interior.IsFieldFrame X U`: the fields are a basis on `U`.
* `FurtherProofs.PropertyP.Interior.fieldOperator γ X v`: the operator.
* `FurtherProofs.PropertyP.Interior.fieldCoeff γ X`: its coefficients in the standard basis.
* `FurtherProofs.PropertyP.Interior.IsFieldFrame.exists_norm_le`: the bound of `v`.
* `FurtherProofs.PropertyP.Interior.IsFieldFrame.exists_integral_gradSq_le`: the derivatives
  in square mean.
-/

open MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace FurtherProofs.PropertyP.Interior

/-- The fields `X j` are smooth and a basis at each point of the open set `U`. -/
structure IsFieldFrame (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (U : Set (EuclideanSpace ℝ (Fin 4))) : Prop where
  isOpen : IsOpen U
  contDiffOn : ∀ j, ContDiffOn ℝ ∞ (X j) U
  linearIndependent : ∀ x ∈ U, LinearIndependent ℝ fun j => X j x

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin 4 → V →L[ℝ] W}
  {X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  {U : Set (EuclideanSpace ℝ (Fin 4))}

/-- The operator `∑ j, γ j (X j v)`. -/
def fieldOperator (γ : Fin 4 → V →L[ℝ] W)
    (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 4) → V) (x : EuclideanSpace ℝ (Fin 4)) : W :=
  ∑ j, γ j (fderiv ℝ v x (X j x))

/-- The coefficients of the operator in the standard basis, composed with an isometry to
endomorphisms. -/
def fieldCoeff (γ : Fin 4 → V →L[ℝ] W)
    (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (i : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) : V →L[ℝ] V :=
  ∑ j, X j x i • (ContinuousLinearMap.adjoint (γ 0) ∘L γ j)

theorem sum_fieldCoeff_apply (v : EuclideanSpace ℝ (Fin 4) → V) (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ i, fieldCoeff γ X i x (fderiv ℝ v x (EuclideanSpace.single i 1)) =
      ContinuousLinearMap.adjoint (γ 0) (fieldOperator γ X v x) := by
  have h1 : ∀ j, X j x = ∑ i, X j x i • EuclideanSpace.single i (1 : ℝ) := fun j => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (X j x)]
    simp
  simp only [fieldCoeff, fieldOperator, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [h1 j]
  simp only [map_sum, map_smul]

omit [FiniteDimensional ℝ W] in
theorem inner_fieldCoeff_add (hγ : IsDiracSymbol γ) [FiniteDimensional ℝ W] (i k : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) (p q : V) :
    ⟪fieldCoeff γ X i x p, fieldCoeff γ X k x q⟫ + ⟪fieldCoeff γ X k x p, fieldCoeff γ X i x q⟫ =
      2 * (∑ j, X j x i * X j x k) * ⟪p, q⟫ := by
  have hσ : ∀ w w', ⟪ContinuousLinearMap.adjoint (γ 0) w, ContinuousLinearMap.adjoint (γ 0) w'⟫ =
      ⟪w, w'⟫ := fun w w' => by
    rw [ContinuousLinearMap.adjoint_inner_left, hγ.apply_adjoint_apply]
  have h1 : ∀ a b, ⟪fieldCoeff γ X a x p, fieldCoeff γ X b x q⟫ =
      ∑ j, ∑ l, X j x a * X l x b * ⟪γ j p, γ l q⟫ := fun a b => by
    simp only [fieldCoeff, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hσ]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [h1, h1, Finset.sum_comm (f := fun j l => X j x k * X l x i * ⟪γ j p, γ l q⟫),
    ← Finset.sum_add_distrib, mul_right_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
  · have h2 := hγ.inner_add_inner j j p q
    rw [if_pos rfl] at h2
    linear_combination X j x i * X j x k * h2
  · intro l _ hl
    have h2 := hγ.inner_add_inner j l p q
    rw [if_neg hl.symm] at h2
    linear_combination X j x i * X l x k * h2
  · simp

namespace IsFieldFrame

/-- **The interior bound on an open set.** -/
theorem exists_norm_le (hγ : IsDiracSymbol γ) (hX : IsFieldFrame X U)
    {K : Set (EuclideanSpace ℝ (Fin 4))} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ K' : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K' ∧ K' ⊆ U ∧ ∀ B : ℝ≥0, ∃ C : ℝ≥0,
      ∀ v : EuclideanSpace ℝ (Fin 4) → V, ContDiffOn ℝ 1 v U → ∀ f : ℝ≥0,
        (∀ x ∈ K', ‖fieldOperator γ X v x‖ ≤ B * ‖v x‖ + f) →
        ∀ x ∈ K, ‖v x‖ ≤ C * (f + ∫ y in K', ‖v y‖) := by
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hX.isOpen hKU
  obtain ⟨χ, hχ, -, hχU, -, O, hO, hK'O, hχ1⟩ := DiracSystem.exists_cutoff hK' hX.isOpen hK'U
  have hχ' : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have h1 : ∀ j, ContDiff ℝ 1 fun y => χ y • X j y := fun j =>
    DiracSystem.contDiff_smul_of_contDiffOn hX.isOpen hχ' hχU ((hX.contDiffOn j).of_le (by simp))
  obtain ⟨c, Λ, hc, hc1, hb⟩ := exists_isFieldBound h1 hK' fun x hx => by
    simpa only [hχ1 x (hK'O hx), one_smul] using hX.linearIndependent x (hK'U hx)
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open isOpen_interior hKK'
  have hR : 0 < min δ 1 := lt_min hδ one_pos
  have hball : ∀ x ∈ K, ball x (min δ 1) ⊆ K' := fun x hx y hy =>
    interior_subset (hδK (mem_cthickening_of_dist_le y x δ K hx
      ((mem_ball.1 hy).le.trans (min_le_left _ _))))
  refine ⟨K', hK', hK'U, fun B => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hγ.exists_norm_le_integral hc hc1 Λ hR (min_le_right _ _) B.coe_nonneg
  refine ⟨C.toNNReal, fun v hv f hf x hx => ?_⟩
  have hw : ContDiff ℝ 1 fun y => χ y • v y :=
    DiracSystem.contDiff_smul_of_contDiffOn hX.isOpen hχ' hχU hv
  have hev : ∀ y ∈ K', (fun y => χ y • v y) =ᶠ[𝓝 y] v := fun y hy => by
    filter_upwards [hO.mem_nhds (hK'O hy)] with z hz
    rw [hχ1 z hz, one_smul]
  have h2 := hC (fun j y => χ y • X j y) _ x
    ⟨h1, fun j y hy => hb.norm_fderiv_le j y (hball x hx hy),
      fun y hy => hb.le_norm_sum y (hball x hx hy), fun y hy => hb.norm_sum_le y (hball x hx hy)⟩
    hw f f.coe_nonneg (fun y hy => by
      have hy' := hball x hx hy
      simpa only [fieldOperator, (hev y hy').fderiv_eq, hχ1 y (hK'O hy'), one_smul] using
        hf y hy') x
    (mem_closedBall_self (by positivity))
  have hvi : IntegrableOn (fun y => ‖v y‖) K' :=
    (hv.continuousOn.mono hK'U).norm.integrableOn_compact hK'
  have hxK' := hKK' hx
  rw [hχ1 x (hK'O (interior_subset hxK')), one_smul] at h2
  rw [Real.coe_toNNReal C hC0.le]
  refine h2.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hC0.le)
  calc ∫ y in ball x (min δ 1), ‖χ y • v y‖ = ∫ y in ball x (min δ 1), ‖v y‖ :=
        setIntegral_congr_fun measurableSet_ball fun y hy => by
          show ‖χ y • v y‖ = ‖v y‖
          rw [hχ1 y (hK'O (hball x hx hy)), one_smul]
    _ ≤ ∫ y in K', ‖v y‖ := setIntegral_mono_set hvi (ae_of_all _ fun y => norm_nonneg _)
        (hball x hx).eventuallyLE

omit [FiniteDimensional ℝ V] in
theorem sum_inner_pos (hX : IsFieldFrame X U) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ U)
    {p : Fin 4 → V} (hp : p ≠ 0) :
    0 < ∑ i, ∑ k, (∑ j, X j x i * X j x k) * ⟪p i, p k⟫ := by
  have h1 : ∑ i, ∑ k, (∑ j, X j x i * X j x k) * ⟪p i, p k⟫ = ∑ j, ‖∑ i, X j x i • p i‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [real_inner_comm]
      ring
  rw [h1]
  refine (Finset.sum_nonneg fun j _ => sq_nonneg _).lt_of_ne' fun h0 => hp ?_
  have h2 : ∀ j, ∑ i, X j x i • p i = 0 := fun j => by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h0 j (Finset.mem_univ j)
  have hspan : Submodule.span ℝ (range fun j => X j x) = ⊤ :=
    (hX.linearIndependent x hx).span_eq_top_of_card_eq_finrank (by simp)
  refine funext fun i => ext_inner_right ℝ fun w => ?_
  set y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i => ⟪p i, w⟫
  have h3 : ∀ j, ⟪X j x, y⟫ = 0 := fun j => by
    have h4 := congrArg (fun v => ⟪v, w⟫) (h2 j)
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h4
    rw [PiLp.inner_apply, ← h4]
    exact Finset.sum_congr rfl fun i _ => by simp [y, mul_comm]
  have h5 : y = 0 := by
    have h6 : y ∈ (Submodule.span ℝ (range fun j => X j x))ᗮ :=
      (Submodule.mem_orthogonal _ _).2 fun u hu => by
        induction hu using Submodule.span_induction with
        | mem u hu => obtain ⟨j, rfl⟩ := hu; exact h3 j
        | zero => simp
        | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
        | smul a u _ hu => rw [real_inner_smul_left, hu, mul_zero]
    rwa [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h6
  simpa [y] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h5

/-- **The derivatives in square mean**, on a compact subset. -/
theorem exists_integral_gradSq_le (hγ : IsDiracSymbol γ) (hX : IsFieldFrame X U)
    {K : Set (EuclideanSpace ℝ (Fin 4))} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ K' : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K' ∧ K' ⊆ U ∧ ∃ C : ℝ≥0,
      ∀ v : EuclideanSpace ℝ (Fin 4) → V, ContDiffOn ℝ 2 v U →
        ∫ x in K, Local.gradSq v x ≤
          C * ∫ x in K', (‖fieldOperator γ X v x‖ ^ 2 + ‖v x‖ ^ 2) := by
  obtain ⟨χ, hχ, hχc, hχU, hχ01, O, hO, hKO, hχ1⟩ := DiracSystem.exists_cutoff hK hX.isOpen hKU
  obtain ⟨C, hC0, hC⟩ := DiracSystem.exists_sum_integral_sq_le_on (μ := volume) (F := V) hX.isOpen
    hχc hχU (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)) (a := fieldCoeff γ X)
    (fun i => ContDiffOn.sum fun j _ => (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (hX.contDiffOn j)).smul contDiffOn_const)) (g := fun i k x => ∑ j, X j x i * X j x k)
    (fun i k => ContDiffOn.sum fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (hX.contDiffOn j)).mul ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn
      (hX.contDiffOn j))) (fun i k x _ p q => inner_fieldCoeff_add hγ i k x p q)
    fun x hx p hp => hX.sum_inner_pos hx hp
  set K' := tsupport χ
  have hK' : IsCompact K' := hχc
  have hdχ : Continuous fun x => fderiv ℝ χ x := hχ.continuous_fderiv (by simp)
  obtain ⟨c, hc⟩ := hK'.exists_bound_of_continuousOn
    (f := fun x => ∑ j, fderiv ℝ χ x (X j x) • γ j) (continuousOn_finsetSum _ fun j _ =>
      (hdχ.continuousOn.clm_apply ((hX.contDiffOn j).continuousOn.mono hχU)).smul
        continuousOn_const)
  have hc0 : 0 ≤ 2 * c ^ 2 + 2 := by positivity
  refine ⟨K', hK', hχU, C.toNNReal * (2 * c ^ 2 + 2).toNNReal, fun v hv => ?_⟩
  set w : EuclideanSpace ℝ (Fin 4) → V := fun x => χ x • v x
  have hw : ContDiff ℝ 2 w := DiracSystem.contDiff_smul_of_contDiffOn hX.isOpen
    (hχ.of_le (WithTop.coe_le_coe.2 le_top)) hχU hv
  have hws : tsupport w ⊆ K' := closure_mono (Function.support_smul_subset_left _ _)
  have hwK : ∀ x ∈ K, Local.gradSq w x = Local.gradSq v x := fun x hx => by
    have h1 : w =ᶠ[𝓝 x] v := by
      filter_upwards [hO.mem_nhds (hKO hx)] with z hz
      simp only [w, hχ1 z hz, one_smul]
    simp only [Local.gradSq, Local.pd, h1.fderiv_eq]
  have hD : ∀ x ∈ K', ‖fieldOperator γ X w x‖ ^ 2 + ‖w x‖ ^ 2 ≤
      (2 * c ^ 2 + 2) * (‖fieldOperator γ X v x‖ ^ 2 + ‖v x‖ ^ 2) := fun x hx => by
    have h1 : HasFDerivAt w (χ x • fderiv ℝ v x + (fderiv ℝ χ x).smulRight (v x)) x :=
      ((hχ.differentiable (by simp) x).hasFDerivAt).smul
        ((hv.contDiffAt (hX.isOpen.mem_nhds (hχU hx))).differentiableAt (by simp)).hasFDerivAt
    have h2 : fieldOperator γ X w x =
        (∑ j, fderiv ℝ χ x (X j x) • γ j) (v x) + χ x • fieldOperator γ X v x := by
      simp only [fieldOperator, h1.fderiv, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, Finset.sum_add_distrib,
        _root_.sum_apply, Finset.smul_sum]
      rw [add_comm]
    have h3 : |χ x| ≤ 1 := abs_le.2 ⟨by linarith [(hχ01 x).1], (hχ01 x).2⟩
    have h4 : ‖fieldOperator γ X w x‖ ≤ c * ‖v x‖ + ‖fieldOperator γ X v x‖ := by
      rw [h2]
      refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hc x hx) (norm_nonneg _))) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) h3
    have h5 : ‖w x‖ ≤ ‖v x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) h3
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    nlinarith [sq_nonneg (c * ‖v x‖ - ‖fieldOperator γ X v x‖),
      mul_nonneg (sq_nonneg c) (sq_nonneg ‖fieldOperator γ X v x‖)]
  have hcont : ∀ {u : EuclideanSpace ℝ (Fin 4) → V}, ContDiffOn ℝ 2 u U →
      ContinuousOn (fieldOperator γ X u) K' := fun {u} hu =>
    continuousOn_finsetSum _ fun j _ => (γ j).continuous.comp_continuousOn
      (((hu.continuousOn_fderiv_of_isOpen hX.isOpen (by simp)).clm_apply
        (hX.contDiffOn j).continuousOn).mono hχU)
  have hw0 : ∀ x ∉ K', fieldOperator γ X w x = 0 ∧ w x = 0 := fun x hx => by
    have hx' : x ∉ tsupport w := fun h => hx (hws h)
    exact ⟨by simp [fieldOperator, fderiv_of_notMem_tsupport ℝ hx'],
      image_eq_zero_of_notMem_tsupport hx'⟩
  have hi1 : IntegrableOn (fun x => ‖fieldOperator γ X w x‖ ^ 2) K' :=
    ((hcont hw.contDiffOn).norm.pow 2).integrableOn_compact hK'
  have hi2 : IntegrableOn (fun x => ‖w x‖ ^ 2) K' :=
    (hw.continuous.norm.pow 2).continuousOn.integrableOn_compact hK'
  have hi3 : IntegrableOn (fun x => ‖fieldOperator γ X v x‖ ^ 2 + ‖v x‖ ^ 2) K' :=
    (((hcont hv).norm.pow 2).add ((hv.continuousOn.mono hχU).norm.pow 2)).integrableOn_compact hK'
  have hσ : ∀ z, ‖ContinuousLinearMap.adjoint (γ 0) z‖ = ‖z‖ := fun z => by
    rw [← hγ.norm_map 0, hγ.apply_adjoint_apply]
  have h1 := hC w hw hws
  simp only [sum_fieldCoeff_apply, hσ] at h1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K') fun x hx => by
      rw [(hw0 x hx).1, norm_zero, sq, zero_mul],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K') (f := fun x => ‖w x‖ ^ 2)
      fun x hx => by rw [(hw0 x hx).2, norm_zero, sq, zero_mul], ← integral_add hi1 hi2] at h1
  have hw1 : ContDiff ℝ 1 w := hw.of_le one_le_two
  have hgi : Integrable (Local.gradSq w) :=
    (Local.continuous_gradSq hw1).integrable_of_hasCompactSupport
      (Local.hasCompactSupport_gradSq (hK'.of_isClosed_subset (isClosed_tsupport w) hws))
  have hpi : ∀ i, Integrable fun x => ‖Local.pd i w x‖ ^ 2 := fun i =>
    hgi.mono' ((Local.continuous_pd hw1 i).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (f := fun i => ‖Local.pd i w x‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i))
  calc ∫ x in K, Local.gradSq v x = ∫ x in K, Local.gradSq w x :=
        setIntegral_congr_fun hK.measurableSet fun x hx => (hwK x hx).symm
    _ ≤ ∫ x, Local.gradSq w x :=
        setIntegral_le_integral hgi (ae_of_all _ fun x => Local.gradSq_nonneg w x)
    _ = ∑ i, ∫ x, ‖Local.pd i w x‖ ^ 2 := integral_finsetSum _ fun i _ => hpi i
    _ ≤ C * ∫ x in K', (‖fieldOperator γ X w x‖ ^ 2 + ‖w x‖ ^ 2) := h1
    _ ≤ C * ∫ x in K', (2 * c ^ 2 + 2) * (‖fieldOperator γ X v x‖ ^ 2 + ‖v x‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (hi1.fun_add hi2) (hi3.const_mul _)
          hK'.measurableSet hD) hC0
    _ = _ := by
        rw [integral_const_mul, NNReal.coe_mul, Real.coe_toNNReal C hC0, Real.coe_toNNReal _ hc0,
          mul_assoc]

end IsFieldFrame

end FurtherProofs.PropertyP.Interior
