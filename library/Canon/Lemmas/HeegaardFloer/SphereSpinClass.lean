/-
The height field of the three-sphere gives a Spin^c class to the diagram of genus zero.
-/
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.EulerStructure.SphereField
import Canon.Lemmas.HeegaardFloer.HemisphereField
import Canon.Lemmas.Manifold.QuaternionFrame
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic

/-!
# The `Spin^c` class of the diagram of genus zero of the three-sphere

The field `-e₁ + x₁ x` is compatible with the hemispheres `0 ≤ x₁` and `x₁ ≤ 0`, its trajectory
through `-1` is half of a great circle in the ball `x₀ ≤ 1/2`, and every field of the sphere with
continuous coefficients without common zero in the quaternion frame has the class of the point
`-1` and the empty tuple.
-/

namespace HeegaardFloer

namespace SpinClassSanity

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Metric Manifold

/-- The sum of the squares of the coordinates is one. -/
theorem sum_sq (q : S3) : (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
    (q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
    (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 :=
  sum_sq_of_mem_sphere_fin_four q

/-- Seen in `ℝ⁴` the gradient is `-e₁ + x₁ x`. -/
theorem mvfderiv_coe_gradientField (q : S3) :
    mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) q (gradientField q) =
      ambientField q := by
  rw [gradientField, mvfderiv_coe_quatFrame]
  have h := sum_sq q
  ext i
  fin_cases i <;>
    simp [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three,
      ambientField] <;> linarith

/-- The ambient field is smooth. -/
theorem contDiff_ambientField : ContDiff ℝ ∞ ambientField := by
  unfold ambientField
  fun_prop

/-- The chart of the sphere at `p`, as a function on `ℝ⁴`. -/
noncomputable def chartFun (p : S3) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
      (ne_zero_of_mem_unit_sphere (-p))).repr
    (stereoToFun ((-p : S3) : EuclideanSpace ℝ (Fin 4)) x)

/-- The chart at `p` is the restriction of `chartFun p`. -/
theorem chartAt_eq (p q : S3) :
    chartAt (EuclideanSpace ℝ (Fin 3)) p q = chartFun p q :=
  rfl

/-- Where the chart at `p` is defined the point is not `-p`, so the denominator is not zero. -/
theorem inner_neg_ne_one {p q : S3} (hq : q ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).source) :
    ⟪((-p : S3) : EuclideanSpace ℝ (Fin 4)), (q : EuclideanSpace ℝ (Fin 4))⟫_ℝ ≠ 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h1 : (chartAt (EuclideanSpace ℝ (Fin 3)) p).source = {-p}ᶜ := stereographic'_source (-p)
  rw [h1] at hq
  intro h
  rw [inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)] at h
  exact hq (Subtype.ext h).symm

/-- The chart is smooth about its points. -/
theorem contDiffAt_chartFun {p q : S3}
    (hq : q ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).source) :
    ContDiffAt ℝ ∞ (chartFun p) (q : EuclideanSpace ℝ (Fin 4)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
    (ne_zero_of_mem_unit_sphere (-p))).repr.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      contDiffOn_stereoToFun).contDiffAt ?_
  exact (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds (inner_neg_ne_one hq)

/-- The differential of the chart at `p` on the gradient. -/
theorem mfderiv_chartAt_gradientField {p q : S3}
    (hq : q ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).source) :
    (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡 3) (𝓡 3) (chartAt (EuclideanSpace ℝ (Fin 3)) p) q (gradientField q)) =
      fderiv ℝ (chartFun p) q (ambientField q) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hd : DifferentiableAt ℝ (chartFun p) (q : EuclideanSpace ℝ (Fin 4)) :=
    (contDiffAt_chartFun hq).differentiableAt (by simp)
  have he : (chartAt (EuclideanSpace ℝ (Fin 3)) p : S3 → _) = chartFun p ∘ Subtype.val := rfl
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) q :=
    (contMDiff_coe_sphere q).mdifferentiableAt one_ne_zero
  rw [he, mfderiv_comp q hd.mdifferentiableAt hι, mfderiv_eq_fderiv]
  exact congrArg (fderiv ℝ (chartFun p) q) (mvfderiv_coe_gradientField q)

/-- The gradient is a smooth field. -/
theorem contMDiff_gradientField :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, gradientField q⟩ : TangentBundle (𝓡 3) S3)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have hc : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) =>
      fderiv ℝ (chartFun p) x (ambientField x)) (p : EuclideanSpace ℝ (Fin 4)) :=
    ((contDiffAt_chartFun (mem_chart_source _ p)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_ambientField.contDiffAt
  refine (hc.contMDiffAt.comp p (contMDiff_coe_sphere p)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 3)) p).open_source.mem_nhds
    (mem_chart_source _ p)] with q hq
  have h1 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 3) hq
  have hb : q ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p).baseSet := hq
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb, h1]
  exact mfderiv_chartAt_gradientField hq

/-- In the chart at a pole `±e₁` the gradient is the linear field `± u`. -/
theorem hasStandardZero_pole {r : ℝ} (hr : r = 1 ∨ r = -1) (k : ℕ)
    (hk : ∀ i : Fin 3, (if (i : ℕ) < k then (-1 : ℝ) else 1) = r) :
    IsGeneratorSpinClass.HasStandardZero gradientField
      (pole 1 r (by rcases hr with rfl | rfl <;> simp)) k := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hr2 : r * r = 1 := by rcases hr with rfl | rfl <;> norm_num
  set p : S3 := pole 1 r (by rcases hr with rfl | rfl <;> simp) with hp
  refine ⟨chartAt _ p, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, ?_,
    fun q hq => ?_⟩
  · show stereographic' 3 (-p) p = 0
    show (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
      (ne_zero_of_mem_unit_sphere (-p))).repr
        (stereographic (norm_eq_of_mem_sphere (-p)) p) = 0
    rw [stereographic_neg_apply, map_zero]
  · rw [mfderiv_chartAt_gradientField hq, chartAt_eq]
    have hne := inner_neg_ne_one hq
    have hcoe : ((-p : S3) : EuclideanSpace ℝ (Fin 4)) = -EuclideanSpace.single 1 r := rfl
    unfold chartFun
    set v := ((-p : S3) : EuclideanSpace ℝ (Fin 4)) with hv
    set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
      (show v ≠ 0 from ne_zero_of_mem_unit_sphere (-p))).repr
    set P := (ℝ ∙ v)ᗮ.orthogonalProjectionOnto
    have hden : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => 2 / (1 - innerSL ℝ v x))
        ((2 / (1 - innerSL ℝ v (q : EuclideanSpace ℝ (Fin 4))) ^ 2) • innerSL ℝ v)
        (q : EuclideanSpace ℝ (Fin 4)) := by
      have h0 : (1 : ℝ) - innerSL ℝ v (q : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
        sub_ne_zero.2 (Ne.symm hne)
      have h1 : HasFDerivAt (fun x => (1 : ℝ) - innerSL ℝ v x) (-(innerSL ℝ v))
          (q : EuclideanSpace ℝ (Fin 4)) := (innerSL ℝ v).hasFDerivAt.const_sub 1
      have h2 := ((hasDerivAt_inv h0).comp_hasFDerivAt (q : EuclideanSpace ℝ (Fin 4))
        h1).const_smul (2 : ℝ)
      refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      · ext x
        simp
        ring
      · simp [div_eq_mul_inv]
    have hall := U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
      (q : EuclideanSpace ℝ (Fin 4)) (hden.fun_smul P.hasFDerivAt)
    have hfun : (fun x => U (stereoToFun v x)) =
        (U.toContinuousLinearEquiv.toContinuousLinearMap : _ → _) ∘
          fun x => (2 / (1 - innerSL ℝ v x)) • P x := rfl
    rw [hfun, hall.fderiv]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin 4), innerSL ℝ v x = -(r * x 1) := fun x => by
      rw [hcoe, innerSL_apply_apply, inner_neg_left, EuclideanSpace.inner_single_left]
      simp
    have hPe : P (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
      refine Submodule.orthogonalProjectionOnto_eq_zero_iff.2 ?_
      rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton]
      refine ⟨-r, ?_⟩
      rw [hcoe]
      ext i
      fin_cases i <;> simp [hr2]
    have hPV : P (ambientField q) = (q : EuclideanSpace ℝ (Fin 4)) 1 • P q := by
      rw [ambientField, map_sub, map_smul, hPe, sub_zero]
    have hval : (2 / (1 - innerSL ℝ v (q : EuclideanSpace ℝ (Fin 4)))) *
          (q : EuclideanSpace ℝ (Fin 4)) 1 +
        2 / (1 - innerSL ℝ v (q : EuclideanSpace ℝ (Fin 4))) ^ 2 * innerSL ℝ v (ambientField q) =
        r * (2 / (1 - innerSL ℝ v (q : EuclideanSpace ℝ (Fin 4)))) := by
      have h0 : (1 : ℝ) - innerSL ℝ v (q : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
        sub_ne_zero.2 (Ne.symm hne)
      have hVone : ambientField (q : EuclideanSpace ℝ (Fin 4)) 1 =
          (q : EuclideanSpace ℝ (Fin 4)) 1 * (q : EuclideanSpace ℝ (Fin 4)) 1 - 1 := by
        simp [ambientField]
      rw [hinner, hinner, hVone] at *
      field_simp
      linear_combination (-(q : EuclideanSpace ℝ (Fin 4)) 1) * hr2
    have hlin : (2 / (1 - innerSL ℝ v (q : EuclideanSpace ℝ (Fin 4)))) • P (ambientField q) +
        ((2 / (1 - innerSL ℝ v (q : EuclideanSpace ℝ (Fin 4))) ^ 2) •
          innerSL ℝ v (ambientField q)) • P q =
        r • (2 / (1 - innerSL ℝ v (q : EuclideanSpace ℝ (Fin 4)))) • P q := by
      rw [hPV, smul_smul, smul_eq_mul, ← add_smul, hval, smul_smul]
    calc _ = U ((2 / (1 - innerSL ℝ v (q : EuclideanSpace ℝ (Fin 4)))) • P (ambientField q) +
          ((2 / (1 - innerSL ℝ v (q : EuclideanSpace ℝ (Fin 4))) ^ 2) •
            innerSL ℝ v (ambientField q)) • P q) := rfl
      _ = r • U ((2 / (1 - innerSL ℝ v (q : EuclideanSpace ℝ (Fin 4)))) • P q) := by
          rw [hlin, U.map_smul]
      _ = _ := by
          ext i
          rw [PiLp.smul_apply, smul_eq_mul, ← hk i]
          rfl

/-- The hemispheres meet in the equator and the gradient is compatible with them. -/
theorem gradientField_isCompatible (α β : Fin 0 → Circle → S3) :
    IsGeneratorSpinClass.IsCompatibleField upperHemisphere lowerHemisphere α β gradientField := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine ⟨contMDiff_gradientField, north, south, Fin.elim0, Fin.elim0,
    fun q => -(q : EuclideanSpace ℝ (Fin 4)) 1, 0, ?_, ?_, fun i => i.elim0, fun i => i.elim0,
    by simp, by simp, fun q => ?_, ⟨?_, fun i => i.elim0, fun i => i.elim0, ?_⟩, ?_, fun q hq => ?_,
    ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩, fun i => i.elim0, fun i => i.elim0⟩
  · intro q hq
    simp only [range_eq_empty, insert_empty_eq, mem_singleton_iff] at hq
    subst hq
    exact ⟨by simp [upperHemisphere, north, pole], by simp [lowerHemisphere, north, pole]⟩
  · intro q hq
    simp only [range_eq_empty, insert_empty_eq, mem_singleton_iff] at hq
    subst hq
    exact ⟨by simp [lowerHemisphere, south, pole], by simp [upperHemisphere, south, pole]⟩
  · simp only [range_eq_empty, insert_empty_eq, mem_union, mem_singleton_iff]
    have h := sum_sq q
    constructor
    · intro h0
      have hc : (!₂[-(q : EuclideanSpace ℝ (Fin 4)) 0, (q : EuclideanSpace ℝ (Fin 4)) 3,
          -(q : EuclideanSpace ℝ (Fin 4)) 2] : EuclideanSpace ℝ (Fin 3)) = 0 :=
        (quatFrame q).map_eq_zero_iff.1 h0
      have e0 : (q : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hc
      have e3 : (q : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hc
      have e2 : (q : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hc
      have e1 : (q : EuclideanSpace ℝ (Fin 4)) 1 = 1 ∨ (q : EuclideanSpace ℝ (Fin 4)) 1 = -1 :=
        sq_eq_one_iff.1 (by rw [e0, e2, e3] at h; linarith)
      rcases e1 with e1 | e1
      · left; apply Subtype.ext; ext i; fin_cases i <;> simp [north, pole, e0, e1, e2, e3]
      · right; apply Subtype.ext; ext i; fin_cases i <;> simp [south, pole, e0, e1, e2, e3]
    · rintro (rfl | rfl) <;> refine (quatFrame _).map_eq_zero_iff.2 ?_ <;>
        ext i <;> fin_cases i <;> simp [north, south, pole]
  · exact hasStandardZero_pole (Or.inl rfl) 0 fun i => by simp
  · exact hasStandardZero_pole (Or.inr rfl) 3 fun i => by simp [i.is_lt]
  · exact ((EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.neg
      ).contMDiff.comp contMDiff_coe_sphere
  · have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q : S3 => -(q : EuclideanSpace ℝ (Fin 4)) 1) q
        (gradientField q) = -(ambientField q 1) := by
      have he : (fun q : S3 => -(q : EuclideanSpace ℝ (Fin 4)) 1) =
          (-(EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) ∘
            Subtype.val := rfl
      rw [he, mfderiv_comp q (ContinuousLinearMap.differentiableAt _).mdifferentiableAt
        ((contMDiff_coe_sphere q).mdifferentiableAt one_ne_zero), mfderiv_eq_fderiv,
        ContinuousLinearMap.fderiv]
      exact congrArg (-(EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
        (mvfderiv_coe_gradientField q)
    refine hd.symm ▸ ?_
    have h := sum_sq q
    have hone : ¬ ((q : EuclideanSpace ℝ (Fin 4)) 1 * (q : EuclideanSpace ℝ (Fin 4)) 1 = 1) := by
      intro e
      have : (q : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (q : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
          (q : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg ((q : EuclideanSpace ℝ (Fin 4)) 0),
          sq_nonneg ((q : EuclideanSpace ℝ (Fin 4)) 2), sq_nonneg ((q : EuclideanSpace ℝ (Fin 4)) 3)]
      refine hq ((quatFrame q).map_eq_zero_iff.2 ?_)
      ext i
      fin_cases i <;> simp [this]
    have : ambientField (q : EuclideanSpace ℝ (Fin 4)) 1 =
        (q : EuclideanSpace ℝ (Fin 4)) 1 * (q : EuclideanSpace ℝ (Fin 4)) 1 - 1 := by
      simp [ambientField]
    rw [this]
    have hlt : (q : EuclideanSpace ℝ (Fin 4)) 1 * (q : EuclideanSpace ℝ (Fin 4)) 1 ≤ 1 := by
      nlinarith [sq_nonneg ((q : EuclideanSpace ℝ (Fin 4)) 0),
        sq_nonneg ((q : EuclideanSpace ℝ (Fin 4)) 2), sq_nonneg ((q : EuclideanSpace ℝ (Fin 4)) 3)]
    linarith [lt_of_le_of_ne hlt hone]
  · have h1 : 0 ≤ (q : EuclideanSpace ℝ (Fin 4)) 1 := hq.1
    have h2 : (q : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0 := hq.2
    linarith
  · have h1 : ¬ (q : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0 := hq.2
    linarith [not_le.1 h1]
  · have h1 : ¬ 0 ≤ (q : EuclideanSpace ℝ (Fin 4)) 1 := hq.2
    linarith [not_le.1 h1]

/-- The half great circle from `e₁` through `-1` to `-e₁`. -/
noncomputable def trajectory (t : ℝ) : S3 :=
  ⟨!₂[-(Real.cosh t)⁻¹, -Real.tanh t, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_four, Real.tanh_eq_sinh_div_cosh]
    field_simp
    linarith [Real.cosh_sq t]⟩

/-- The half great circle is a trajectory of the gradient. -/
theorem isMIntegralCurve_trajectory : IsMIntegralCurve trajectory gradientField := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  intro t
  have hsm : ContDiff ℝ ∞ fun t : ℝ =>
      (!₂[-(Real.cosh t)⁻¹, -Real.tanh t, 0, 0] : EuclideanSpace ℝ (Fin 4)) := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i
    · simpa using (ContDiff.inv Real.contDiff_cosh fun x => (Real.cosh_pos x).ne').neg
    · simpa [Real.tanh_eq_sinh_div_cosh] using
        (ContDiff.div Real.contDiff_sinh Real.contDiff_cosh fun x => (Real.cosh_pos x).ne').neg
    · exact contDiff_const
    · exact contDiff_const
  have hcm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ trajectory :=
    hsm.contMDiff.codRestrict_sphere fun t => (trajectory t).2
  have hh := (hcm t).mdifferentiableAt (by simp)
  refine hh.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  refine injective_mvfderiv_coe_sphere_three (trajectory t) ?_
  refine Eq.trans ?_ ((mvfderiv_coe_gradientField (trajectory t)).symm.trans
    (congrArg (mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (trajectory t))
      (one_smul ℝ (gradientField (trajectory t))).symm))
  have hcomp := mfderiv_comp t ((contMDiff_coe_sphere (trajectory t)).mdifferentiableAt
    one_ne_zero) hh
  have hd : HasDerivAt (fun t : ℝ =>
      (!₂[-(Real.cosh t)⁻¹, -Real.tanh t, 0, 0] : EuclideanSpace ℝ (Fin 4)))
      (ambientField (trajectory t : EuclideanSpace ℝ (Fin 4))) t := by
    suffices h : HasDerivAt (fun t : ℝ => (![-(Real.cosh t)⁻¹, -Real.tanh t, 0, 0] : Fin 4 → ℝ))
        (WithLp.ofLp (ambientField (trajectory t : EuclideanSpace ℝ (Fin 4)))) t from
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivAt t h
    rw [hasDerivAt_pi]
    intro i
    have hc := (Real.cosh_pos t).ne'
    fin_cases i
    · convert! ((Real.hasDerivAt_cosh t).inv hc).neg using 1
      simp [ambientField, trajectory, Real.tanh_eq_sinh_div_cosh]
      field_simp
    · convert! ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc).neg using 1
      · funext x; simp [Real.tanh_eq_sinh_div_cosh]
      · simp [ambientField, trajectory, Real.tanh_eq_sinh_div_cosh]
        field_simp
        linarith [Real.cosh_sq t]
    · simpa [ambientField, trajectory] using hasDerivAt_const t (0 : ℝ)
    · simpa [ambientField, trajectory] using hasDerivAt_const t (0 : ℝ)
  rw [← hd.deriv]
  have h2 := congrArg (fun L => L (1 : ℝ)) hcomp
  rw [mfderiv_eq_fderiv] at h2
  exact h2.symm

/-- The closed ball `x₀ ≤ 1/2` about the trajectory. -/
def ball : Set S3 :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 1 / 2}

/-- In the chart at the basepoint the closed ball is the ball of radius `√12`. -/
theorem isChartBall_ball : IsGeneratorSpinClass.IsChartBall ball := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) basepoint
  have hnorm : ∀ q ∈ e.source, ‖e q‖ ^ 2 * (1 - (q : EuclideanSpace ℝ (Fin 4)) 0) =
      4 * (1 + (q : EuclideanSpace ℝ (Fin 4)) 0) := by
    intro q hq
    have hne := inner_neg_ne_one hq
    rw [chartAt_eq, chartFun, LinearIsometryEquiv.norm_map, stereoToFun_apply, norm_smul, mul_pow]
    set v := ((-basepoint : S3) : EuclideanSpace ℝ (Fin 4)) with hv
    have hv' : v = EuclideanSpace.single 0 1 := by
      ext i
      fin_cases i <;> simp [hv, basepoint, pole]
    have hi : innerSL ℝ v (q : EuclideanSpace ℝ (Fin 4)) = (q : EuclideanSpace ℝ (Fin 4)) 0 := by
      rw [innerSL_apply_apply, hv', EuclideanSpace.inner_single_left]; simp
    have hP : ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto (q : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
        1 - (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 := by
      have h1 := Submodule.norm_sq_eq_add_norm_sq_projection (q : EuclideanSpace ℝ (Fin 4))
        (ℝ ∙ v)
      have h2 : ‖(ℝ ∙ v).orthogonalProjectionOnto (q : EuclideanSpace ℝ (Fin 4))‖ =
          |(q : EuclideanSpace ℝ (Fin 4)) 0| := by
        rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply,
          Submodule.starProjection_singleton, norm_smul, norm_eq_of_mem_sphere (-basepoint)]
        rw [← innerSL_apply_apply (𝕜 := ℝ), hi]
        simp
      rw [h2, sq_abs, norm_eq_of_mem_sphere q] at h1
      linarith
    rw [hP, hi, Real.norm_eq_abs, sq_abs]
    have : (1 : ℝ) - (q : EuclideanSpace ℝ (Fin 4)) 0 ≠ 0 := by
      rw [← hi]; exact sub_ne_zero.2 (Ne.symm hne)
    field_simp
    ring
  refine ⟨e, IsManifold.chart_mem_maximalAtlas basepoint, 0, √12, by positivity, ?_, ?_⟩
  · show _ ⊆ (stereographic' 3 (-basepoint)).target
    rw [stereographic'_target]
    exact subset_univ _
  · ext q
    constructor
    · intro hq
      have hq' : q ∈ e.source := by
        show q ∈ (stereographic' 3 (-basepoint)).source
        rw [stereographic'_source]
        intro h
        have : (q : EuclideanSpace ℝ (Fin 4)) 0 ≤ 1 / 2 := hq
        rw [mem_singleton_iff.1 h] at this
        simp [basepoint, pole] at this
        norm_num at this
      refine ⟨e q, mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_), e.left_inv hq'⟩
      have h := hnorm q hq'
      have hle : (q : EuclideanSpace ℝ (Fin 4)) 0 ≤ 1 / 2 := hq
      nlinarith [sq_nonneg ‖e q‖]
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ e.target := by
        show y ∈ (stereographic' 3 (-basepoint)).target
        rw [stereographic'_target]; exact mem_univ y
      have h := hnorm _ (e.map_target hy')
      rw [e.right_inv hy'] at h
      have h12 : ‖y‖ ^ 2 ≤ 12 := by
        have := pow_le_pow_left₀ (norm_nonneg y) (mem_closedBall_zero_iff.1 hy) 2
        rwa [Real.sq_sqrt (by norm_num)] at this
      have h1 : (e.symm y : EuclideanSpace ℝ (Fin 4)) 0 ≤ 1 := by
        nlinarith [sum_sq (e.symm y), sq_nonneg ((e.symm y : EuclideanSpace ℝ (Fin 4)) 1),
          sq_nonneg ((e.symm y : EuclideanSpace ℝ (Fin 4)) 2),
          sq_nonneg ((e.symm y : EuclideanSpace ℝ (Fin 4)) 3)]
      show (e.symm y : EuclideanSpace ℝ (Fin 4)) 0 ≤ 1 / 2
      nlinarith [mul_le_mul_of_nonneg_right h12 (sub_nonneg.2 h1)]

/-- Example: every field of the sphere with continuous coefficients without common zero in the
quaternion frame gives the class `s_z` of the diagram of genus zero. -/
theorem sphere_isGeneratorSpinClass (α β : Fin 0 → Circle → S3) (x : Fin 0 → S3)
    {c : S3 → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c) (hc0 : ∀ q, c q ≠ 0)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun q => quatFrame q (c q)) :
    IsGeneratorSpinClass upperHemisphere lowerHemisphere α β basepoint x
      (Manifold.VectorFieldClass.mk (fun q => quatFrame q (c q)) hu) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let cv : S3 → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[-max ((q : EuclideanSpace ℝ (Fin 4)) 0) (1 / 2), (q : EuclideanSpace ℝ (Fin 4)) 3,
      -(q : EuclideanSpace ℝ (Fin 4)) 2]
  have hcv : Continuous cv := by fun_prop
  have hcv0 : ∀ q, cv q ≠ 0 := fun q h => by
    have h0 : -max ((q : EuclideanSpace ℝ (Fin 4)) 0) (1 / 2) = 0 := by
      simpa [cv] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have := le_max_right ((q : EuclideanSpace ℝ (Fin 4)) 0) (1 / 2)
    linarith
  have hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun q => quatFrame q (cv q) := by
    refine ⟨continuous_quatFrame.comp (continuous_id.prodMk hcv),
      fun q h => hcv0 q ((quatFrame q).map_eq_zero_iff.1 h), fun q hq => ?_⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact absurd hq (notMem_empty q)
  have hsub : closure (range trajectory) ⊆ interior ball := by
    refine (closure_minimal (t := {q : S3 | (q : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0}) ?_
      (isClosed_le (by fun_prop) continuous_const)).trans ?_
    · rintro _ ⟨t, rfl⟩
      show -(Real.cosh t)⁻¹ ≤ 0
      have := Real.cosh_pos t
      linarith [inv_pos.2 this]
    · refine Set.Subset.trans (fun q hq => ?_) (interior_maximal (s := ball)
        (t := {q : S3 | (q : EuclideanSpace ℝ (Fin 4)) 0 < 1 / 2}) (fun q hq => show (q : EuclideanSpace ℝ (Fin 4)) 0 ≤ 1 / 2 from le_of_lt hq)
        (isOpen_lt (by fun_prop) continuous_const))
      exact lt_of_le_of_lt (show (q : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0 from hq)
        (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨gradientField, gradientField_isCompatible α β, ball, Fin.elim0, trajectory,
    Fin.elim0, isChartBall_ball, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
    ⟨isMIntegralCurve_trajectory, ?_, hsub⟩, fun k => k.elim0, _, hv, fun q hq => ?_, ?_⟩
  · apply Subtype.ext
    ext i
    fin_cases i <;> simp [trajectory, basepoint, pole]
  · have hq' : ¬ (q : EuclideanSpace ℝ (Fin 4)) 0 ≤ 1 / 2 := fun h => hq (Or.inl h)
    show quatFrame q (cv q) = gradientField q
    simp only [cv, gradientField, max_eq_left (le_of_lt (not_le.1 hq'))]
  · refine Quotient.sound fun q => ?_
    obtain ⟨F, hF, hne, hends⟩ :=
      SmoothEulerStructure.exists_homotopy_quatFrame hcv hc hcv0 hc0 q
    refine ⟨F, hF.mono (prod_mono (subset_univ _) fun y hy => hy.2),
      fun t _ y hy => ⟨hne t y hy.2, fun hb => ?_⟩, fun y hy => hends y hy.2⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty y)

end SpinClassSanity

end HeegaardFloer
