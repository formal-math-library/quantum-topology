/-
Derivatives of sections in a gauge and a chart.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Derivatives in a chart

In a gauge and a chart a section of a metric bundle is a function on an open subset of a vector
space.  Its partial derivatives are combinations of its derivatives along the frame of the gauge.
So on compact sets they are bounded by the covariant derivatives of the section, order by order.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.chartDomain`: the part of a chart over which a gauge is
  defined.
* `FurtherProofs.InstantonKnot.MetricFrame.coframe`: coordinates along the frame of a gauge.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.fderiv_eq_sum_coframe`: derivatives in a chart.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_enorm_iteratedFDeriv_read_le`: the bounds.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Derivatives of images** under a smooth field of linear maps: on compact sets a bound of the
derivatives of a function up to an order is one of those of its image, up to a constant. -/
theorem exists_enorm_iteratedFDeriv_field_le {E V W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {U : Set E} (hU : IsOpen U) {Φ : E → V →L[ℝ] W} (hΦ : ContDiffOn ℝ ∞ Φ U)
    {K : Set E} (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ u : E → V, ContDiffOn ℝ ∞ u U → ∀ x ∈ K, ∀ B : ℝ≥0∞,
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i u x‖ₑ ≤ B) → ∀ i ≤ m,
        ‖iteratedFDeriv ℝ i (fun y => Φ y (u y)) x‖ₑ ≤ C * B := by
  have h1 (i : ℕ) : ∃ C, ∀ x ∈ K, ‖iteratedFDeriv ℝ i Φ x‖ ≤ C :=
    hK.exists_bound_of_continuousOn fun x hx =>
      ((hΦ.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt_iteratedFDeriv
        (mod_cast ENat.natCast_lt_top i)).continuousAt.continuousWithinAt
  choose C hC using h1
  refine ⟨∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1), i.choose j * (C j).toNNReal,
    fun u hu x hx B hB i hi => ?_⟩
  have h2 := norm_iteratedFDerivWithin_clm_apply hΦ hu hU.uniqueDiffOn (hKU hx) (n := i)
    (mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hU (hKU hx)] at h2
  refine (enorm_le_iff_norm_le.2 (h2.trans (Real.norm_of_nonneg (by positivity)).ge)).trans
    ((enorm_sum_le _ _).trans ?_)
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ((∑ j ∈ Finset.range (i + 1),
    i.choose j * (C j).toNNReal : ℝ≥0) : ℝ≥0∞) * B) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [enorm_mul, enorm_mul, enorm_norm, enorm_norm, ENNReal.coe_mul, ENNReal.coe_natCast]
  refine mul_le_mul' (mul_le_mul' (by simp) ?_) (hB _ ((Nat.sub_le i j).trans hi))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC j x hx)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {k : T.Index} {c x : M}
  {y : E}

omit [FiniteDimensional ℝ E] in
/-- A function which is smooth at a point is so in a chart. -/
theorem contDiffAt_comp_chart [I.Boundaryless] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V} (hy : y ∈ (extChartAt I c).target)
    (hf : ContMDiffAt I 𝓘(ℝ, V) ∞ f ((extChartAt I c).symm y)) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt I c).symm) y :=
  contMDiffAt_iff_contDiffAt.1 (hf.comp y ((contMDiffOn_extChartAt_symm c).contMDiffAt
    ((isOpen_extChartAt_target c).mem_nhds hy)))

namespace MetricFrame

/-- The part of the chart at `c` over which a gauge is defined. -/
def chartDomain (T : MetricFrame I M n) (k : T.Index) (c : M) : Set E :=
  (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' T.source k

/-- The coordinates of a vector, in the chart at `c`, along the frame of a gauge. -/
def coframe (T : MetricFrame I M n) (k : T.Index) (c : M) (y : E) : E →L[ℝ] Fin n → ℝ :=
  (∑ i, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
    (chartVectorField (T.gauge k i) c y)).inverse

variable [I.Boundaryless]

omit [FiniteDimensional ℝ E] in
theorem isOpen_chartDomain (T : MetricFrame I M n) (k : T.Index) (c : M) :
    IsOpen (T.chartDomain k c) :=
  (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c)
    (T.isOpen_source k)

omit [FiniteDimensional ℝ E] in
theorem isOpen_chartDomain_inter (T : MetricFrame I M n) (k : T.Index) (c : M) {s : Set M}
    (hs : IsOpen s) : IsOpen (T.chartDomain k c ∩ (extChartAt I c).symm ⁻¹' s) :=
  ((continuousOn_extChartAt_symm c).mono inter_subset_left).isOpen_inter_preimage
    (T.isOpen_chartDomain k c) hs

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem mem_chartDomain (hk : x ∈ T.source k) : extChartAt I x x ∈ T.chartDomain k x :=
  ⟨mem_extChartAt_target x, by rwa [mem_preimage, extChartAt_to_inv]⟩

omit [FiniteDimensional ℝ E] in
private theorem exists_equiv (hy : y ∈ T.chartDomain k c) : ∃ Φ : (Fin n → ℝ) ≃L[ℝ] E,
    (Φ : (Fin n → ℝ) →L[ℝ] E) = ∑ i, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
      (chartVectorField (T.gauge k i) c y) := by
  obtain ⟨B, hB⟩ := T.exists_basis_chartVectorField k c hy.1 hy.2
  refine ⟨B.equivFun.symm.toContinuousLinearEquiv, ?_⟩
  ext a
  simp [hB, Module.Basis.equivFun_symm_apply]

theorem contDiffOn_coframe (T : MetricFrame I M n) (k : T.Index) (c : M) :
    ContDiffOn ℝ ∞ (T.coframe k c) (T.chartDomain k c) := fun y hy => by
  obtain ⟨Φ, hΦ⟩ := exists_equiv hy
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (∑ i,
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
        (chartVectorField (T.gauge k i) c y)) := hΦ ▸ contDiffAt_map_inverse Φ
  refine (ContDiffAt.comp y h1 (ContDiffAt.sum fun i _ => ?_)).contDiffWithinAt
  exact (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) E
    (ContinuousLinearMap.proj i)).contDiff.contDiffAt.comp y
      (T.contDiffAt_chartVectorField k i c hy.1 hy.2)

omit [FiniteDimensional ℝ E] in
/-- A vector is the sum of its parts along the frame of a gauge. -/
theorem sum_coframe_smul (hy : y ∈ T.chartDomain k c) (w : E) :
    ∑ i, T.coframe k c y w i • chartVectorField (T.gauge k i) c y = w := by
  obtain ⟨Φ, hΦ⟩ := exists_equiv hy
  have h := ContinuousLinearMap.IsInvertible.self_apply_inverse ⟨Φ, hΦ⟩ w
  simpa [coframe] using h

omit [FiniteDimensional ℝ E] in
/-- **Derivatives in a chart** are combinations of derivatives along the frame of a gauge. -/
theorem fderiv_eq_sum_coframe {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
    (hy : y ∈ T.chartDomain k c) (hf : MDifferentiableAt I 𝓘(ℝ, V) f ((extChartAt I c).symm y)) :
    fderiv ℝ (f ∘ (extChartAt I c).symm) y = ∑ i, ((ContinuousLinearMap.proj i).comp
      (T.coframe k c y)).smulRight (frameDeriv (T.gauge k) i f ((extChartAt I c).symm y)) := by
  refine ContinuousLinearMap.ext fun w => ?_
  conv_lhs => rw [← sum_coframe_smul hy w, map_sum]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, fderiv_comp_extChartAt_symm_chartVectorField _ c hy.1 hf]
  rfl

end MetricFrame

namespace MetricBundle

variable [I.Boundaryless] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {f : M → V}

/-- The partial derivatives of a section in a gauge and a chart are given by its covariant
derivative. -/
theorem fderiv_read_comp_symm (hy : y ∈ T.chartDomain k c)
    (hf : F.IsDiffAt f ((extChartAt I c).symm y)) :
    fderiv ℝ (F.read k f ∘ (extChartAt I c).symm) y =
      ∑ i, ((ContinuousLinearMap.proj i).comp (T.coframe k c y)).smulRight
        (F.forms.read k (F.gradient f) ((extChartAt I c).symm y) i -
          F.gaugeForm k i ((extChartAt I c).symm y) (F.read k f ((extChartAt I c).symm y))) := by
  rw [T.fderiv_eq_sum_coframe hy ((isDiffAt_iff hy.2).1 hf)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [forms_read_gradient hy.2 hf, add_sub_cancel_right]

omit [I.Boundaryless] in
private theorem enorm_iteratedFDeriv_zero_read_le (F : MetricBundle T V) (m : ℕ) (f : M → V)
    (y : E) : ‖iteratedFDeriv ℝ 0 (F.read k f ∘ (extChartAt I c).symm) y‖ₑ ≤
      F.orderSize m f ((extChartAt I c).symm y) := by
  rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]
  exact ((F.turn k _).enorm_map _).trans_le (F.enorm_le_orderSize m f _)

/-- **Derivatives in a gauge and a chart** are bounded by covariant derivatives on compact sets. -/
theorem exists_enorm_iteratedFDeriv_read_le (F : MetricBundle T V) {K : Set E}
    (hKd : K ⊆ T.chartDomain k c) (hK : IsCompact K) (m : ℕ) : ∃ C : ℝ≥0, ∀ f, F.IsSmooth f →
      ∀ y ∈ K, ∀ i ≤ m, ‖iteratedFDeriv ℝ i (F.read k f ∘ (extChartAt I c).symm) y‖ₑ ≤
        C * F.orderSize m f ((extChartAt I c).symm y) := by
  induction m generalizing V with
  | zero =>
    refine ⟨1, fun f _ y _ i hi => ?_⟩
    obtain rfl := Nat.le_zero.1 hi
    rw [ENNReal.coe_one, one_mul]
    exact enorm_iteratedFDeriv_zero_read_le F 0 f y
  | succ m ih =>
    set φ := extChartAt I c
    have hU := T.isOpen_chartDomain k c
    obtain ⟨C, hC⟩ := ih F
    obtain ⟨D, hD⟩ := ih F.forms
    let Φ : E → (PiLp 2 fun _ : Fin n => V) × V →L[ℝ] E →L[ℝ] V := fun y =>
      ∑ i, (ContinuousLinearMap.smulRightL ℝ E V ((ContinuousLinearMap.proj i).comp
        (T.coframe k c y))).comp ((PiLp.proj 2 (fun _ : Fin n => V) i).comp (.fst ℝ _ V) -
          (F.gaugeForm k i (φ.symm y)).comp (.snd ℝ _ V))
    have hΦ : ContDiffOn ℝ ∞ Φ (T.chartDomain k c) := by
      refine ContDiffOn.sum fun i _ => ContDiffOn.clm_comp ?_ ?_
      · exact contDiffOn_const.clm_apply (contDiffOn_const.clm_comp (T.contDiffOn_coframe k c))
      · exact contDiffOn_const.sub (ContDiffOn.clm_comp (fun y hy =>
          (contDiffAt_comp_chart hy.1 (F.contMDiffAt_gaugeForm hy.2 i)).contDiffWithinAt)
            contDiffOn_const)
    obtain ⟨A, hA⟩ := exists_enorm_iteratedFDeriv_field_le hU hΦ hKd hK m
    refine ⟨1 + A * (C + D), fun f hf y hy i hi => ?_⟩
    have hr {W : Type _} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
        {F : MetricBundle T W} {g : M → W} (hg : F.IsSmooth g) :
        ContDiffOn ℝ ∞ (F.read k g ∘ φ.symm) (T.chartDomain k c) := fun y hy =>
      (contDiffAt_comp_chart hy.1 (hg.contMDiffAt hy.2)).contDiffWithinAt
    obtain _ | i := i
    · refine (enorm_iteratedFDeriv_zero_read_le F (m + 1) f y).trans
        (le_mul_of_one_le_left zero_le ?_)
      exact_mod_cast (le_self_add : (1 : ℝ≥0) ≤ _)
    · have h1 : fderiv ℝ (F.read k f ∘ φ.symm) =ᶠ[𝓝 y] fun z =>
          Φ z ((F.forms.read k (F.gradient f) ∘ φ.symm) z, (F.read k f ∘ φ.symm) z) := by
        filter_upwards [hU.mem_nhds (hKd hy)] with z hz
        rw [fderiv_read_comp_symm hz (hf.isDiffAt _)]
        ext v
        simp only [Φ, sum_apply]
        exact Finset.sum_congr rfl fun i _ => rfl
      have h2 (j : ℕ) (hj : j ≤ m) : ‖iteratedFDeriv ℝ j (fun z =>
          ((F.forms.read k (F.gradient f) ∘ φ.symm) z, (F.read k f ∘ φ.symm) z)) y‖ₑ ≤
            (C + D) * F.orderSize (m + 1) f (φ.symm y) := by
        rw [iteratedFDeriv_prodMk ((hr (isSmooth_gradient hf)).contDiffAt (hU.mem_nhds (hKd hy)))
          ((hr hf).contDiffAt (hU.mem_nhds (hKd hy))) (mod_cast le_top), ← ofReal_norm,
          ContinuousMultilinearMap.opNorm_prod, ENNReal.ofReal_max, ofReal_norm, ofReal_norm,
          add_mul]
        exact max_le ((hD _ (isSmooth_gradient hf) y hy j hj).trans
          (le_add_left (mul_le_mul_right le_add_self _))) ((hC f hf y hy j hj).trans
            (le_add_right (mul_le_mul_right (orderSize_le_orderSize (Nat.le_succ m)) _)))
      rw [← ofReal_norm, ← norm_iteratedFDeriv_fderiv, ofReal_norm,
        (h1.iteratedFDeriv ℝ i).eq_of_nhds]
      refine (hA _ ((hr (isSmooth_gradient hf)).prodMk (hr hf)) y hy _ h2 i
        (Nat.le_of_succ_le_succ hi)).trans ?_
      rw [← mul_assoc, ← ENNReal.coe_add, ← ENNReal.coe_mul]
      exact mul_le_mul_left (by exact_mod_cast le_add_self) _

end MetricBundle

end FurtherProofs.InstantonKnot
