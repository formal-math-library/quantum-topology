/-
Combinations of waves that vanish.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveOrbits

/-!
# Combinations of waves

The points of finitely many closed curves are determined by combinations of the oscillatory
integrals along them.  So the waves of pairs in different gauge classes are linearly independent.

## Main results

* `FurtherProofs.MonopoleKnot.exists_forall_eq_of_sum_integral_cos_eq_zero`: points of curves.
* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_eq_gaugeField_of_sum_wave_eq_zero`: gauge classes.
-/

open scoped Manifold ContDiff Real RealInnerProductSpace
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **The points of finitely many closed curves** in the dual of a vector space: if a combination of
the oscillatory integrals along the curves vanishes, then the points of a curve with a positive
weight lie on curves with negative weights. -/
theorem exists_forall_eq_of_sum_integral_cos_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] {y : ι → V →ₗ[ℝ] ℝ → ℝ} (hy : ∀ i v, Continuous (y i v)) {m : ι → ℝ}
    (h : ∀ v r, ∑ i, m i * ∫ α in Icc (-π) π, Real.cos (y i v α + r) = 0) {j : ι} (hj : 0 < m j)
    {α₀ : ℝ} (hα₀ : α₀ ∈ Icc (-π) π) :
    ∃ i, m i < 0 ∧ ∃ α ∈ Icc (-π) π, ∀ v, y i v α = y j v α₀ := by
  classical
  suffices hF : ∀ F : Finset V, ∃ i, m i < 0 ∧ (Icc (-π) π ∩ ⋂ v ∈ F,
      {α | y i v α = y j v α₀}).Nonempty by
    by_contra! hn
    have h1 (i : ι) : ∃ F : Finset V, m i < 0 →
        Icc (-π) π ∩ ⋂ v ∈ F, {α | y i v α = y j v α₀} = ∅ := by
      by_cases hi : m i < 0
      · refine (isCompact_Icc.elim_finite_subfamily_closed _
          (fun v => isClosed_eq (hy i v) continuous_const) ?_).imp fun F hF _ => hF
        refine eq_empty_of_forall_notMem fun α hα => ?_
        obtain ⟨v, hv⟩ := hn i hi α hα.1
        exact hv (mem_iInter.1 hα.2 v)
      · exact ⟨∅, fun h => (hi h).elim⟩
    choose G hG using h1
    obtain ⟨i, hi, α, hα, hv⟩ := hF (Finset.univ.biUnion G)
    refine (hG i hi).subset ⟨hα, mem_iInter₂.2 fun v hvi => mem_iInter₂.1 hv v ?_⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hvi⟩
  intro F
  set Z : ι → ℝ → EuclideanSpace ℝ F := fun i α => WithLp.toLp 2 fun v => y i v α
  have hZ (i : ι) : Continuous (Z i) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun v => hy i v)
  set μ := volume.restrict (Icc (-π) π)
  set ν : (ι → ℝ) → Measure (EuclideanSpace ℝ F) := fun m => ∑ i, (m i).toNNReal • μ.map (Z i)
  have h1 : ν m = ν (-m) := by
    refine Measure.ext_of_charFun (funext fun ξ => ?_)
    have hc : Continuous fun p : EuclideanSpace ℝ F => Complex.exp (⟪p, ξ⟫ * Complex.I) := by
      fun_prop
    have h2 (m : ι → ℝ) : charFun (ν m) ξ =
        ∑ i, (m i).toNNReal • ∫ α, Complex.exp (⟪Z i α, ξ⟫ * Complex.I) ∂μ := by
      rw [charFun_apply, integral_finsetSum_measure fun i _ => ?_]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_smul_nnreal_measure, integral_map (hZ i).aemeasurable hc.aestronglyMeasurable]
      · refine Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
        rw [Complex.norm_exp_ofReal_mul_I]
    set v := ∑ w : F, ξ w • (w : V)
    have h3 (i : ι) : ∫ α, Complex.exp (⟪Z i α, ξ⟫ * Complex.I) ∂μ =
        (∫ α, Real.cos (y i v α + 0) ∂μ : ℝ) +
          (∫ α, Real.cos (y i v α + -(π / 2)) ∂μ : ℝ) * Complex.I := by
      have h4 (r : ℝ) : Integrable (fun α => (Real.cos (y i v α + r) : ℂ)) μ :=
        (Complex.continuous_ofReal.comp
          (Real.continuous_cos.comp ((hy i v).add continuous_const))).integrableOn_Icc
      rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
        ← integral_add (h4 _) ((h4 _).mul_const _)]
      refine integral_congr_ae (ae_of_all _ fun α => ?_)
      have h5 : ⟪Z i α, ξ⟫ = y i v α := by
        rw [PiLp.inner_apply, map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun w _ => by simp [Z]
      show Complex.exp (⟪Z i α, ξ⟫ * Complex.I) = (Real.cos (y i v α + 0) : ℝ) +
        (Real.cos (y i v α + -(π / 2)) : ℝ) * Complex.I
      rw [h5, ← sub_eq_add_neg, Real.cos_sub_pi_div_two, add_zero, Complex.exp_mul_I,
        Complex.ofReal_cos, Complex.ofReal_sin]
    rw [h2, h2, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have h4 (i : ι) : ((m i).toNNReal : ℂ) - ((-m) i).toNNReal = m i := by
      rw [← Complex.ofReal_sub, Real.coe_toNNReal', Real.coe_toNNReal', Pi.neg_apply,
        max_zero_sub_max_neg_zero_eq_self]
    have h5 := congrArg Complex.ofReal (h v 0)
    have h6 := congrArg Complex.ofReal (h v (-(π / 2)))
    push_cast at h5 h6
    simp only [NNReal.smul_def, Complex.real_smul, ← sub_mul]
    simp only [h4, h3, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [h5, h6, zero_mul, add_zero]
  obtain ⟨i, hi, α, hα, h2⟩ : ∃ i, m i < 0 ∧ ∃ α ∈ Icc (-π) π, Z i α = Z j α₀ := by
    by_contra! hn
    set K : Set (EuclideanSpace ℝ F) := ⋃ i ∈ {i | m i < 0}, Z i '' Icc (-π) π
    have hK : IsOpen Kᶜ := (Set.toFinite _).isClosed_biUnion (fun i _ =>
      (isCompact_Icc.image (hZ i)).isClosed) |>.isOpen_compl
    have hjK : Z j α₀ ∉ K := by
      simpa [K] using hn
    have h3 : μ (Z j ⁻¹' Kᶜ) = 0 := by
      have h4 : ν (-m) Kᶜ = 0 := by
        rw [Measure.finsetSum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : m i < 0
        · have h5 : Z i ⁻¹' Kᶜ ∩ Icc (-π) π = ∅ := eq_empty_of_forall_notMem fun α hα =>
            hα.1 (mem_iUnion₂.2 ⟨i, hi, mem_image_of_mem _ hα.2⟩)
          rw [Measure.smul_apply, Measure.map_apply (hZ i).measurable hK.measurableSet,
            Measure.restrict_apply (hK.preimage (hZ i)).measurableSet, h5, measure_empty, smul_zero]
        · rw [Pi.neg_apply, Real.toNNReal_of_nonpos (by linarith), zero_smul, Measure.coe_zero,
            Pi.zero_apply]
      rw [← h1, Measure.finsetSum_apply, Finset.sum_eq_zero_iff] at h4
      have h5 := h4 j (Finset.mem_univ j)
      rw [Measure.smul_apply, smul_eq_zero] at h5
      rw [← Measure.map_apply (hZ j).measurable hK.measurableSet]
      exact h5.resolve_left (Real.toNNReal_pos.2 hj).ne'
    have h4 : (Z j ⁻¹' Kᶜ ∩ Ioo (-π) π).Nonempty := by
      rw [← closure_Ioo (by linarith [Real.pi_pos] : -π ≠ π)] at hα₀
      exact mem_closure_iff.1 hα₀ _ (hK.preimage (hZ j)) hjK
    refine ((hK.preimage (hZ j)).inter isOpen_Ioo).measure_pos volume h4 |>.ne' ?_
    refine measure_mono_null (inter_subset_inter_right _ Ioo_subset_Icc_self) ?_
    rwa [Measure.restrict_apply (hK.preimage (hZ j)).measurableSet] at h3
  refine ⟨i, hi, α, hα, mem_iInter₂.2 fun v hv => ?_⟩
  exact congrFun (congrArg WithLp.ofLp h2) ⟨v, hv⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (P : PhaseAtlas e)
  (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0) (V : DenseCurve Y P.Test)
include hu

/-- **Combinations of waves**: if a combination of the waves of finitely many pairs vanishes, the
pairs with positive weights are gauge equivalent to pairs with negative ones. -/
theorem PhaseAtlas.exists_eq_gaugeField_of_sum_wave_eq_zero {ι : Type*} [Fintype ι]
    {x : ι → MonopoleFloer.Field Y} (hx : ∀ i, IsSmoothField (x i)) {m : ι → ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, ∑ i, m i * P.wave he u V (s, r) (x i) = 0) {j : ι}
    (hj : 0 < m j) : ∃ i, m i < 0 ∧ ∃ g ∈ gaugeGroup Y, x j = gaugeField he u g (x i) := by
  have hc (i n) := P.continuous_total_exp he hu (V.contMDiff_seq n) (hx i)
  have hb (n : ℕ) : ∃ R, ∀ p : ι × ℝ,
      |P.total he u (V.seq n) (Complex.exp (p.2 * Complex.I)) (x p.1)| ≤ R := by
    have hp (i : ι) : Function.Periodic (fun α : ℝ => P.total he u (V.seq n)
        (Complex.exp (α * Complex.I)) (x i)) (2 * π) := fun α => by
      push_cast
      rw [add_mul, Complex.exp_periodic]
    choose R hR using fun i => ((hp i).isBounded_of_continuous Real.two_pi_pos.ne'
      (hc i n)).exists_norm_le
    refine ⟨∑ i, |R i|, fun p => (hR p.1 _ (mem_range_self p.2)).trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun i => |R i|) (fun i _ => abs_nonneg _) (Finset.mem_univ _)
  have hs (F : Finset ℕ) (a : ℕ → ℝ) (i : ι) : Continuous fun α : ℝ =>
      ∑ n ∈ F, a n * P.total he u (V.seq n) (Complex.exp (α * Complex.I)) (x i) :=
    continuous_finsetSum _ fun n _ => (hc i n).const_mul _
  let _ : MeasurableSpace ι := ⊤
  set μ : Measure (ι × ℝ) := Measure.count.prod (volume.restrict (Icc (-π) π))
  have hm {f : ι × ℝ → ℝ} (hf : ∀ i, Continuous fun α => f (i, α)) : Measurable f :=
    measurable_from_prod_countable_right fun i => (hf i).measurable
  have hmi : Integrable (fun p => m p.1) μ := Integrable.of_finite.comp_fst _
  have hμ {f : ι × ℝ → ℝ} (hf : ∀ i, Continuous fun α => f (i, α)) :
      ∫ p, m p.1 * Real.cos (f p) ∂μ = ∑ i, m i * ∫ α in Icc (-π) π, Real.cos (f (i, α)) := by
    rw [integral_prod (fun p => m p.1 * Real.cos (f p)) (hmi.mul_bdd (c := 1)
      (Real.measurable_cos.comp (hm hf)).aestronglyMeasurable
        (ae_of_all _ fun p => Real.abs_cos_le_one _)), integral_count]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul (m i) _
  have h1 := integral_cos_sin_eq_zero_of_rational (μ := μ) (m := fun p => m p.1)
    (y := fun n p => P.total he u (V.seq n) (Complex.exp (p.2 * Complex.I)) (x p.1))
    (w := fun _ _ => 0) (fun n => (hm fun i => hc i n).aestronglyMeasurable) hb
    (fun _ => integrable_zero _ _ _) hmi fun c => by
      obtain ⟨τ₀, h0, h1⟩ := P.exists_total_curve_eq he hu V c
      refine ⟨τ₀, h0, fun τ hτ r => ?_⟩
      obtain ⟨s, hs', h2⟩ := h1 τ hτ
      simp only [mul_zero, Finsupp.sum_fun_zero, zero_mul, sub_zero]
      rw [hμ fun i => ((hs c.support (fun n => c n) i).const_mul τ).add_const r]
      simpa only [PhaseAtlas.wave, h2 _ _ (hx _)] using h s hs' r
  simp only [mul_zero, Finsupp.sum_fun_zero, zero_mul, sub_zero] at h1
  let T (i : ι) : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ → ℝ := Finsupp.linearCombination ℝ fun n α =>
    P.total he u (V.seq n) (Complex.exp (α * Complex.I)) (x i)
  have hT (i c α) : T i c α = c.sum fun n b => b * P.total he u (V.seq n)
      (Complex.exp (α * Complex.I)) (x i) := by
    simp [T, Finsupp.linearCombination_apply, Finsupp.sum]
  have hTc (i c) : Continuous (T i c) := by
    simpa only [funext (hT i c), Finsupp.sum] using hs c.support c i
  obtain ⟨i, hi, α, -, hα⟩ := exists_forall_eq_of_sum_integral_cos_eq_zero hTc (m := m)
    (fun c r => by
      simp only [hT]
      rw [← h1 c r, hμ fun i => (hs c.support c i).add_const r]) hj (α₀ := 0)
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  obtain ⟨⟨g, hg, h2⟩, -⟩ := P.exists_eq_gaugeField_of_seq he hu V (hx j) (hx i)
    (Complex.norm_exp_ofReal_mul_I α) fun n => by simpa [hT] using hα (.single n 1)
  exact ⟨i, hi, _, inv_mem_gaugeGroup hg, by rw [h2, gaugeField_inv_gaugeField hu.2 hg]⟩

end FurtherProofs.MonopoleKnot
