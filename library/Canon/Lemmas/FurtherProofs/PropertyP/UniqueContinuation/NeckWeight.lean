/-
The weighted estimate for jets on necks of framed manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.NeckEstimate

/-!
# The weighted estimate for jets on a neck

The estimate with a multiplier becomes an estimate with the weights `exp (l / 2 * (t - b) ^ 2)`,
which decrease up to the time `b`.  It passes to jets of class `L²_1` supported in a compact subset
of the neck, with a constant that does not depend on the weight.

## Main definition

* `FurtherProofs.PropertyP.neckWeight l b`: the weight.

## Main result

* `FurtherProofs.PropertyP.IsNeckTime.exists_forall_weight_le`: the estimate.
-/

open Set MeasureTheory Filter Topology Manifold
open scoped ContDiff RealInnerProductSpace
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The weight `exp (l / 2 * (s - b) ^ 2)` of the time `s`. -/
def neckWeight (l b s : ℝ) : ℝ := Real.exp (l / 2 * (s - b) ^ 2)

/-- It is positive. -/
theorem neckWeight_pos (l b s : ℝ) : 0 < neckWeight l b s := Real.exp_pos _

/-- It is smooth. -/
theorem contDiff_neckWeight (l b : ℝ) : ContDiff ℝ ∞ (neckWeight l b) :=
  Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))

/-- Its derivative. -/
theorem deriv_neckWeight (l b s : ℝ) :
    deriv (neckWeight l b) s = l * (s - b) * neckWeight l b s := by
  have h1 : HasDerivAt (fun s : ℝ => l / 2 * (s - b) ^ 2) (l * (s - b)) s := by
    have h2 := (((hasDerivAt_id s).sub_const b).pow 2).const_mul (l / 2)
    refine h2.congr_deriv ?_
    simp
    ring
  have h3 := h1.exp.deriv
  rw [mul_comm] at h3
  exact h3

variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {t : M → ℝ} {N : Set M}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] [DecidableEq ι]

/-- The weighted estimate for smooth functions with compact support in the neck. -/
theorem IsNeckTime.integral_weight_le (h : IsNeckTime he t N) (hγ : IsDiracSymbol γ) {w : M → V}
    (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) (hwc : HasCompactSupport w) (hwN : tsupport w ⊆ N) {c : ℝ}
    (hc : ∀ x ∈ tsupport w, ‖crossPotential he γ t x‖ ^ 2 ≤ c) (l b : ℝ) :
    (l - c) * ∫ x, ‖neckWeight l b (t x) • w x‖ ^ 2 ∂frameVolume e ≤
      ∫ x, ‖neckWeight l b (t x) • ∑ i, γ i (frameDeriv e i w x)‖ ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hθ : ContMDiff I 𝓘(ℝ) ∞ fun x => neckWeight l b (t x) :=
    (contDiff_neckWeight l b).contMDiff.comp h.contMDiff
  set v : M → V := fun x => neckWeight l b (t x) • w x
  have hv : ContMDiff I 𝓘(ℝ, V) ∞ v := hθ.smul hw
  have hv0 : ∀ x ∉ tsupport w, v x = 0 := fun x hx => by
    simp [v, image_eq_zero_of_notMem_tsupport hx]
  have hvs : tsupport v ⊆ tsupport w :=
    closure_minimal (fun x hx => by_contra fun hx' => hx (hv0 x hx')) (isClosed_tsupport w)
  have hvc : HasCompactSupport v := HasCompactSupport.intro hwc hv0
  have h1 := h.integral_deriv_mul_le hγ hv hvc (hvs.trans hwN) (p := fun s => l * (s - b))
    (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have e1 : ∀ s, deriv (fun s => l * (s - b)) s = l := fun s => by
    simp
  have e2 : ∀ x, ∑ i, γ i (frameDeriv e i v x) -
      (l * (t x - b)) • ∑ j, frameDeriv e j t x • γ j (v x) =
        neckWeight l b (t x) • ∑ i, γ i (frameDeriv e i w x) := fun x => by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frameDeriv_fun_smul e i (hθ.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp)),
      frameDeriv_comp_real ((contDiff_neckWeight l b).differentiable (by simp) _)
        (h.contMDiff.mdifferentiableAt (by simp)), deriv_neckWeight]
    simp only [map_add, map_smul, v]
    module
  simp only [e1, e2] at h1
  have i1 : Integrable (fun x => ‖v x‖ ^ 2) (frameVolume e) :=
    (hv.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hwc fun x hx => by simp [hv0 x hx])
  have i2 : Integrable (fun x => ‖crossPotential he γ t x (v x)‖ ^ 2) (frameVolume e) :=
    (((continuous_crossPotential he γ h.contMDiff).clm_apply hv.continuous).norm.pow
      2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hwc fun x hx => by simp [hv0 x hx])
  have h2 : ∫ x, ‖crossPotential he γ t x (v x)‖ ^ 2 ∂frameVolume e ≤
      c * ∫ x, ‖v x‖ ^ 2 ∂frameVolume e := by
    rw [← integral_const_mul]
    refine integral_mono i2 (i1.const_mul c) fun x => ?_
    by_cases hx : x ∈ tsupport w
    · refine (pow_le_pow_left₀ (norm_nonneg _)
        ((crossPotential he γ t x).le_opNorm (v x)) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hc x hx) (sq_nonneg _)
    · simp [hv0 x hx]
  have h3 : 0 ≤ ∫ x, ‖crossPotential he γ t x (v x)‖ ^ 2 ∂frameVolume e :=
    integral_nonneg fun x => sq_nonneg _
  rw [integral_const_mul] at h1
  linarith

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] in
/-- A smooth function with compact support is a cut-off. -/
theorem isBoundedCutoff_of_hasCompactSupport (he : IsLocalFrameOn I E ∞ e univ) {θ : M → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθc : HasCompactSupport θ) : IsBoundedCutoff e θ := by
  have hd : ∀ i, Continuous (frameDeriv e i θ) := fun i => continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hθ (by simp)
  choose C hC using fun i => (hasCompactSupport_frameDeriv e i hθc).exists_bound_of_continuous
    (hd i)
  obtain ⟨C₀, hC₀⟩ := hθc.exists_bound_of_continuous hθ.continuous
  have hn : ∀ i, 0 ≤ |C i| := fun i => abs_nonneg _
  refine ⟨hθ, |C₀| + ∑ i, |C i|, fun x => ⟨?_, fun i => ?_⟩⟩
  · exact (hC₀ x).trans ((le_abs_self _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => hn i)))
  · exact (hC i x).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |C i|)
      (fun i _ => hn i) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg _))))

/-- **The weighted estimate for jets** supported in a compact subset of the neck, with a constant
which does not depend on the weight. -/
theorem IsNeckTime.exists_forall_weight_le (h : IsNeckTime he t N) (hγ : IsDiracSymbol γ)
    {K : Set M} (hK : IsCompact K) (hKN : K ⊆ N) :
    ∃ c : ℝ, ∀ J ∈ supportedJets V he K, ∀ l b : ℝ,
      (l - c) * ∫ x, ‖neckWeight l b (t x) • (J.1 x).1‖ ^ 2 ∂frameVolume e ≤
        ∫ x, ‖neckWeight l b (t x) • ∑ i, γ i ((J.1 x).2 i)‖ ^ 2 ∂frameVolume e := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hKL, hLN⟩ := exists_compact_between hK h.isOpen hKN
  obtain ⟨L', hL', hLL', -⟩ := exists_compact_between hL h.isOpen hLN
  obtain ⟨η, hη1, hη0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hL.isClosed hLL'
  obtain ⟨c, hc⟩ := hL.exists_bound_of_continuousOn
    ((continuous_crossPotential he γ h.contMDiff).norm.pow 2).continuousOn
  refine ⟨c, fun J hJ l b => ?_⟩
  set θ : M → ℝ := fun x => η x * neckWeight l b (t x)
  have hθs : ContMDiff I 𝓘(ℝ) ∞ θ :=
    η.contMDiff.mul ((contDiff_neckWeight l b).contMDiff.comp h.contMDiff)
  have hθ : IsBoundedCutoff e θ := isBoundedCutoff_of_hasCompactSupport he hθs
    (HasCompactSupport.intro hL' fun x hx => by simp [θ, hη0 x hx])
  have hθL : ∀ x ∈ L, θ x = neckWeight l b (t x) := fun x hx => by
    simp [θ, (hη1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds]
  -- the estimate is a closed condition
  have key : ∀ (J : ↥(frameSobolevJets V he)) (u : M → V) (d : ι → M → V),
      (∀ᵐ x ∂frameVolume e, J.1 x = (u x, fun i => d i x)) →
      (∀ᵐ x ∂frameVolume e, x ∉ L → u x = 0 ∧ ∀ i, d i x = 0) →
      ‖lpSmul V hθ (jetValue he V J)‖ ^ 2 =
          ∫ x, ‖neckWeight l b (t x) • u x‖ ^ 2 ∂frameVolume e ∧
        ‖lpSmul W hθ (diracOperator he γ 0 J)‖ ^ 2 =
          ∫ x, ‖neckWeight l b (t x) • ∑ i, γ i (d i x)‖ ^ 2 ∂frameVolume e := by
    intro J u d hJ hu
    constructor
    · refine norm_sq_eq_integral ?_
      filter_upwards [coeFn_lpSmul hθ (jetValue he V J), coeFn_jetValue he J, hJ, hu]
        with x h1 h2 h3 h4
      rw [h1, h2, h3]
      by_cases hx : x ∈ L
      · rw [hθL x hx]
      · simp [(h4 hx).1]
    · refine norm_sq_eq_integral ?_
      filter_upwards [coeFn_lpSmul hθ (diracOperator he γ 0 J),
        coeFn_diracOperator_zero (γ := γ) J, hJ, hu] with x h1 h2 h3 h4
      rw [h1, h2, h3]
      by_cases hx : x ∈ L
      · rw [hθL x hx]
      · simp [(h4 hx).2]
  have c1 : Continuous fun J : ↥(frameSobolevJets V he) =>
      (l - c) * ‖lpSmul V hθ (jetValue he V J)‖ ^ 2 :=
    (((lpSmul V hθ).continuous.comp (jetValue he V).continuous).norm.pow 2).const_mul _
  have c2 : Continuous fun J : ↥(frameSobolevJets V he) =>
      ‖lpSmul W hθ (diracOperator he γ 0 J)‖ ^ 2 :=
    ((lpSmul W hθ).continuous.comp (diracOperator he γ 0).continuous).norm.pow 2
  obtain ⟨Jn, w, hw, hwc, hwL, hJn, hlim⟩ := exists_seq_smooth_tendsto isOpen_interior hK hKL hJ
  have h1 := le_of_tendsto_of_tendsto' ((c1.tendsto J).comp hlim) ((c2.tendsto J).comp hlim)
    fun n => by
      have hz : ∀ x ∉ L, x ∉ tsupport (w n) := fun x hx hx' => hx (interior_subset (hwL n hx'))
      obtain ⟨h1, h2⟩ := key (Jn n) (w n) (fun i => frameDeriv e i (w n)) (hJn n)
        (ae_of_all _ fun x hx => ⟨image_eq_zero_of_notMem_tsupport (hz x hx),
          fun i => frameDeriv_eq_zero_of_notMem_tsupport e i (hz x hx)⟩)
      simp only [Function.comp_apply, h1, h2]
      exact h.integral_weight_le hγ (hw n) (hwc n) ((hwL n).trans (interior_subset.trans hLN))
        (fun x hx => (le_abs_self _).trans (hc x (interior_subset (hwL n hx)))) l b
  obtain ⟨h2, h3⟩ := key J (fun x => (J.1 x).1) (fun i x => (J.1 x).2 i) (ae_of_all _ fun _ => rfl)
    (by
      filter_upwards [mem_supportedJets.1 hJ] with x hx hxL
      simp [hx fun hx' => hxL (interior_subset (hKL hx'))])
  rwa [h2, h3] at h1

end FurtherProofs.PropertyP
