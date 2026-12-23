/-
Lower bounds for operators on long slabs of an end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.TwistedFarChange
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Lower bounds on slabs

On a framed manifold with an exhaustion `τ` let an operator of Dirac type be bounded below on the
functions with support in a slab `|τ - s| ≤ l`, with one constant for all `s`.  If the slabs are
long, it is bounded below on all functions with support far out.

## Main results

* `FurtherProofs.PropertyP.exists_forall_norm_le_of_slabs`: from the slabs to the end.
* `FurtherProofs.PropertyP.exists_forall_norm_le_of_near`: operators which are near others.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

section Average

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : Type*} [NormedAddCommGroup V]

omit [MeasurableSpace X] in
private theorem enorm_sq_eq_ofReal (y : V) : ‖y‖ₑ ^ 2 = ENNReal.ofReal (‖y‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg y), ofReal_norm]

/-- The square of the norm of a square integrable function. -/
theorem enorm_sq_eq_lintegral {f : Lp V 2 μ} {g : X → V} (h : f =ᵐ[μ] g) :
    ‖f‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := g) (p := 2) two_ne_zero
  rw [show ((2 : NNReal) : ℝ) = (2 : ℕ) by norm_num] at h1
  simp only [ENNReal.rpow_natCast] at h1
  rw [Lp.enorm_def, eLpNorm_congr_ae h]
  exact h1

variable [NormedSpace ℝ V] [SFinite μ]

/-- **The mean over all translates** of the square of the norm of a product. -/
theorem lintegral_enorm_smul_sq {c : ℝ → ℝ} (hc : Measurable c) {a : X → ℝ} (ha : Measurable a)
    {g : X → V} (hg : AEStronglyMeasurable g μ) :
    AEMeasurable (fun s => ∫⁻ x, ‖c (a x - s) • g x‖ₑ ^ 2 ∂μ) ∧
      ∫⁻ s, ∫⁻ x, ‖c (a x - s) • g x‖ₑ ^ 2 ∂μ = (∫⁻ t, ‖c t‖ₑ ^ 2) * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  have h1 : AEMeasurable (fun x => ‖g x‖ₑ ^ 2) μ := hg.enorm.pow_const 2
  have h2 : Measurable fun p : ℝ × X => ‖c (a p.2 - p.1)‖ₑ ^ 2 :=
    (hc.comp ((ha.comp measurable_snd).sub measurable_fst)).enorm.pow_const 2
  have h3 : AEMeasurable (fun p : ℝ × X => ‖c (a p.2 - p.1) • g p.2‖ₑ ^ 2) (volume.prod μ) := by
    refine (h2.aemeasurable.mul h1.comp_snd).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.mul_apply, enorm_smul, mul_pow]
  refine ⟨h3.lintegral_prod_right', ?_⟩
  rw [lintegral_lintegral_swap h3, ← lintegral_const_mul'' _ h1]
  refine lintegral_congr fun x => ?_
  simp_rw [enorm_smul, mul_pow]
  rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
  congr 1
  exact lintegral_sub_left_eq_self (fun t => ‖c t‖ₑ ^ 2) (a x)

end Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W} {γ : ι → V →L[ℝ] W} {q : G → ℍ[ℝ]} {τ : M → ℝ}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- **From slabs to an end.**  If an operator of Dirac type is bounded below on the functions with
support in long slabs, then it is bounded below on the functions with support far out. -/
theorem exists_forall_norm_le_of_slabs (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (ht : IsTwist e q)
    (h : IsTwistedSymbol γ r V₀ s W₀) (he : IsLocalFrameOn I E ∞ e univ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ l₀ > 0, ∀ l, l₀ ≤ l → ∀ (R : ℝ)
      (b : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)),
      IsLayeredAbove R τ b →
      (∀ (t : ℝ) (J : TwistedJets r V₀ he), R + l ≤ t →
        J.1 ∈ supportedJets V he {x | |τ x - t| ≤ l} →
        ‖twistedValue r V₀ he J‖ ≤ C * ‖twistedOperator ht h he b J‖) →
      ∀ J : TwistedJets r V₀ he, J.1 ∈ supportedJets V he {x | R + 2 * l ≤ τ x} →
        ‖twistedValue r V₀ he J‖ ≤ 2 * C * ‖twistedOperator ht h he b J‖ := by
  have := isLocallyFiniteMeasure_frameVolume he
  -- a function of the time and its derivative
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hφc : HasCompactSupport (deriv φ) := φ.hasCompactSupport.deriv
  have hfin : ∀ c : ℝ → ℝ, Continuous c → HasCompactSupport c → ∫⁻ t, ‖c t‖ₑ ^ 2 ≠ ⊤ :=
    fun c hc hc' => by
      have h1 : MemLp c 2 := hc.memLp_of_hasCompactSupport hc'
      rw [← enorm_sq_eq_lintegral h1.coeFn_toLp]
      exact ENNReal.pow_ne_top enorm_ne_top
  obtain ⟨D, hD⟩ := hφ'.bounded_above_of_compact_support hφc
  obtain ⟨B, hB⟩ := hτ.exists_bound
  have ha := hfin φ hφ.continuous φ.hasCompactSupport
  have hb' := hfin (deriv φ) hφ' hφc
  set a := (∫⁻ t, ‖φ t‖ₑ ^ 2).toReal
  set a' := (∫⁻ t, ‖deriv φ t‖ₑ ^ 2).toReal
  have ha1 : 1 ≤ a := by
    refine ENNReal.toReal_one.ge.trans (ENNReal.toReal_mono ha ?_)
    calc (1 : ℝ≥0∞) = ∫⁻ _ in Metric.closedBall (0 : ℝ) φ.rIn, 1 := by
          rw [setLIntegral_one, Real.volume_closedBall]
          norm_num
      _ ≤ ∫⁻ t in Metric.closedBall (0 : ℝ) φ.rIn, ‖φ t‖ₑ ^ 2 :=
        setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun t ht => by
          rw [φ.one_of_mem_closedBall ht]
          simp
      _ ≤ _ := setLIntegral_le_lintegral _ _
  set Γ := (∑ i, ‖γ i‖) * |B|
  refine ⟨2 * C * Γ * √a' + 1, by positivity, fun l hl R b hb hslab J hJ => ?_⟩
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  -- the cut-offs of the slabs
  have hψ : ∀ u, ContDiff ℝ ∞ fun t => φ (t / l - u) := fun u =>
    hφ.comp ((contDiff_id.div_const l).sub contDiff_const)
  have hψ' : ∀ u t, deriv (fun t => φ (t / l - u)) t = deriv φ (t / l - u) / l := fun u t => by
    have h1 : HasDerivAt (fun t => t / l - u) (1 / l) t :=
      ((hasDerivAt_id t).div_const l).sub_const u
    have h2 := ((hφ.differentiable (by simp) (t / l - u)).hasDerivAt.comp t h1).deriv
    rw [mul_one_div] at h2
    exact h2
  have hc : ∀ u, IsBoundedCutoff e fun x => φ (τ x / l - u) := fun u =>
    hτ.isBoundedCutoff_comp (ψ := fun t => φ (t / l - u)) (hψ u) (C := max 1 (D / l)) fun t => by
      rw [hψ', abs_div, abs_of_pos hl0]
      exact ⟨(abs_le.2 ⟨by linarith [φ.nonneg' (t / l - u)], φ.le_one⟩).trans (le_max_left _ _),
        (div_le_div_of_nonneg_right (hD _) hl0.le).trans (le_max_right _ _)⟩
  have hcG : ∀ u (g : G) (x : M), φ (τ (g • x) / l - u) = φ (τ x / l - u) := fun u g x => by
    rw [hτG]
  set f := twistedValue r V₀ he J
  set z := twistedOperator ht h he b J
  -- the bound on one slab
  have key : ∀ u, ‖twistedSmul (hc u) (hcG u) f‖ ≤ C * (‖twistedSmul (hc u) (hcG u) z‖ +
      ‖twistedSymbol ht h he (hc u) (hcG u) f‖) := fun u => by
    rcases le_or_gt (R + l) (l * u) with hu | hu
    · have h0 : ∀ t ≤ R, φ (t / l - u) = 0 := fun t ht => φ.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]
        refine le_trans ?_ (neg_le_abs _)
        rw [neg_sub, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hl0]
        show t ≤ (u - 1) * l
        linarith)
      have h1 := twistedOperator_twistedJetSmul (he := he) (b := b) (J := J) ht h (hc u) (hcG u)
        (Subtype.ext (hb (fun t => φ (t / l - u)) (hc u) h0 f _ rfl))
      have h2 := hslab (l * u) (twistedJetSmul ht h.source he (hc u) (hcG u) J) hu
        (jetSmul_mem_supportedJets (hc u) (fun x hx => by
          have h2 : IsOpen {y | l < |τ y - l * u|} :=
            isOpen_lt continuous_const (hτ.contMDiff.continuous.sub continuous_const).abs
          filter_upwards [h2.mem_nhds (show l < |τ x - l * u| from not_le.1 hx)] with y hy
          refine φ.zero_of_le_dist ?_
          rw [Real.dist_eq, sub_zero]
          show 1 ≤ |τ y / l - u|
          rw [show τ y / l - u = (τ y - l * u) / l by field_simp, abs_div, abs_of_pos hl0,
            one_le_div hl0]
          exact le_of_lt hy) J.1)
      have h3 : twistedValue r V₀ he (twistedJetSmul ht h.source he (hc u) (hcG u) J) =
          twistedSmul (hc u) (hcG u) f := Subtype.ext (jetValue_jetSmul (hc u) J.1)
      rw [h1, h3] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hC)
    · have h1 : twistedSmul (hc u) (hcG u) f = 0 := by
        refine Subtype.ext (Lp.ext ?_)
        filter_upwards [coeFn_lpSmul (hc u) f.1, coeFn_jetValue he J.1, hJ,
          Lp.coeFn_zero V 2 (frameVolume e)] with x h1 h2 h3 h4
        refine h1.trans (Eq.trans ?_ h4.symm)
        rcases lt_or_ge (τ x) (R + 2 * l) with hx | hx
        · have h5 : f.1 x = 0 := h2.trans (by rw [h3 (not_le.2 hx), Prod.fst_zero])
          rw [h5, smul_zero, Pi.zero_apply]
        · rw [φ.zero_of_le_dist, zero_smul, Pi.zero_apply]
          rw [Real.dist_eq, sub_zero]
          refine le_trans ?_ (le_abs_self _)
          show 1 ≤ τ x / l - u
          rw [le_sub_iff_add_le, le_div_iff₀ hl0]
          linarith
      rw [h1, norm_zero]
      positivity
  -- the symbol
  have hσ : ∀ u, ‖twistedSymbol ht h he (hc u) (hcG u) f‖ₑ ^ 2 ≤ ENNReal.ofReal (Γ / l) ^ 2 *
      ∫⁻ x, ‖deriv φ (τ x / l - u) • f.1 x‖ₑ ^ 2 ∂frameVolume e := fun u => by
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine (enorm_sq_eq_lintegral (coeFn_fieldMulL (memLp_top_symbolAt he (hc u) γ) f.1)).trans_le
      (lintegral_mono fun x => ?_)
    rw [← mul_pow, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal ?_) 2
    rw [symbolAt, FunLike.coe_sum, Finset.sum_apply, norm_smul, Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ i, ‖(frameDeriv e i (fun x => φ (τ x / l - u)) x • γ i) (f.1 x)‖ ≤
        ‖γ i‖ * (|B| / l * (|deriv φ (τ x / l - u)| * ‖f.1 x‖)) := fun i => by
      rw [hτ.frameDeriv_comp ((hψ u).differentiable (by simp)), hψ', _root_.smul_apply, norm_smul,
        norm_mul, norm_div, Real.norm_of_nonneg hl0.le]
      have h2 := (hB x i).trans (le_abs_self B)
      calc _ ≤ ‖deriv φ (τ x / l - u)‖ / l * |B| * (‖γ i‖ * ‖f.1 x‖) := by
            gcongr
            · exact h2
            · exact (γ i).le_opNorm _
        _ = _ := by
            rw [Real.norm_eq_abs]
            ring
    refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
    rw [← Finset.sum_mul]
    ring
  -- the mean over all slabs
  have hτm : Measurable fun x => τ x / l := hτ.contMDiff.continuous.measurable.div_const l
  have h1 := lintegral_enorm_smul_sq (μ := frameVolume e) hφ.continuous.measurable hτm
    (Lp.aestronglyMeasurable f.1)
  have h2 := lintegral_enorm_smul_sq (μ := frameVolume e) hφ.continuous.measurable hτm
    (Lp.aestronglyMeasurable z.1)
  have h3 := lintegral_enorm_smul_sq (μ := frameVolume e) hφ'.measurable hτm
    (Lp.aestronglyMeasurable f.1)
  have h4 : (∫⁻ t, ‖φ t‖ₑ ^ 2) * ‖f‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * C ^ 2) *
      ((∫⁻ t, ‖φ t‖ₑ ^ 2) * ‖z‖ₑ ^ 2 +
        ENNReal.ofReal (Γ / l) ^ 2 * ((∫⁻ t, ‖deriv φ t‖ₑ ^ 2) * ‖f‖ₑ ^ 2)) := by
    calc _ = ∫⁻ u, ∫⁻ x, ‖φ (τ x / l - u) • f.1 x‖ₑ ^ 2 ∂frameVolume e := by
          rw [h1.2]
          exact congrArg _ (enorm_sq_eq_lintegral (f := f.1) (ae_eq_refl _))
      _ ≤ ∫⁻ u, ENNReal.ofReal (2 * C ^ 2) * (∫⁻ x, ‖φ (τ x / l - u) • z.1 x‖ₑ ^ 2 ∂frameVolume e +
          ENNReal.ofReal (Γ / l) ^ 2 *
            ∫⁻ x, ‖deriv φ (τ x / l - u) • f.1 x‖ₑ ^ 2 ∂frameVolume e) :=
        lintegral_mono fun u => by
          refine le_trans ?_ (mul_le_mul_right (add_le_add_right (hσ u) _) _)
          rw [← enorm_sq_eq_lintegral (coeFn_lpSmul (hc u) f.1),
            ← enorm_sq_eq_lintegral (coeFn_lpSmul (hc u) z.1)]
          have h5 := key u
          rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_)
          rw [mul_pow, mul_comm 2, mul_assoc]
          exact mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg C)
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' h2.1,
            lintegral_const_mul' _ _ (by simp), h2.2, h3.2]
          have h5 := enorm_sq_eq_lintegral (f := f.1) (ae_eq_refl _)
          have h6 := enorm_sq_eq_lintegral (f := z.1) (ae_eq_refl _)
          rw [← h5, ← h6]
          rfl
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb', enorm_sq_eq_ofReal,
    enorm_sq_eq_ofReal, ← ENNReal.ofReal_pow,
    ← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add, ← ENNReal.ofReal_mul, ENNReal.ofReal_le_ofReal_iff] at h4
  · have h5 : (2 * C * Γ * √a') ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg] at h5
    have h6 : 2 * C ^ 2 * ((Γ / l) ^ 2 * a') ≤ 1 / 2 := by
      rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖f‖)
    have h8 := mul_le_mul_of_nonneg_right ha1 (sq_nonneg ‖f‖)
    refine le_of_mul_le_mul_left ?_ (lt_of_lt_of_le one_pos ha1)
    linarith
  all_goals positivity

/-- **Operators which are near others on long slabs.**  If the latter are bounded below far out with
one constant, then so is the former. -/
theorem exists_forall_norm_le_of_near (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (ht : IsTwist e q)
    (h : IsTwistedSymbol γ r V₀ s W₀) (he : IsLocalFrameOn I E ∞ e univ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ l₀ > 0, ∀ l, l₀ ≤ l → ∀ (R : ℝ)
      (b : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)),
      IsLayeredAbove R τ b →
      (∀ t, R + l ≤ t → ∃ b₀ : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ]
          TwistedLp s W₀ 2 (frameVolume e),
        (∀ J : TwistedJets r V₀ he, J.1 ∈ supportedJets V he {x | R ≤ τ x} →
          ‖twistedValue r V₀ he J‖ ≤ C * ‖twistedOperator ht h he b₀ J‖) ∧
        ∀ f, (∀ᵐ x ∂frameVolume e, l < |τ x - t| → f.1 x = 0) → 2 * C * ‖(b - b₀) f‖ ≤ ‖f‖) →
      ∀ J : TwistedJets r V₀ he, J.1 ∈ supportedJets V he {x | R + 2 * l ≤ τ x} →
        ‖twistedValue r V₀ he J‖ ≤ 4 * C * ‖twistedOperator ht h he b J‖ := by
  obtain ⟨l₀, hl₀, h1⟩ := exists_forall_norm_le_of_slabs hτ hτG ht h he
    (C := 2 * C) (by positivity)
  refine ⟨l₀, hl₀, fun l hl R b hb hnear J hJ => ?_⟩
  refine (h1 l hl R b hb (fun t J hRt hJ => ?_) J hJ).trans_eq (by ring)
  obtain ⟨b₀, h2, h3⟩ := hnear t hRt
  have h4 := h2 J (supportedJets_mono (fun x hx => by
    have h5 := (abs_le.1 (show |τ x - t| ≤ l from hx)).1
    show R ≤ τ x
    linarith) hJ)
  have h5 := h3 (twistedValue r V₀ he J) (by
    filter_upwards [coeFn_jetValue he J.1, hJ] with x h5 h6 hx
    exact h5.trans (by rw [h6 (not_le.2 hx), Prod.fst_zero]))
  have h6 : twistedOperator ht h he b₀ J =
      twistedOperator ht h he b J - (b - b₀) (twistedValue r V₀ he J) := Subtype.ext (by
    have h6 := coe_twistedOperator (he := he) (b := b₀) ht h J
    have h7 := coe_twistedOperator (he := he) (b := b) ht h J
    refine h6.trans (Eq.trans ?_ (congrArg (· - _) h7.symm))
    exact (add_sub_assoc _ _ _).trans (congrArg _ (sub_sub_cancel _ _)) |>.symm)
  have h7 := h4.trans (mul_le_mul_of_nonneg_left (h6 ▸ norm_sub_le _ _) hC)
  linarith

end FurtherProofs.PropertyP
