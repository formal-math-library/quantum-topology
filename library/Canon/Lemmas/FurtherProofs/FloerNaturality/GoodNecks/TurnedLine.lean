/-
Functionals that annihilate the range of the linearised equation, on a line with turned edges.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.BlockEquation
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.TurnedEdges
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# A line with turned edges

Let `H` embed the functions on the strip in the sections, with `H i` real on the edge `s = 0` and
`H 1` real on the edge `s = 1`, and let the linearised equation at a disc be `∂/∂s + i ∂/∂t` on the
image.  The latter is onto for functions imaginary on the first edge and real on the second.  So a
functional that annihilates the range of the linearised equation kills the line.

## Main results

* `FurtherProofs.FloerNaturality.killsBlock_of_turnedLine`
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A functional vanishes on a class if it does so on classes near it, measured by a class. -/
theorem apply_toLp_eq_zero {α E G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {l : Lp E p μ →L[ℝ] ℝ} {f : α → E} (hf : MemLp f p μ) {b : α → G} (hb : MemLp b p μ)
    (h : ∀ ε > 0, ∃ (f' : α → E) (hf' : MemLp f' p μ), l (hf'.toLp _) = 0 ∧
      ∀ᵐ a ∂μ, ‖f a - f' a‖ ≤ ε * ‖b a‖) : l (hf.toLp _) = 0 := by
  refine abs_eq_zero.1 ((abs_nonneg _).antisymm' (le_of_forall_pos_le_add fun δ hδ => ?_))
  obtain ⟨f', hf', h0, hn⟩ := h (δ / (‖l‖ * ‖hb.toLp‖ + 1)) (by positivity)
  rw [zero_add, ← sub_zero (l (hf.toLp _)), ← h0, ← map_sub]
  refine (l.le_opNorm _).trans ?_
  have h1 : ‖hf.toLp - hf'.toLp‖ ≤ δ / (‖l‖ * ‖hb.toLp‖ + 1) * ‖hb.toLp‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub hf.toLp hf'.toLp, hf.coeFn_toLp, hf'.coeFn_toLp, hb.coeFn_toLp, hn]
      with a e₁ e₂ e₃ e₄ e₅
    rwa [e₁, Pi.sub_apply, e₂, e₃, e₄]
  calc ‖l‖ * ‖hf.toLp - hf'.toLp‖ ≤ ‖l‖ * (δ / (‖l‖ * ‖hb.toLp‖ + 1) * ‖hb.toLp‖) := by gcongr
    _ = δ * ((‖l‖ * ‖hb.toLp‖) / (‖l‖ * ‖hb.toLp‖ + 1)) := by ring
    _ ≤ δ := mul_le_of_le_one_right hδ.le (div_le_one_of_le₀ (by linarith) (by positivity))

section Sections

variable {d : ℕ} {p : ℝ≥0∞}

/-- A map that is continuous on the strip, of class `C¹` inside and real on the edges is a section
when its jet is in `L^p`. -/
theorem exists_section_of_memLp [Fact (1 ≤ p)] {f : ℝ × ℝ → Fin d → ℂ}
    (hf : ContinuousOn f strip) (hfd : ContDiffOn ℝ 1 f openStrip)
    (h0 : ∀ t, f (0, t) ∈ realVectors d) (h1 : ∀ t, f (1, t) ∈ realVectors d)
    (hm : MemLp (fun q => (f q, fderiv ℝ f q (1, 0), fderiv ℝ f q (0, 1))) p
      (volume.restrict strip)) :
    ∃ η : StripSections d p, ⇑(CR.jet η) =ᵐ[volume.restrict strip]
      fun q => (f q, fderiv ℝ f q (1, 0), fderiv ℝ f q (0, 1)) := by
  have he := hm.coeFn_toLp
  have hfd' : ContDiffOn ℝ 1 f (interior strip) := hfd.mono CR.interior_strip.le
  refine ⟨⟨hm.toLp _, ⟨?_, ?_⟩, f, hf, he.mono fun q hq => congrArg Prod.fst hq,
    fun t => ⟨h0 t, h1 t⟩⟩, he⟩
  · exact (hasWeakPartial_fderiv hfd').congr (he.mono fun q hq => (congrArg Prod.fst hq).symm)
      (he.mono fun q hq => (congrArg (fun j => j.2.1) hq).symm)
  · exact (hasWeakPartial_fderiv hfd').congr (he.mono fun q hq => (congrArg Prod.fst hq).symm)
      (he.mono fun q hq => (congrArg (fun j => j.2.2) hq).symm)

/-- The image of a smooth function that vanishes at the ends of the strip has its jet in `L^p`. -/
theorem memLp_jet_line {H : ℝ × ℝ → ℂ →L[ℝ] (Fin d → ℂ)} {C T : ℝ}
    (hC : ∀ q ∈ strip, ‖H q‖ ≤ C) (hsm : ContDiffOn ℝ ∞ H openStrip)
    (hd : MemLp (fderiv ℝ H) p (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Icc (-T) T)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsU : strip ⊆ U) {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hT : ∀ q : ℝ × ℝ, T < |q.2| → f q = 0) :
    MemLp (fun q => (H q (f q), fderiv ℝ (fun q => H q (f q)) q (1, 0),
      fderiv ℝ (fun q => H q (f q)) q (0, 1))) p (volume.restrict strip) := by
  set S : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Icc (-T) T
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-T) T
  set ζ : ℝ × ℝ → Fin d → ℂ := fun q => H q (f q) with hζ
  have hSm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Icc
  have hSs : S ⊆ openStrip := prod_mono Subset.rfl (subset_univ _)
  have hSK : S ⊆ K := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKU : K ⊆ U := (prod_mono Subset.rfl (subset_univ _)).trans hsU
  have hζs : ContDiffOn ℝ ∞ ζ openStrip :=
    hsm.clm_apply (hf.mono (openStrip_subset_strip.trans hsU))
  obtain ⟨M₀, h₀⟩ := hKc.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
  obtain ⟨M₁, h₁⟩ := hKc.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  have hfin : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict S) :=
    isFiniteMeasure_restrict.2 ((measure_mono hSK).trans_lt hKc.measure_lt_top).ne
  have hj : MemLp (fun q => (ζ q, fderiv ℝ ζ q (1, 0), fderiv ℝ ζ q (0, 1))) p
      (volume.restrict S) := by
    have hd' : MemLp (fun q => ‖fderiv ℝ H q‖) p (volume.restrict S) :=
      MemLp.norm (E := ℝ × ℝ →L[ℝ] ℂ →L[ℝ] Fin d → ℂ) hd
    refine MemLp.mono' ((memLp_const (C * M₀ + C * M₁)).add (hd'.const_mul M₀)) ?_ ?_
    · have hdc := hζs.continuousOn_fderiv_of_isOpen isOpen_openStrip (by simp)
      exact ((hζs.continuousOn.prodMk ((hdc.clm_apply continuousOn_const).prodMk
        (hdc.clm_apply continuousOn_const))).mono hSs).aestronglyMeasurable hSm
    · filter_upwards [ae_restrict_mem hSm] with q hq
      have hqs := openStrip_subset_strip (hSs hq)
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC q hqs)
      have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (h₀ q (hSK hq))
      have hM1 : 0 ≤ M₁ := (norm_nonneg _).trans (h₁ q (hSK hq))
      have hder : fderiv ℝ ζ q = _ :=
        (((hsm.contDiffAt (isOpen_openStrip.mem_nhds (hSs hq))).differentiableAt
          (by simp)).hasFDerivAt.clm_apply ((hf.contDiffAt
            (hU.mem_nhds (hsU hqs))).differentiableAt (by simp)).hasFDerivAt).fderiv
      have hv : ∀ v : ℝ × ℝ, ‖v‖ = 1 → ‖fderiv ℝ ζ q v‖ ≤ C * M₁ + M₀ * ‖fderiv ℝ H q‖ :=
        fun v hv => by
          rw [hder]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine ((H q).le_opNorm _).trans (mul_le_mul (hC q hqs) ?_ (norm_nonneg _) hC0)
            simpa [hv] using ((fderiv ℝ f q).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (h₁ q (hSK hq)) (norm_nonneg v))
          · refine ((fderiv ℝ H q v).le_opNorm _).trans ?_
            rw [mul_comm]
            refine mul_le_mul (h₀ q (hSK hq)) ?_ (norm_nonneg _) hM0
            simpa [hv] using (fderiv ℝ H q).le_opNorm v
      have hz : ‖ζ q‖ ≤ C * M₀ := ((H q).le_opNorm _).trans
        (mul_le_mul (hC q hqs) (h₀ q (hSK hq)) (norm_nonneg _) hC0)
      have h2 : 0 ≤ M₀ * ‖fderiv ℝ H q‖ := by positivity
      have h3 : 0 ≤ C * M₀ := by positivity
      have h4 : 0 ≤ C * M₁ := by positivity
      simp only [Pi.add_apply]
      exact norm_prod_le_iff.2 ⟨by linarith, norm_prod_le_iff.2
        ⟨by linarith [hv (1, 0) (by simp [Prod.norm_def])],
          by linarith [hv (0, 1) (by simp [Prod.norm_def])]⟩⟩
  refine (((memLp_indicator_iff_restrict hSm).2 hj).restrict strip).ae_eq ?_
  filter_upwards [ae_mem_openStrip] with q hq
  by_cases hqS : q ∈ S
  · rw [indicator_of_mem hqS]
  · have hqT : T < |q.2| := not_le.1 fun h => hqS ⟨hq.1, abs_le.1 h⟩
    have h0 : ζ =ᶠ[𝓝 q] 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).mem_nhds
        hqT] with y hy
      simp [hζ, hT y hy]
    have h2 : H q (f q) = 0 := h0.self_of_nhds
    rw [indicator_of_notMem hqS, h0.fderiv_eq, h2]
    simp [Prod.mk_zero_zero]

end Sections

section Diagram

variable {D : PointedDiagram} {A : AnalyticData D} {J : A.PathsOf} {x y : D.Generator}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R : ℝ} {ξ : StripSections D.d p} {l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}

/-- **A functional that annihilates the range of the linearised equation kills a line with turned
edges.** -/
theorem killsBlock_of_turnedLine (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsDisc A J x y u)
    (hΦ : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hsec : IsSectionOf Φ ρ ξ u) (hl : ∀ ξ', l (linearisation Φ J.1 ξ ξ') = 0)
    {H : ℝ × ℝ → ℂ →L[ℝ] (Fin D.d → ℂ)} (hH : ContinuousOn H strip) {C : ℝ}
    (hC : ∀ q ∈ strip, ‖H q‖ ≤ C) (hsm : ContDiffOn ℝ ∞ H openStrip)
    (hd : ∀ T : ℝ, MemLp (fderiv ℝ H) p (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Icc (-T) T)))
    (h0 : ∀ t, H (0, t) Complex.I ∈ realVectors D.d) (h1 : ∀ t, H (1, t) 1 ∈ realVectors D.d)
    {E : Set (ℝ × ℝ)} (hE : volume E = 0)
    (heq : ∀ q ∈ openStrip \ E, ∀ g : ℝ × ℝ → ℂ, DifferentiableAt ℝ g q →
      fderiv ℝ (frameExpr Φ J.1 q)
          (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1))
          (H q (g q), fderiv ℝ (fun q => H q (g q)) q (1, 0),
            fderiv ℝ (fun q => H q (g q)) q (0, 1)) =
        H q (fderiv ℝ g q (1, 0) + Complex.I * fderiv ℝ g q (0, 1)))
    {q : ℝ × ℝ} (hq : q ∈ openStrip) : KillsBlock l H q := by
  -- The functional on the images of the functions that vanish at the ends.
  have key : ∀ (f : ℝ × ℝ → ℂ) (U : Set (ℝ × ℝ)) (T : ℝ), IsOpen U → strip ⊆ U →
      ContDiffOn ℝ ∞ f U → (∀ q : ℝ × ℝ, T < |q.2| → f q = 0) → (∀ t : ℝ, (f (0, t)).re = 0) →
      (∀ t : ℝ, (f (1, t)).im = 0) → ∃ hm : MemLp (fun q => H q (fderiv ℝ f q (1, 0) +
        Complex.I * fderiv ℝ f q (0, 1))) p (volume.restrict strip), l (hm.toLp _) = 0 := by
    intro f U T hU hsU hf hT hf0 hf1
    have hζ0 : ∀ t, H (0, t) (f (0, t)) ∈ realVectors D.d := fun t k => by
      rw [show f (0, t) = (f (0, t)).im • Complex.I from Complex.ext (by simp [hf0]) (by simp),
        map_smul]
      simp [h0 t k]
    have hζ1 : ∀ t, H (1, t) (f (1, t)) ∈ realVectors D.d := fun t k => by
      rw [show f (1, t) = (f (1, t)).re • (1 : ℂ) from Complex.ext (by simp) (by simp [hf1]),
        map_smul]
      simp [h1 t k]
    obtain ⟨η, hη⟩ := exists_section_of_memLp (hH.clm_apply (hf.continuousOn.mono hsU))
      ((hsm.clm_apply (hf.mono (openStrip_subset_strip.trans hsU))).of_le (by simp)) hζ0 hζ1
      (memLp_jet_line hC hsm (hd T) hU hsU hf hT)
    have hae : ⇑(linearisation Φ J.1 ξ η) =ᵐ[volume.restrict strip] fun q =>
        H q (fderiv ℝ f q (1, 0) + Complex.I * fderiv ℝ f q (0, 1)) := by
      filter_upwards [linearisation_ae hp hp' hu hΦ hsec η, hη, ae_mem_openStrip,
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hE)] with q e₁ e₂ hq hqE
      rw [e₁, e₂]
      exact heq q ⟨hq, hqE⟩ f ((hf.contDiffAt (hU.mem_nhds
        (hsU (openStrip_subset_strip hq)))).differentiableAt (by simp))
    exact ⟨(Lp.memLp _).ae_eq hae,
      (congrArg l (Lp.ext ((MemLp.coeFn_toLp _).trans hae.symm))).trans (hl η)⟩
  -- The functional on the images of the smooth functions with compact support.
  have hsmooth : ∀ h : ℝ × ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ openStrip →
      ∀ hm : MemLp (fun q => H q (h q)) p (volume.restrict strip), l (hm.toLp _) = 0 := by
    intro h hh hc hs hm
    obtain ⟨g, U, hU, hsU, hg, hgh, hg0, hg1, C', k, hk, hgk⟩ := exists_turnedSolution hh hc hs
    have hG : MemLp (fun q => H q (Complex.I * g q)) p (volume.restrict strip) := by
      refine (memLp_exp_decay (zero_lt_one.trans_le Fact.out).ne' hp' (C * C') hk).mono'
        (CR.aestronglyMeasurable_strip (hH.clm_apply
          (continuousOn_const.mul (hg.continuousOn.mono hsU))))
        (CR.ae_mem_strip.mono fun q hq => ?_)
      refine ((H q).le_opNorm _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, mul_assoc]
      exact mul_le_mul (hC q hq) (hgk q hq) (norm_nonneg _) ((norm_nonneg _).trans (hC q hq))
    refine apply_toLp_eq_zero hm hG fun ε hε => ?_
    set χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    obtain ⟨M, hM⟩ := (χ.hasCompactSupport.deriv).exists_bound_of_continuous
      ((χ.contDiff (n := 1)).continuous_deriv le_rfl)
    obtain ⟨R₀, hR₀⟩ := hc.isCompact.exists_bound_of_continuousOn
      (continuous_snd (X := ℝ) (Y := ℝ)).continuousOn
    set r : ℝ := max 1 (max R₀ (M / ε))
    have hr : 0 < r := one_pos.trans_le (le_max_left _ _)
    set f : ℝ × ℝ → ℂ := fun q => χ (q.2 / r) • g q with hf
    have hχ : ContDiff ℝ ∞ fun q : ℝ × ℝ => χ (q.2 / r) :=
      χ.contDiff.comp (contDiff_snd.div_const r)
    have hrT : ∀ q : ℝ × ℝ, 2 * r < |q.2| → f q = 0 := fun q hq => by
      have h2 : χ (q.2 / r) = 0 := χ.zero_of_le_dist (by
        rw [Real.dist_0_eq_abs, abs_div, abs_of_pos hr]
        exact (le_div_iff₀ hr).2 hq.le)
      simp [hf, h2]
    obtain ⟨hm', h0'⟩ := key f U (2 * r) hU hsU (hχ.contDiffOn.smul hg) hrT
      (fun t => by simp [hf, hg0]) (fun t => by simp [hf, hg1])
    refine ⟨_, hm', h0', ae_mem_openStrip.mono fun q hq => ?_⟩
    have hqU := hU.mem_nhds (hsU (openStrip_subset_strip hq))
    have hd1 : HasFDerivAt (fun q : ℝ × ℝ => χ (q.2 / r))
        ((deriv χ (q.2 / r) * r⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 / r) (r⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        simpa only [div_eq_mul_inv] using (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul_const r⁻¹
      rw [mul_smul]
      exact HasDerivAt.comp_hasFDerivAt (h₂ := χ) q
        ((χ.contDiff (n := 1)).differentiable one_ne_zero (q.2 / r)).hasDerivAt h2
    have hd2 : fderiv ℝ f q = _ :=
      (hd1.smul ((hg.contDiffAt hqU).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hχh : χ (q.2 / r) • h q = h q := by
      by_cases hqh : q ∈ tsupport h
      · rw [χ.one_of_mem_closedBall, one_smul]
        rw [mem_closedBall, Real.dist_0_eq_abs, abs_div, abs_of_pos hr]
        exact div_le_one_of_le₀ ((hR₀ q hqh).trans ((le_max_left _ _).trans (le_max_right _ _)))
          hr.le
      · rw [image_eq_zero_of_notMem_tsupport hqh, smul_zero]
    have hdbar : fderiv ℝ f q (1, 0) + Complex.I * fderiv ℝ f q (0, 1) =
        h q + (deriv χ (q.2 / r) * r⁻¹) • (Complex.I * g q) := by
      rw [← hχh, ← hgh q hq, hd2]
      simp
      ring
    rw [hdbar, map_add, map_smul, sub_add_cancel_left, norm_neg, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_mul, norm_inv, Real.norm_of_nonneg hr.le, ← div_eq_mul_inv, div_le_iff₀ hr]
    exact (hM _).trans ((div_le_iff₀' hε).1 ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨openStrip, isOpen_openStrip.mem_nhds hq, fun f hf hc hs hm => ?_⟩
  refine apply_toLp_eq_zero hm (b := (tsupport f).indicator fun _ => C) ?_ fun ε hε => ?_
  · exact memLp_indicator_const p (isClosed_tsupport f).measurableSet C
      (.inr ((Measure.restrict_apply_le _ _).trans_lt hc.isCompact.measure_lt_top).ne)
  obtain ⟨h, hh, hfh, hsupp⟩ := hf.exists_contDiff_approx ⊤ (ε := fun _ => ε) continuous_const
    fun _ => hε
  have hch : HasCompactSupport h := hc.mono hsupp
  have hm' : MemLp (fun q => H q (h q)) p (volume.restrict strip) :=
    ((hh.continuous.memLp_of_hasCompactSupport hch).restrict strip).of_le_mul
      (CR.aestronglyMeasurable_strip (hH.clm_apply hh.continuous.continuousOn))
      (CR.ae_mem_strip.mono fun q hq => (H q).le_of_opNorm_le (hC q hq) _)
  refine ⟨_, hm', hsmooth h hh hch ((closure_mono hsupp).trans hs) hm',
    CR.ae_mem_strip.mono fun q hq => ?_⟩
  rw [← map_sub]
  by_cases hqf : q ∈ tsupport f
  · rw [indicator_of_mem hqf, mul_comm]
    refine (H q).le_of_opNorm_le_of_le ((hC q hq).trans (le_abs_self C)) ?_
    rw [← dist_eq_norm, dist_comm]
    exact (hfh q).le
  · have h2 : h q = 0 := image_eq_zero_of_notMem_tsupport fun h => hqf (closure_mono hsupp h)
    rw [image_eq_zero_of_notMem_tsupport hqf, h2, sub_self, map_zero, norm_zero]
    positivity

end Diagram

end FurtherProofs.FloerNaturality

end
