/-
Solutions of a Cauchy-Riemann system on a half strip that are exponentially small decay
exponentially with all derivatives.
-/
import Canon.Lemmas.FloerAnalysis.CR.Space
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori
import Canon.Lemmas.FloerAnalysis.Transverse.LinearRegularity
import Canon.Lemmas.KnotContact.HalfPlane.StripBound
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Decay of derivatives at the end of a strip

A solution of a linear Cauchy-Riemann system on a half strip, with real values on the edges, is cut
off to a solution on the whole strip.  Regularity there bounds its derivatives, and a map that is
exponentially small and has bounded derivatives decays exponentially with all of them.

## Main results

* `ScaledHalfPlane.hasUniformDerivBounds_cutoff`: bounds for maps that are cut off.
* `ScaledHalfPlane.isExpDecaying_of_bounded`: the decay of maps with bounded derivatives.
* `ScaledHalfPlane.isExpDecaying_of_equation`: the decay of solutions.
-/

open Set Filter Topology
open scoped ContDiff
open KnotContact (endStrip IsExpDecaying)
open FloerAnalysis FloerAnalysis.Transverse HeegaardFloer

noncomputable section

namespace ScaledHalfPlane

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The coordinate `π (t + i s)` of the strip `0 ≤ im w ≤ π`. -/
def endCoord : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm).trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 Real.pi Real.pi_ne_zero))

/-- The real part runs with the time. -/
theorem endCoord_re (p : ℝ × ℝ) : (endCoord p).re = Real.pi * p.2 := by
  simp [endCoord, Units.smul_def]

/-- The imaginary part runs across the strip. -/
theorem endCoord_im (p : ℝ × ℝ) : (endCoord p).im = Real.pi * p.1 := by
  simp [endCoord, Units.smul_def]

/-- The coordinate maps the strip onto the strip `0 ≤ im w ≤ π`. -/
theorem endCoord_mem_iff {p : ℝ × ℝ} : endCoord p ∈ endStrip ↔ p ∈ strip := by
  have h := Real.pi_pos
  rw [endStrip, mem_ofPred_eq, endCoord_im, mul_nonneg_iff_of_pos_left h, mul_le_iff_le_one_right h]
  exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩

/-- The strip is the preimage of the strip `0 ≤ im w ≤ π`. -/
theorem preimage_endStrip : endCoord ⁻¹' endStrip = strip :=
  Set.ext fun _ => endCoord_mem_iff

/-- The derivatives in the coordinates of the strip. -/
theorem norm_iteratedFDerivWithin_endCoord_le (f : ℂ → F) (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ strip) :
    ‖iteratedFDerivWithin ℝ n (f ∘ endCoord) strip p‖ ≤
      ‖iteratedFDerivWithin ℝ n f endStrip (endCoord p)‖ *
        ‖(endCoord : ℝ × ℝ →L[ℝ] ℂ)‖ ^ n := by
  rw [← preimage_endStrip, endCoord.iteratedFDerivWithin_comp_right f
    KnotContact.uniqueDiffOn_endStrip (endCoord_mem_iff.2 hp)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq (by simp)

/-- The derivatives in the complex coordinate. -/
theorem norm_iteratedFDerivWithin_le_endCoord (f : ℂ → F) (n : ℕ) {w : ℂ} (hw : w ∈ endStrip) :
    ‖iteratedFDerivWithin ℝ n f endStrip w‖ ≤
      ‖iteratedFDerivWithin ℝ n (f ∘ endCoord) strip (endCoord.symm w)‖ *
        ‖(endCoord.symm : ℂ →L[ℝ] ℝ × ℝ)‖ ^ n := by
  have hp : endCoord.symm w ∈ strip := endCoord_mem_iff.1 (by rwa [endCoord.apply_symm_apply])
  have h := endCoord.symm.iteratedFDerivWithin_comp_right (f ∘ endCoord) TR.uniqueDiffOn_strip hp n
  rw [show (f ∘ endCoord) ∘ endCoord.symm = f by ext; simp,
    show endCoord.symm ⁻¹' strip = endStrip by
      ext z; rw [mem_preimage, ← endCoord_mem_iff, endCoord.apply_symm_apply]] at h
  rw [h]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq (by simp)

/-- A cut-off at the end `σ` of the strip: zero up to `T + 1` and one from `T + 2` on. -/
def endCutoff (σ T : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (σ * p.2 - T - 1)

/-- The cut-off is smooth. -/
theorem contDiff_endCutoff (σ T : ℝ) : ContDiff ℝ ∞ (endCutoff σ T) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The cut-off vanishes up to `T + 1`. -/
theorem endCutoff_eq_zero {σ T : ℝ} {p : ℝ × ℝ} (h : σ * p.2 ≤ T + 1) : endCutoff σ T p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off is one from `T + 2` on. -/
theorem endCutoff_eq_one {σ T : ℝ} {p : ℝ × ℝ} (h : T + 2 ≤ σ * p.2) : endCutoff σ T p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off is at most one. -/
theorem norm_endCutoff_le (σ T : ℝ) (p : ℝ × ℝ) : ‖endCutoff σ T p‖ ≤ 1 := by
  rw [endCutoff, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- A smooth map of an end of the strip that is cut off is smooth on the whole strip. -/
theorem contDiffOn_cutoff {σ T : ℝ} {f : ℝ × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f {p ∈ strip | T ≤ σ * p.2}) :
    ContDiffOn ℝ ∞ (fun p => endCutoff σ T p • f p) strip := fun p hp => by
  have hc : Continuous fun p : ℝ × ℝ => σ * p.2 := by fun_prop
  rcases lt_or_ge (σ * p.2) (T + 1) with h | h
  · refine (contDiffWithinAt_const (c := (0 : F))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt hc continuous_const).mem_nhds h)]
        with q hq
      rw [endCutoff_eq_zero (le_of_lt hq), zero_smul]
    · rw [endCutoff_eq_zero h.le, zero_smul]
  · refine (contDiff_endCutoff σ T).contDiffWithinAt.smul
      ((hf p ⟨hp, by linarith⟩).mono_of_mem_nhdsWithin ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const hc).mem_nhds (show T < σ * p.2 by linarith))] with q hq hq'
    exact ⟨hq, le_of_lt hq'⟩

/-- A map of an end of the strip that is smooth, and has bounded derivatives far out, has bounded
derivatives on the whole strip when it is cut off. -/
theorem hasUniformDerivBounds_cutoff {σ T : ℝ} (hσ : |σ| = 1) {f : ℝ × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f {p ∈ strip | T ≤ σ * p.2})
    (hb : ∀ n : ℕ, ∃ C R : ℝ, ∀ p ∈ strip, R ≤ σ * p.2 →
      ‖iteratedFDerivWithin ℝ n f strip p‖ ≤ C) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => fun p => endCutoff σ T p • f p) strip := by
  have hsm := contDiffOn_cutoff hf
  set u : ℝ × ℝ → F := fun p => endCutoff σ T p • f p
  have hc : Continuous fun p : ℝ × ℝ => σ * p.2 := by fun_prop
  refine ⟨fun _ => hsm.of_le le_rfl, fun n _ => ?_⟩
  obtain ⟨C, R, hC⟩ := hb n
  set N := |T| + |R| + 3
  obtain ⟨C₀, hC₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -N) (b := N))).exists_bound_of_continuousOn
    ((hsm.continuousOn_iteratedFDerivWithin (m := n) (by exact_mod_cast le_top)
      TR.uniqueDiffOn_strip).mono fun p hp => ⟨hp.1, mem_univ _⟩)
  refine ⟨max C₀ (max C 0), fun _ p hp => ?_⟩
  rcases le_or_gt |p.2| N with ht | ht
  · exact (hC₀ p ⟨hp.1, abs_le.1 ht⟩).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  rw [← one_mul |p.2|, ← hσ, ← abs_mul, lt_abs] at ht
  have h1 := neg_abs_le T
  have h2 := le_abs_self T
  have h3 := le_abs_self R
  have h4 := abs_nonneg R
  rcases ht with ht | ht
  · refine le_trans (le_of_eq ?_) ((hC p hp (by linarith)).trans (le_max_left _ _))
    have he : u =ᶠ[𝓝[strip] p] f := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const hc).mem_nhds (show T + 2 < σ * p.2 by linarith))] with q hq
      exact (congrArg (· • f q) (endCutoff_eq_one (le_of_lt hq))).trans (one_smul _ _)
    rw [he.iteratedFDerivWithin_eq (he.self_of_nhdsWithin hp)]
  · have he : u =ᶠ[𝓝[strip] p] fun _ => 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt hc continuous_const).mem_nhds (show σ * p.2 < T + 1 by linarith))] with q hq
      exact (congrArg (· • f q) (endCutoff_eq_zero (le_of_lt hq))).trans (zero_smul _ _)
    rw [he.iteratedFDerivWithin_eq (he.self_of_nhdsWithin hp)]
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    rw [iteratedFDerivWithin_fun_zero, Pi.zero_apply, norm_zero]

/-- A map of an end of the strip that is exponentially small and has bounded derivatives decays
exponentially with all derivatives. -/
theorem isExpDecaying_of_bounded {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) {v : ℂ → F}
    (hv : ContDiffOn ℝ ∞ v {x ∈ endStrip | R ≤ σ * x.re})
    (hb : ∀ n : ℕ, ∃ C N : ℝ, ∀ x ∈ endStrip, N ≤ σ * x.re →
      ‖iteratedFDerivWithin ℝ n v endStrip x‖ ≤ C)
    {δ M : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ x ∈ endStrip, R ≤ σ * x.re → ‖v x‖ ≤ M * Real.exp (-δ * (σ * x.re))) :
    IsExpDecaying σ v := by
  have hπ := Real.pi_pos
  obtain ⟨σ', hσ'⟩ : ∃ σ' : ℤˣ, ((σ' : ℤ) : ℝ) = σ := by
    rcases hσ with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  set T : ℝ := R / Real.pi with hT
  have hre : ∀ p : ℝ × ℝ, σ * (endCoord p).re = Real.pi * (σ * p.2) := fun p => by
    rw [endCoord_re]; ring
  have hTR : ∀ {p : ℝ × ℝ}, T ≤ σ * p.2 → R ≤ σ * (endCoord p).re := fun {p} h => by
    rw [hre, ← div_le_iff₀' hπ]; exact h
  have hus := hasUniformDerivBounds_cutoff hσ1 (f := v ∘ endCoord) (T := T)
    (hv.comp endCoord.contDiff.contDiffOn fun p hp => ⟨endCoord_mem_iff.2 hp.1, hTR hp.2⟩)
    fun n => by
      obtain ⟨C, N, h⟩ := hb n
      exact ⟨C * ‖(endCoord : (ℝ × ℝ) →L[ℝ] ℂ)‖ ^ n, N / Real.pi, fun p hp hN =>
        (norm_iteratedFDerivWithin_endCoord_le v n hp).trans (mul_le_mul_of_nonneg_right
          (h _ (endCoord_mem_iff.2 hp) (by rw [hre, ← div_le_iff₀' hπ]; exact hN)) (by positivity))⟩
  intro n
  have hend : HasBoundedDerivs ((v ∘ endCoord) ∘ endMap σ') (max (T + 2) 0) :=
    hasBoundedDerivs_congr (hasBoundedDerivs_end hus σ' (max (T + 2) 0)) fun p hp => by
      have h : T + 2 ≤ σ * (endMap σ' p).2 := by
        rw [endMap_apply, hσ', ← mul_assoc, hσ2, one_mul]
        exact (le_max_left _ _).trans hp.2
      exact ((congrArg (· • _) (endCutoff_eq_one h)).trans (one_smul _ _)).symm
  have habs : ∀ p : ℝ × ℝ, 0 ≤ σ * p.2 → |p.2| = σ * p.2 := fun p h => by
    rw [← abs_of_nonneg h, abs_mul, hσ1, one_mul]
  obtain ⟨ε, hε, C, N, h⟩ := exists_decay_end σ' hend (mul_pos hδ hπ) (C := M) (fun p hp hT => by
    rw [hσ'] at hT
    rw [habs p ((le_max_right _ _).trans hT)]
    refine (hsmall _ (endCoord_mem_iff.2 hp)
      (hTR (by linarith [(le_max_left _ _).trans hT]))).trans_eq ?_
    rw [hre]
    ring_nf) n
  refine ⟨ε / Real.pi, div_pos hε hπ, C * ‖(endCoord.symm : ℂ →L[ℝ] ℝ × ℝ)‖ ^ n,
    Real.pi * max N 0, fun w hw hR => ?_⟩
  obtain ⟨p, rfl⟩ := endCoord.surjective w
  have hp := endCoord_mem_iff.1 hw
  rw [hre] at hR ⊢
  have hR' := le_of_mul_le_mul_left hR hπ
  have h1 := h p hp (by rw [hσ']; exact (le_max_left _ _).trans hR')
  rw [habs p ((le_max_right _ _).trans hR')] at h1
  refine (norm_iteratedFDerivWithin_le_endCoord v n hw).trans ?_
  rw [endCoord.symm_apply_apply, show -(ε / Real.pi) * (Real.pi * (σ * p.2)) = -ε * (σ * p.2) by
    field_simp, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The real and the imaginary part of a vector bound it. -/
theorem norm_le_coordIm {d : ℕ} (v : Fin d → ℂ) :
    ‖v‖ ≤ 1 * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (-Complex.I • v)‖) := by
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h1 := norm_le_pi_norm (TorusChart.coordIm d v) i
  have h2 := norm_le_pi_norm (TorusChart.coordIm d (-Complex.I • v)) i
  have e1 : TorusChart.coordIm d v i = (v i).im := rfl
  have e2 : TorusChart.coordIm d (-Complex.I • v) i = -(v i).re := by
    change ((-Complex.I • v) i).im = _
    simp
  rw [e1, Real.norm_eq_abs] at h1
  rw [e2, Real.norm_eq_abs, abs_neg] at h2
  linarith [Complex.norm_le_abs_re_add_abs_im (v i)]

/-- **Decay.**  On a half strip a solution with real values on the edges that is exponentially
small, with an exponentially decaying right-hand side and a term of order zero with bounded
derivatives, decays exponentially with all derivatives. -/
theorem isExpDecaying_of_equation {d : ℕ} {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {S : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {g v : ℂ → Fin d → ℂ}
    (hS : ContDiffOn ℝ ∞ S {x ∈ endStrip | R ≤ σ * x.re})
    (hSb : ∀ n : ℕ, ∃ M, ∀ x ∈ endStrip, R < σ * x.re → ‖iteratedFDerivWithin ℝ n S endStrip x‖ ≤ M)
    (hg : IsExpDecaying σ g) (hg' : ContDiffOn ℝ ∞ g {x ∈ endStrip | R ≤ σ * x.re})
    (hv : ContDiffOn ℝ ∞ v {x ∈ endStrip | R ≤ σ * x.re})
    (hreal : ∀ x ∈ endStrip, R ≤ σ * x.re → x.im = 0 ∨ x.im = Real.pi → v x ∈ CR.realSubspace d)
    (heq : ∀ x ∈ endStrip, R < σ * x.re → fderivWithin ℝ v endStrip x 1 +
      Complex.I • fderivWithin ℝ v endStrip x Complex.I + S x (v x) = g x)
    {δ M : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ x ∈ endStrip, R ≤ σ * x.re → ‖v x‖ ≤ M * Real.exp (-δ * (σ * x.re))) :
    IsExpDecaying σ v := by
  have hπ := Real.pi_pos
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  set T : ℝ := R / Real.pi with hT
  have hre : ∀ p : ℝ × ℝ, σ * (endCoord p).re = Real.pi * (σ * p.2) := fun p => by
    rw [endCoord_re]; ring
  have hTR : ∀ {p : ℝ × ℝ}, T ≤ σ * p.2 → R ≤ σ * (endCoord p).re := fun {p} h => by
    rw [hre, ← div_le_iff₀' hπ]; exact h
  have hTR' : ∀ {p : ℝ × ℝ}, T < σ * p.2 → R < σ * (endCoord p).re := fun {p} h => by
    rw [hre, ← div_lt_iff₀' hπ]; exact h
  -- smoothness in the coordinates of the strip
  have hsm : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℂ → Y},
      ContDiffOn ℝ ∞ f {x ∈ endStrip | R ≤ σ * x.re} →
      ContDiffOn ℝ ∞ (f ∘ endCoord) {p ∈ strip | T ≤ σ * p.2} := fun hf =>
    hf.comp endCoord.contDiff.contDiffOn fun p hp => ⟨endCoord_mem_iff.2 hp.1, hTR hp.2⟩
  have hbd : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℂ → Y} {n : ℕ} {C N : ℝ},
      (∀ x ∈ endStrip, N ≤ σ * x.re → ‖iteratedFDerivWithin ℝ n f endStrip x‖ ≤ C) →
      ∃ C' N' : ℝ, ∀ p ∈ strip, N' ≤ σ * p.2 →
        ‖iteratedFDerivWithin ℝ n (f ∘ endCoord) strip p‖ ≤ C' := fun {Y _ _ f n C N} h =>
    ⟨C * ‖(endCoord : (ℝ × ℝ) →L[ℝ] ℂ)‖ ^ n, N / Real.pi, fun p hp hN =>
      (norm_iteratedFDerivWithin_endCoord_le f n hp).trans (mul_le_mul_of_nonneg_right
        (h _ (endCoord_mem_iff.2 hp) (by rw [hre, ← div_le_iff₀' hπ]; exact hN)) (by positivity))⟩
  have hsS := hsm hS
  have hsg := hsm hg'
  have hsv := hsm hv
  have hc : Continuous fun p : ℝ × ℝ => σ * p.2 := by fun_prop
  set χ : ℝ × ℝ → ℝ := endCutoff σ (T + 1) with hχ
  -- the derivative of the cut-off
  set χ' : ℝ × ℝ → ℝ := fun p => fderiv ℝ χ p (0, 1) with hχ'
  have hχs : ContDiff ℝ ∞ χ := contDiff_endCutoff _ _
  have hχ's : ContDiff ℝ ∞ χ' := (hχs.fderiv_right (by simp)).clm_apply contDiff_const
  have hχ1 : ∀ p, fderiv ℝ χ p (1, 0) = 0 := fun p => by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => σ * q.2 - (T + 1) - 1)
        (σ • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      ((hasFDerivAt_snd.const_mul σ).sub_const _).sub_const _
    have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (σ * p.2 - (T + 1) - 1)).hasDerivAt.comp_hasFDerivAt p h1
    rw [show fderiv ℝ χ p = _ from h2.fderiv]
    simp
  have hχ'0 : ∀ p : ℝ × ℝ, T + 3 < σ * p.2 → χ' p = 0 := fun p hp => by
    have he : χ =ᶠ[𝓝 p] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hp] with q hq
      exact endCutoff_eq_one (by linarith [show T + 3 < σ * q.2 from hq])
    change fderiv ℝ χ p (0, 1) = 0
    rw [he.fderiv_eq]
    simp
  -- the terms of the equation for the solution that is cut off
  set c : ℂ := -Real.pi * Complex.I with hc'
  set L : (Fin d → ℂ) →L[ℝ] Fin d → ℂ := c • ContinuousLinearMap.id ℝ (Fin d → ℂ) with hL
  have hB : HasUniformDerivBounds ⊤ (fun _ : Unit => fun p => endCutoff σ T p •
      (S ∘ endCoord) p) strip :=
    hasUniformDerivBounds_cutoff hσ1 hsS fun n => by
      obtain ⟨M, hM⟩ := hSb n
      exact hbd (N := R + 1) fun x hx hR => hM x hx (by linarith)
  have hG₁ : HasUniformDerivBounds ⊤ (fun _ : Unit => fun p => χ p • (g ∘ endCoord) p) strip :=
    hasUniformDerivBounds_cutoff hσ1 (hsg.mono fun p hp => ⟨hp.1, by linarith [hp.2]⟩) fun n => by
      obtain ⟨e, he, C, N, h⟩ := hg n
      refine hbd (N := max N 0) (C := |C|) fun x hx hR =>
        (h x hx ((le_max_left _ _).trans hR)).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 ?_))
      nlinarith [(le_max_right N 0).trans hR]
  have hG₂ : HasUniformDerivBounds ⊤ (fun _ : Unit => fun p => endCutoff σ T p •
      (χ' p • (v ∘ endCoord) p)) strip :=
    hasUniformDerivBounds_cutoff hσ1 (hχ's.contDiffOn.smul hsv) fun n => by
      refine ⟨0, T + 4, fun p hp hT4 => ?_⟩
      have he : (fun p => χ' p • (v ∘ endCoord) p) =ᶠ[𝓝[strip] p] fun _ => 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hc).mem_nhds
          (show T + 3 < σ * p.2 by linarith))] with q hq
        rw [hχ'0 q hq, zero_smul]
      rw [he.iteratedFDerivWithin_eq (he.self_of_nhdsWithin hp), iteratedFDerivWithin_fun_zero,
        Pi.zero_apply, norm_zero]
  have hs := TR.uniqueDiffOn_strip
  set u : ℝ × ℝ → Fin d → ℂ := fun p => χ p • (v ∘ endCoord) p with hu
  have hB' := hB.clm_comp (ContinuousLinearMap.compL ℝ _ _ _ L) hs
  have hG := (hG₁.clm_comp L hs).sub (hG₂.clm_comp
    (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) hs) hs
  have hvp : ∀ {p : ℝ × ℝ}, p ∈ strip → T ≤ σ * p.2 →
      ‖(v ∘ endCoord) p‖ ≤ M * Real.exp (-(δ * Real.pi) * (σ * p.2)) := fun {p} hp hT => by
    refine (hsmall _ (endCoord_mem_iff.2 hp) (hTR hT)).trans_eq ?_
    rw [hre]
    ring_nf
  have hM : ∀ p ∈ strip, ‖u p‖ ≤ |M| * Real.exp (-(δ * Real.pi) * T) := fun p hp => by
    rcases le_or_gt (σ * p.2) (T + 2) with h | h
    · rw [show u p = 0 from
        (congrArg (· • _) (endCutoff_eq_zero (by linarith))).trans (zero_smul _ _), norm_zero]
      positivity
    · refine (norm_smul_le _ _).trans ((mul_le_mul (norm_endCutoff_le _ _ p) (hvp hp (by linarith))
        (norm_nonneg _)
        zero_le_one).trans ?_)
      rw [one_mul]
      exact mul_le_mul (le_abs_self M) (Real.exp_le_exp.2 (by nlinarith [mul_pos hδ hπ]))
        (Real.exp_pos _).le (abs_nonneg M)
  have hus : HasUniformDerivBounds ⊤ (fun _ : Unit => u) strip := by
    have husm : ContDiffOn ℝ ∞ u strip :=
      contDiffOn_cutoff (hsv.mono fun p hp => ⟨hp.1, by linarith [hp.2]⟩)
    refine hasUniformDerivBounds_of_linear_equation (TorusChart.coordIm d)
      (J := fun _ => -Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ))
      (.of_const (C := ‖-Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)‖) fun _ => le_rfl)
      hB' hG (fun p _ v => ?_) (k := 1) (fun p _ _ v => norm_le_coordIm v) hM
      husm.continuousOn (husm.mono openStrip_subset_strip) (fun z hz => ?_) fun t => ?_
    · simp [smul_smul]
    · have hzs := openStrip_subset_strip hz
      rcases lt_or_ge (σ * z.2) (T + 2) with h | h
      · have h0 : χ =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with q hq
          exact endCutoff_eq_zero (by linarith [show σ * q.2 < T + 2 from hq])
        have he : u =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [h0] with q hq
          rw [hu]
          exact (congrArg (· • _) hq).trans (zero_smul _ _)
        have h1 : χ' z = 0 := by
          change fderiv ℝ χ z (0, 1) = 0
          rw [h0.fderiv_eq]
          simp
        rw [he.fderiv_eq, he.self_of_nhds, h0.self_of_nhds, h1]
        simp
      · set w := endCoord z with hw
        have hwi : endStrip ∈ 𝓝 w := by
          have ho : IsOpen {y : ℂ | 0 < y.im ∧ y.im < Real.pi} :=
            (isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const)
          refine mem_of_superset (ho.mem_nhds ⟨?_, ?_⟩) fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩
          · rw [hw, endCoord_im]
            exact mul_pos hπ hz.1.1
          · rw [hw, endCoord_im]
            exact mul_lt_of_lt_one_right hπ hz.1.2
        have hdv : DifferentiableAt ℝ v w :=
          ((hv.differentiableOn (by simp)).differentiableAt (by
            filter_upwards [hwi, (isOpen_lt continuous_const
              (continuous_const.mul Complex.continuous_re)).mem_nhds
              (hTR' (show T < σ * z.2 by linarith))] with y hy hy'
            exact ⟨hy, le_of_lt hy'⟩))
        have hdu := (hχs.differentiable (by simp) z).hasFDerivAt.smul
          (hdv.hasFDerivAt.comp z endCoord.hasFDerivAt)
        have e1 : endCoord ((1 : ℝ), (0 : ℝ)) = Real.pi • Complex.I := by
          apply Complex.ext <;> simp [endCoord_re, endCoord_im]
        have e2 : endCoord ((0 : ℝ), (1 : ℝ)) = Real.pi • (1 : ℂ) := by
          apply Complex.ext <;> simp [endCoord_re, endCoord_im]
        have hq := heq w (endCoord_mem_iff.2 hzs) (hTR' (by linarith))
        rw [fderivWithin_of_mem_nhds hwi] at hq
        rw [show fderiv ℝ u z = _ from hdu.fderiv, endCutoff_eq_one (by linarith)]
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e1, e2, hχ1, map_smul,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.id_apply, one_smul, zero_smul,
          Function.comp_apply]
        rw [← hq]
        change χ z • Real.pi • fderiv ℝ v w Complex.I + 0 + -Complex.I • (χ z • Real.pi •
          fderiv ℝ v w 1 + χ' z • v w) + c • S w (χ z • v w) = χ z • c • (fderiv ℝ v w 1 +
            Complex.I • fderiv ℝ v w Complex.I + S w (v w)) - χ' z • Complex.I • v w
        rw [map_smul]
        funext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Complex.real_smul,
          smul_eq_mul, hc']
        linear_combination (χ z * Real.pi * fderiv ℝ v w Complex.I i) * Complex.I_sq
    · have hb : ∀ s : ℝ, s = 0 ∨ s = 1 → TorusChart.coordIm d (u (s, t)) = 0 := fun s hs => by
        rcases le_or_gt (σ * t) (T + 2) with h | h
        · rw [show u (s, t) = 0 from (congrArg (· • _) (endCutoff_eq_zero
            (show σ * t ≤ T + 1 + 1 by linarith))).trans (zero_smul _ _), map_zero]
        · have hm := hreal (endCoord (s, t)) (endCoord_mem_iff.2 ⟨by
              rcases hs with rfl | rfl <;> simp, mem_univ _⟩) (hTR (show T ≤ σ * t by linarith)) (by
              rcases hs with rfl | rfl <;> simp [endCoord_im])
          rw [hu]
          change TorusChart.coordIm d (χ (s, t) • v (endCoord (s, t))) = 0
          rw [map_smul, TorusChart.coordIm_eq_zero_iff.2 hm, smul_zero]
      exact ⟨hb 0 (Or.inl rfl), hb 1 (Or.inr rfl)⟩
  -- the derivatives at the end
  refine isExpDecaying_of_bounded hσ hv (fun n => ?_) hδ hsmall
  obtain ⟨C, hC⟩ := hus.2 n le_top
  refine ⟨C * ‖(endCoord.symm : ℂ →L[ℝ] ℝ × ℝ)‖ ^ n, Real.pi * (T + 4), fun w hw hR => ?_⟩
  obtain ⟨p, rfl⟩ := endCoord.surjective w
  have hp := endCoord_mem_iff.1 hw
  rw [hre] at hR
  have he : u =ᶠ[𝓝[strip] p] v ∘ endCoord := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hc).mem_nhds
      (show T + 3 < σ * p.2 by linarith [le_of_mul_le_mul_left hR hπ]))] with q hq
    exact (congrArg (· • (v ∘ endCoord) q) (endCutoff_eq_one
      (by linarith [show T + 3 < σ * q.2 from hq]))).trans (one_smul _ _)
  refine (norm_iteratedFDerivWithin_le_endCoord v n hw).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [endCoord.symm_apply_apply, ← he.iteratedFDerivWithin_eq (he.self_of_nhdsWithin hp)]
  exact hC () p hp

end ScaledHalfPlane

end
