/-
Upright ribbons over the zero sets of functions that increase along vertical lines.
-/
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.ZeroSetFamily
import Canon.Lemmas.FurtherNotions.KirbySteps.ChartIsotopy
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Complex.Basic

/-!
# Moving upright ribbons

A framed link is in a chart an upright ribbon over the zero set of a function of the plane that
increases along vertical lines, and an upright annulus.  If another such function has the same signs
outside a compact set that does not meet the circle, the ribbon is moved to its zero set.

## Main definitions

* `FurtherNotions.KirbyErase.IsRising`: the functions.

## Main results

* `FurtherNotions.KirbyErase.exists_isotopicB_rising`
-/

open Set Function Metric Complex Manifold Skein RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyErase

/-- A smooth function of the plane whose derivative along vertical lines is positive. -/
structure IsRising (G : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ G
  pos : ∀ z, 0 < fderiv ℝ G z I

variable {G₀ G₁ : ℂ → ℝ} {β f : ℝ → ℝ}

/-- The height above the graph of a smooth function is a rising function. -/
theorem isRising_im_sub (hf : ContDiff ℝ ∞ f) : IsRising fun z => z.im - f z.re := by
  refine ⟨imCLM.contDiff.sub (hf.comp reCLM.contDiff), fun z => ?_⟩
  have h1 : HasFDerivAt (fun w : ℂ => w.im - f w.re) _ z := imCLM.hasFDerivAt.sub
    ((hf.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z reCLM.hasFDerivAt)
  rw [h1.fderiv]
  simp

/-- Mixtures of rising functions, with weights that depend on the abscissa, are rising. -/
theorem IsRising.mix (h₀ : IsRising G₀) (h₁ : IsRising G₁) (hβ : ContDiff ℝ ∞ β)
    (hβ0 : ∀ x, 0 ≤ β x) (hβ1 : ∀ x, β x ≤ 1) :
    IsRising fun z => (1 - β z.re) * G₀ z + β z.re * G₁ z := by
  have hβr : ContDiff ℝ ∞ fun z : ℂ => β z.re := hβ.comp reCLM.contDiff
  refine ⟨((contDiff_const.sub hβr).mul h₀.contDiff).add (hβr.mul h₁.contDiff), fun z => ?_⟩
  have h1 : HasFDerivAt (fun w : ℂ => β w.re) _ z :=
    (hβ.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => (1 - β w.re) * G₀ w + β w.re * G₁ w) _ z :=
    ((h1.const_sub 1).mul (h₀.contDiff.differentiable (by simp) z).hasFDerivAt).add
      (h1.mul (h₁.contDiff.differentiable (by simp) z).hasFDerivAt)
  rw [h2.fderiv]
  have h3 := h₀.pos z
  have h4 := h₁.pos z
  have h5 : 0 < (1 - β z.re) * fderiv ℝ G₀ z I + β z.re * fderiv ℝ G₁ z I := by
    rcases (hβ0 z.re).eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_pos h h4, mul_nonneg (sub_nonneg.2 (hβ1 z.re)) h3.le]
  simpa using h5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {q : ℂ × ℝ → M} {U K : Set ℂ} {δ ε ρ : ℝ}

/-- **Moving upright ribbons.**  The signs of `G₀` and `G₁` differ only in a compact set outside the
disc of radius `ρ`.  Then the upright ribbon over the zero set of `G₀` is moved to the one over the
zero set of `G₁`, and the annulus over the circle of radius `ρ` does not move. -/
theorem exists_isotopicB_rising (h₀ : IsRising G₀) (h₁ : IsRising G₁) (hU : IsOpen U)
    (hq : ∀ p ∈ U ×ˢ Ioo (-δ) δ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) J ∞ q p)
    (hi : InjOn q (U ×ˢ Ioo (-δ) δ)) (hε : 0 < ε) (hεδ : ε < δ) (hK : IsCompact K)
    (hKU : ∀ z ∈ K, ρ ≤ ‖z‖ → z ∈ U)
    (hG : ∀ z, G₀ z * G₁ z ≤ 0 → ρ < ‖z‖ ∧ (z ∈ K ∨ G₀ z = 0 ∧ G₁ z = 0)) {L : FramedLink J M}
    (hL : ∀ p ∈ U ×ˢ Ioo (-δ) δ, q p ∈ (L : Set M) ↔ |p.2| ≤ ε ∧ (‖p.1‖ = ρ ∨ G₀ p.1 = 0)) :
    ∃ L' : FramedLink J M, L.IsotopicB L' ∧
      (∀ p ∈ U ×ˢ Ioo (-δ) δ, q p ∈ (L' : Set M) ↔ |p.2| ≤ ε ∧ (‖p.1‖ = ρ ∨ G₁ p.1 = 0)) ∧
      ∀ x ∉ q '' (U ×ˢ Ioo (-δ) δ), x ∈ (L' : Set M) ↔ x ∈ (L : Set M) := by
  have hO : IsOpen (U ∩ {z : ℂ | ρ < ‖z‖}) := hU.inter (isOpen_lt continuous_const continuous_norm)
  have hC : IsCompact (K ∩ {z | G₀ z * G₁ z ≤ 0}) := hK.inter_right
    (isClosed_le (h₀.contDiff.continuous.mul h₁.contDiff.continuous) continuous_const)
  obtain ⟨Θ, hΘ, hΘG⟩ := exists_isSupportedFamily_zeroSet
    (G := fun t z => (1 - t) * G₀ z + t * G₁ z)
    (((contDiff_const.sub contDiff_fst).mul (h₀.contDiff.comp contDiff_snd)).add
      (contDiff_fst.mul (h₁.contDiff.comp contDiff_snd))) hO hC
    (fun z hz => ⟨hKU z hz.1 (hG z hz.2).1.le, (hG z hz.2).1⟩)
    (fun t ht z hz => by
      have h1 : G₀ z * G₁ z ≤ 0 := by
        by_contra! h2
        have h3 : (1 - t) * (G₀ z * G₀ z) + t * (G₀ z * G₁ z) = 0 := by
          linear_combination G₀ z * hz
        have h4 := mul_nonneg (sub_nonneg.2 ht.2) (mul_self_nonneg (G₀ z))
        rcases ht.1.eq_or_lt with h5 | h5
        · rw [← h5, sub_zero, one_mul, zero_mul, add_zero] at h3
          simp [mul_self_eq_zero.1 h3] at h2
        · linarith [mul_pos h5 h2]
      rcases (hG z h1).2 with h2 | ⟨h2, h3⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr fun s => by rw [h2, h3]; ring) (v := fun _ => I) contDiff_const
    fun t ht z hz _ => ((h₀.mix h₁ (β := fun _ => t) contDiff_const (fun _ => ht.1)
      fun _ => ht.2).pos z).ne'
  obtain ⟨r, hr, hrδ⟩ := exists_between hεδ
  have hΘ' := hΘ.fibre_fst (β := fun y => 1 - smoothStep (ε ^ 2) (r ^ 2) (y ^ 2))
    (C := Icc (-r) r) (V := Ioo (-δ) δ)
    (contDiff_const.sub ((contDiff_smoothStep _ _).comp (contDiff_id.pow 2))) isCompact_Icc
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) fun y hy => by
      have h1 : r ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (by linarith) (not_le.1 fun h => hy (abs_le.1 h)).le 2
      rw [smoothStep_of_ge (by nlinarith) h1, sub_self]
  obtain ⟨L', h, hL', hL''⟩ := exists_isotopicB_of_isSupportedFamily
    (hΘ'.mono (prod_mono_left inter_subset_left)) (hU.prod isOpen_Ioo) hq hi L
  refine ⟨L', h, fun p hp => ?_, hL''⟩
  obtain ⟨p', rfl⟩ := (hΘ'.bijective 1).2 p
  have hp' : p' ∈ U ×ˢ Ioo (-δ) δ :=
    ((hΘ'.mono (prod_mono_left inter_subset_left)).mem_iff 1 _).1 hp
  refine (hL' p' hp').trans ((hL p' hp').trans (and_congr_right fun h1 => ?_))
  have h2 : 1 * (1 - smoothStep (ε ^ 2) (r ^ 2) (p'.2 ^ 2)) = 1 := by
    have h3 : p'.2 ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [smoothStep_of_le (by nlinarith) h3, sub_zero, one_mul]
  show _ ↔ ‖Θ (1 * _) p'.1‖ = ρ ∨ G₁ (Θ (1 * _) p'.1) = 0
  rw [h2]
  have h3 := hΘG 1 (right_mem_Icc.2 zero_le_one) p'.1
  simp only [sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero] at h3
  refine or_congr ⟨fun h4 => ?_, fun h4 => ?_⟩ h3.symm
  · rwa [hΘ.eq_of_notMem 1 fun h5 => h5.2.out.ne' h4]
  · rwa [hΘ.eq_of_notMem 1 fun h5 => ((hΘ.mem_iff 1 _).2 h5).2.out.ne' h4] at h4

end FurtherNotions.KirbyErase

end
