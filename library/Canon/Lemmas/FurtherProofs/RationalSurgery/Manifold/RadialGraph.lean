/-
Radial families of diffeomorphisms that carry a round sphere onto a star-shaped one.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.PlaneIsotopy.Bijective
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.RadialPush
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Round spheres carried onto radial graphs

For a smooth function `τ` of the direction with `ρ < τ < R` a family of radial diffeomorphisms
supported in the ball of radius `R` ends carrying the sphere of radius `ρ` onto the radial graph
of `τ`.  It keeps every ray, so every linear subspace, and commutes with the isometries that
keep `τ`.

## Main results

* `Manifold.exists_supportedFamily_radialGraph`.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

/-- The weight `(1 + sin (π s - π / 2)) / 2`, between `0` and `1` for all `s`. -/
private def weight (s : ℝ) : ℝ := (1 + Real.sin (Real.pi * s - Real.pi / 2)) / 2

private theorem weight_mem (s : ℝ) : weight s ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold weight; linarith [Real.neg_one_le_sin (Real.pi * s - Real.pi / 2)],
    by unfold weight; linarith [Real.sin_le_one (Real.pi * s - Real.pi / 2)]⟩

private theorem weight_zero : weight 0 = 0 := by simp [weight]

/-- The parameter at which the weight has a given value in `(0, 1)`. -/
private def weightInv (θ : ℝ) : ℝ := Real.arcsin (2 * θ - 1) / Real.pi + 1 / 2

private theorem weight_weightInv {θ : ℝ} (h : θ ∈ Ioo (0 : ℝ) 1) : weight (weightInv θ) = θ := by
  have e : Real.pi * weightInv θ - Real.pi / 2 = Real.arcsin (2 * θ - 1) := by
    unfold weightInv; field_simp; ring
  rw [weight, e, Real.sin_arcsin (by linarith [h.1]) (by linarith [h.2])]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A round sphere carried radially onto a star-shaped one.** -/
theorem exists_supportedFamily_radialGraph {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {τ : E → ℝ}
    (hτ : ∀ y : E, y ≠ 0 → ContDiffAt ℝ ∞ τ y)
    (hhom : ∀ (y : E) (c : ℝ), 0 < c → τ (c • y) = τ y)
    (hrange : ∀ y : E, y ≠ 0 → τ y ∈ Ioo ρ R) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily (ball 0 R) Θ ∧
      (∀ t y, ∃ c : ℝ, 0 < c ∧ Θ t y = c • y) ∧
      (∀ u : E, ‖u‖ = ρ → Θ 1 u = (τ u / ρ) • u) ∧
      ∀ S : E ≃ₗᵢ[ℝ] E, (∀ y, τ (S y) = τ y) → ∀ t y, Θ t (S y) = S (Θ t y) := by
  have hR : 0 < R := hρ.trans hρR
  -- a bound of the targets
  obtain ⟨M, hM, hMR⟩ : ∃ M, (∀ y : E, y ≠ 0 → τ y ≤ M) ∧ M ∈ Ioo ρ R := by
    rcases (sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
    · refine ⟨(ρ + R) / 2, fun y hy => absurd ?_ (eq_empty_iff_forall_notMem.1 he (‖y‖⁻¹ • y)),
        by constructor <;> linarith⟩
      simp [norm_smul, hy]
    · obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hne
        fun y hy => ((hτ y fun e => by simp [e] at hy).continuousAt).continuousWithinAt
      refine ⟨τ z, fun y hy => ?_, hrange z fun e => by simp [e] at hz⟩
      rw [← hhom y ‖y‖⁻¹ (by positivity)]
      exact hmax (show ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 by simp [norm_smul, hy])
  set x₁ : ℝ := ρ / R with hx₁
  set a : ℝ := (M / R + 1) / 2 with ha
  have h1pos : 0 < x₁ := div_pos hρ hR
  have hMR' : x₁ < M / R ∧ M / R < 1 :=
    ⟨div_lt_div_of_pos_right hMR.1 hR, (div_lt_one hR).2 hMR.2⟩
  obtain ⟨μA, hμs, hμd, hμ0, hμ2, hμa⟩ := exists_pushProfile (x₀ := x₁ / 2) (x₁ := x₁) (a := a)
    (x₂ := (a + 1) / 2) (by linarith) (by simp only [ha]; linarith)
    (by simp only [ha]; linarith) (by simp only [ha]; linarith) (by positivity)
  have hDA : M / R < μA x₁ := lt_of_lt_of_le (by simp only [ha]; linarith) (hμa x₁ le_rfl)
  set x₂ : ℝ := (a + 1) / 2 with hx₂
  have hx₂1 : x₂ < 1 := by simp only [hx₂, ha]; linarith
  -- the profiles and their inverses
  let μ : ℝ → ℝ → ℝ := fun s x => x + weight s * (μA x - x)
  have hws : ContDiff ℝ ∞ weight :=
    ((contDiff_const.add (Real.contDiff_sin.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const _)
  have hμts : ContDiff ℝ ∞ (uncurry μ) :=
    contDiff_snd.add ((hws.comp contDiff_fst).mul ((hμs.comp contDiff_snd).sub contDiff_snd))
  have hμt0 : ∀ s, ∀ x ≤ x₁ / 2, μ s x = x := fun s x hx => by simp [μ, hμ0 x hx]
  have hμt2 : ∀ s x, x₂ ≤ x → μ s x = x := fun s x hx => by simp [μ, hμ2 x hx]
  have hμtd : ∀ s x, HasDerivAt (μ s) (1 + weight s * (deriv μA x - 1)) x := fun s x =>
    (hasDerivAt_id x).add
      ((((hμs.differentiable (by simp)) x).hasDerivAt.sub (hasDerivAt_id x)).const_mul _)
  have hμtpos : ∀ s x, 0 < 1 + weight s * (deriv μA x - 1) := fun s x => by
    obtain ⟨h1, h2⟩ := weight_mem s
    nlinarith [hμd x, mul_nonneg h1 (hμd x).le]
  have hμtmono : ∀ s, StrictMono (μ s) := fun s =>
    strictMono_of_hasDerivAt_pos (hμtd s) (hμtpos s)
  have hμtbij : ∀ s, Bijective (μ s) := fun s => by
    refine ⟨(hμtmono s).injective,
      (continuous_iff_continuousAt.2 fun x => (hμtd s x).continuousAt).surjective ?_ ?_⟩
    · exact tendsto_id.congr' ((eventually_ge_atTop x₂).mono fun x hx => (hμt2 s x hx).symm)
    · exact tendsto_id.congr' ((eventually_le_atBot (x₁ / 2)).mono fun x hx => (hμt0 s x hx).symm)
  obtain ⟨G, hG⟩ := PlaneIsotopy.exists_isotopy_of_bijective hμts hμtbij fun s x =>
    ⟨_, (hμtd s x).hasFDerivAt_equiv (hμtpos s x).ne'⟩
  let ν : ℝ → ℝ → ℝ := fun s x => (G.symm (s, x)).2
  have hνμ : ∀ s x, ν s (μ s x) = x := fun s x => by
    show (G.symm (s, μ s x)).2 = x
    rw [← hG s x, Diffeomorph.symm_apply_apply]
  have hμν : ∀ s x, μ s (ν s x) = x := fun s x => by
    obtain ⟨z, rfl⟩ := (hμtbij s).2 x
    rw [hνμ]
  have hνts : ContDiff ℝ ∞ (uncurry ν) := by
    obtain ⟨g', hg', hgs'⟩ : ∃ g', (G.symm : ℝ × ℝ → ℝ × ℝ) = g' ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ g' :=
      ⟨_, rfl, G.symm.contMDiff⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff, ← hg'] at hgs'
    exact contDiff_snd.comp hgs'
  have hνt0 : ∀ s, ∀ x ≤ x₁ / 2, ν s x = x := fun s x hx => by
    have h := hνμ s x
    rwa [hμt0 s x hx] at h
  have hνt2 : ∀ s x, x₂ ≤ x → ν s x = x := fun s x hx => by
    have h := hνμ s x
    rwa [hμt2 s x hx] at h
  have hμpos : ∀ s x, 0 < x → 0 < μ s x := fun s x hx => by
    have := hμtmono s hx
    rwa [hμt0 s 0 (by positivity)] at this
  have hνpos : ∀ s x, 0 < x → 0 < ν s x := fun s x hx => by
    by_contra hle
    have := (hμtmono s).monotone (not_lt.1 hle)
    rw [hμν, hμt0 s 0 (by positivity)] at this
    linarith
  -- the parameter of a direction
  let θ : E → ℝ := fun y => (τ y / R - x₁) / (μA x₁ - x₁)
  have hden : 0 < μA x₁ - x₁ := by linarith [hMR'.1, hDA]
  have hθ : ∀ y, y ≠ 0 → θ y ∈ Ioo (0 : ℝ) 1 := fun y hy => by
    have h1 := div_lt_div_of_pos_right (hrange y hy).1 hR
    have h2 := div_le_div_of_nonneg_right (hM y hy) hR.le
    refine ⟨div_pos (by simp only [hx₁] at *; linarith) hden, (div_lt_one hden).2 ?_⟩
    linarith
  let σ : ℝ → E → ℝ := fun t y => Real.smoothTransition t * weightInv (θ y)
  have hσhom : ∀ t (y : E) (c : ℝ), 0 < c → σ t (c • y) = σ t y := fun t y c hc => by
    simp only [σ, θ, hhom y c hc]
  have hσs : ∀ t (y : E), y ≠ 0 → ContDiffAt ℝ ∞ (uncurry σ) (t, y) := fun t y hy => by
    have h1 : ContDiffAt ℝ ∞ θ y := (((hτ y hy).div_const R).sub contDiffAt_const).div_const _
    have h2 : ContDiffAt ℝ ∞ Real.arcsin (2 * θ y - 1) :=
      Real.contDiffAt_arcsin (by linarith [(hθ y hy).1]) (by linarith [(hθ y hy).2])
    have h3 : ContDiffAt ℝ ∞ (fun z => weightInv (θ z)) y :=
      ((h2.comp y ((contDiffAt_const.mul h1).sub contDiffAt_const)).div_const _).add
        contDiffAt_const
    exact (Real.smoothTransition.contDiff.contDiffAt.comp _ contDiffAt_fst).mul
      (h3.comp (t, y) contDiffAt_snd)
  let p : E → ℝ := fun y => ‖y‖ / R
  have hp0 : ∀ y, 0 ≤ p y := fun y => div_nonneg (norm_nonneg _) hR.le
  have hpeq : ∀ y, p y = 0 → y = 0 := fun y h => by simpa [p, hR.ne'] using h
  have hpsmul : ∀ s : ℝ, 0 ≤ s → ∀ y, p (s • y) = s * p y := fun s hs y => by
    simp [p, norm_smul, abs_of_nonneg hs, mul_div_assoc]
  let Φ : (ℝ → ℝ → ℝ) → ℝ → E → E := fun f t y => radialAlong p (f (σ t y)) y
  have hsmooth : ∀ f : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry f) → (∀ s, ∀ x ≤ x₁ / 2, f s x = x) →
      ContDiff ℝ ∞ (uncurry (Φ f)) := fun f hf hf0 => by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t, y⟩
    rcases eq_or_ne y 0 with rfl | hy
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      have hmem : {q : ℝ × E | p q.2 < x₁ / 2} ∈ 𝓝 (t, (0 : E)) :=
        (isOpen_lt ((continuous_norm.div_const R).comp continuous_snd) continuous_const).mem_nhds
          (by simp [h1pos])
      filter_upwards [hmem] with q hq
      simp [Φ, uncurry, radialAlong, hf0 _ _ (le_of_lt hq)]
    · have hpy : ContDiffAt ℝ ∞ (fun q : ℝ × E => p q.2) (t, y) :=
        (show ContDiffAt ℝ ∞ p y from (contDiffAt_norm ℝ hy).div_const R).comp (t, y) contDiffAt_snd
      have hfy : ContDiffAt ℝ ∞ (fun q : ℝ × E => f (σ q.1 q.2) (p q.2)) (t, y) :=
        hf.contDiffAt.comp _ ((hσs t y hy).prodMk hpy)
      exact (contDiffAt_const.add ((hfy.sub hpy).div hpy fun h => hy (hpeq y h))).smul
        contDiffAt_snd
  have hscale : ∀ f : ℝ → ℝ → ℝ, (∀ s x, 0 < x → 0 < f s x) → ∀ t y,
      ∃ c : ℝ, 0 < c ∧ Φ f t y = c • y := fun f hf t y => by
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨1, one_pos, by simp [Φ, radialAlong]⟩
    · have hp : 0 < p y := lt_of_le_of_ne (hp0 y) fun h => hy (hpeq y h.symm)
      refine ⟨_, ?_, rfl⟩
      field_simp
      linarith [hf (σ t y) _ hp]
  have hinv : ∀ f h : ℝ → ℝ → ℝ, (∀ s, ∀ x ≤ x₁ / 2, f s x = x) →
      (∀ s x, 0 < x → 0 < f s x) → (∀ s x, h s (f s x) = x) → ∀ t y, Φ h t (Φ f t y) = y := by
    intro f h hf0 hfp hhf t y
    obtain ⟨c, hc, e⟩ := hscale f hfp t y
    have hσ : σ t (Φ f t y) = σ t y := by rw [e, hσhom t y c hc]
    show radialAlong p (h (σ t (Φ f t y))) (Φ f t y) = y
    rw [hσ]
    exact radialAlong_radialAlong hp0 hpeq hpsmul (hf0 _ 0 (by positivity)) (hfp _) (hhf _) y
  have hout : ∀ f : ℝ → ℝ → ℝ, (∀ s x, x₂ ≤ x → f s x = x) →
      ∀ t, ∀ y ∉ closedBall (0 : E) (x₂ * R), Φ f t y = y := fun f hf t y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    simp [Φ, radialAlong, hf _ (p y) ((le_div_iff₀ hR).2 hy.le)]
  refine ⟨Φ μ, ⟨hsmooth μ hμts hμt0, fun y => ?_, ⟨Φ ν, hsmooth ν hνts hνt0, fun t y =>
      ⟨hinv μ ν hμt0 hμpos hνμ t y, hinv ν μ hνt0 hνpos hμν t y⟩⟩,
      closedBall 0 (x₂ * R), isCompact_closedBall _ _, closedBall_subset_ball (by nlinarith),
      hout μ hμt2⟩, hscale μ hμpos, fun u hu => ?_, fun S hS t y => ?_⟩
  · simp [Φ, radialAlong, σ, μ, weight_zero, Real.smoothTransition.zero]
  · have hu0 : u ≠ 0 := fun e => by simp [e] at hu; linarith
    have hp : p u = x₁ := by simp [p, hu, hx₁]
    show (1 + (μ (σ 1 u) (p u) - p u) / p u) • u = _
    simp only [μ, σ, Real.smoothTransition.one, one_mul, hp, weight_weightInv (hθ u hu0)]
    congr 1
    simp only [θ]
    rw [div_mul_cancel₀ _ hden.ne', hx₁]
    field_simp
    ring
  · have hp : p (S y) = p y := by simp [p]
    have hσ : σ t (S y) = σ t y := by simp [σ, θ, hS]
    simp [Φ, radialAlong, hp, hσ, map_smul]

end FurtherProofs.RationalSurgery.Manifold

end
