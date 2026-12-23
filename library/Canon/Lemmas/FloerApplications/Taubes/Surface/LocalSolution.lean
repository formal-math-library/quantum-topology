/-
Solutions of a massive Cauchy-Riemann equation on a punctured surface up to a small error.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FloerApplications.Taubes.Surface.SizeEstimate
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Approximate solutions on a punctured surface

The equation `df(X) + i df(iX) + r f̄ = g` on a punctured surface has solutions in coordinates, on
discs and on the ends.  Cut off and added by a partition of unity they give a function that solves
the equation up to an error of the size of `g / r`.

## Main result

* `FarFloer.Taubes.exists_approximate_solution`
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {f g : v.Domain → ℂ} {p z : v.Domain} {s : ℤˣ}
  {Ψ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ} {ζ : ℂ}

/-- The operator of a sum. -/
theorem surfaceOperator_sum {ι : Type*} (t : Finset ι) {f : ι → v.Domain → ℂ}
    (hf : ∀ i ∈ t, ∀ z ∈ v.interior, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f i) z) :
    surfaceOperator v X T (∑ i ∈ t, f i) = ∑ i ∈ t, surfaceOperator v X T (f i) := by
  classical
  have key : (∀ z ∈ v.interior, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (∑ i ∈ t, f i) z) ∧
      surfaceOperator v X T (∑ i ∈ t, f i) = ∑ i ∈ t, surfaceOperator v X T (f i) := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨fun _ _ => mdifferentiableAt_const,
        funext fun _ => surfaceOperator_eq_zero fun _ => EventuallyEq.rfl⟩
    | insert i t hi ih =>
      obtain ⟨h1, h2⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have h3 := hf i (Finset.mem_insert_self i t)
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← h2, surfaceOperator_add h3 h1]
      exact ⟨fun z hz => (h3 z hz).add (h1 z hz), rfl⟩
  exact key.2

/-- A function in a coordinate, extended by zero. -/
private theorem IsCoordinate.exists_extend (h : IsCoordinate v X Ψ b Ω) {V : Set v.Domain}
    (hV : IsClosed V) (hV' : ∀ z ∈ V, z ∈ v.interior → z ∈ Ψ '' Ω) {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ ∞ u Ω) (hi : ∀ ζ ∈ Ω, ∀ ζ' ∈ Ω, Ψ ζ = Ψ ζ' → u ζ = u ζ')
    (hs : ∀ ζ ∈ Ω, u ζ ≠ 0 → Ψ ζ ∈ V) :
    ∃ f : v.Domain → ℂ, (∀ ζ ∈ Ω, f (Ψ ζ) = u ζ) ∧ (∀ z ∉ Ψ '' Ω, f z = 0) ∧
      (∀ z ∉ Ψ '' Ω, z ∈ v.interior → f =ᶠ[𝓝 z] 0) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior := by
  classical
  let f : v.Domain → ℂ := fun z => if hz : z ∈ Ψ '' Ω then u hz.choose else 0
  have h1 (ζ) (hζ : ζ ∈ Ω) : f (Ψ ζ) = u ζ := by
    have h2 : Ψ ζ ∈ Ψ '' Ω := mem_image_of_mem Ψ hζ
    rw [show f (Ψ ζ) = u h2.choose from dif_pos h2]
    exact hi _ h2.choose_spec.1 _ hζ h2.choose_spec.2
  have h2 (z) (hz : z ∉ Ψ '' Ω) : f z = 0 := dif_neg hz
  have h3 (z) (hz : z ∉ Ψ '' Ω) (hzi : z ∈ v.interior) : f =ᶠ[𝓝 z] 0 := by
    filter_upwards [hV.isOpen_compl.mem_nhds fun h => hz (hV' z h hzi)] with z' hz'
    by_contra h4
    obtain ⟨ζ, hζ, rfl⟩ : z' ∈ Ψ '' Ω := by
      by_contra h5
      exact h4 (h2 z' h5)
    exact hz' (hs ζ hζ (h1 ζ hζ ▸ h4))
  refine ⟨f, h1, h2, h3, fun z hz => ContMDiffAt.contMDiffWithinAt ?_⟩
  by_cases hzΩ : z ∈ Ψ '' Ω
  · obtain ⟨ζ, hζ, rfl⟩ := hzΩ
    refine h.contMDiffAt hζ ((hu.contDiffAt (h.isOpen.mem_nhds hζ)).congr_of_eventuallyEq ?_)
    filter_upwards [h.isOpen.mem_nhds hζ] with w hw using h1 w hw
  · exact contMDiffAt_const.congr_of_eventuallyEq (h3 z hzΩ hz)

/-- A solution in a coordinate, cut off, is a solution up to the derivative of the cut-off. -/
theorem IsCoordinate.exists_cut_solution [T1Space v.Domain] (h : IsCoordinate v X Ψ b Ω)
    {V : Set v.Domain} (hV : IsClosed V) (hV' : ∀ z ∈ V, z ∈ v.interior → z ∈ Ψ '' Ω)
    {χ : ℂ → ℝ} {w : ℂ → ℂ} {r m N : ℝ} (hχ : ContDiff ℝ ∞ χ) (hw : ContDiffOn ℝ ∞ w Ω)
    (hi : ∀ ζ ∈ Ω, ∀ ζ' ∈ Ω, Ψ ζ = Ψ ζ' → χ ζ = χ ζ' ∧ w ζ = w ζ')
    (hχV : ∀ ζ ∈ Ω, χ ζ ≠ 0 → Ψ ζ ∈ V) (hχ1 : ∀ ζ, χ ζ ∈ Icc (0 : ℝ) 1) (hm : 0 ≤ m) (hN : 0 ≤ N)
    (hχN : ∀ ζ ∈ Ω, ‖(fderiv ℝ χ ζ 1 : ℂ) + I * fderiv ℝ χ ζ I‖ ≤ N * ‖b ζ‖)
    (hwm : ∀ ζ ∈ Ω, ‖w ζ‖ ≤ m) (hg : ∀ z, g z ≠ 0 → ∃ ζ ∈ Ω, Ψ ζ = z ∧ χ ζ = 1)
    (he : ∀ ζ ∈ Ω, χ ζ ≠ 0 →
      fderiv ℝ w ζ 1 + I * fderiv ℝ w ζ I + r * b ζ * conj (w ζ) = b ζ * g (Ψ ζ)) :
    ∃ f : v.Domain → ℂ, (∀ p ∈ v.punctures, f p = 0) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧ (∀ z, ‖f z‖ ≤ m) ∧
        ∀ z, ‖surfaceOperator v X (fun _ => r • (conjCLE : ℂ →L[ℝ] ℂ)) f z - g z‖ ≤ N * m := by
  have hχw : ContDiffOn ℝ ∞ (fun ζ => χ ζ * w ζ) Ω :=
    ((ofRealCLM.contDiff.comp hχ).contDiffOn).mul hw
  obtain ⟨f, h1, h2, h3, h4⟩ := h.exists_extend hV hV' hχw
    (fun ζ hζ ζ' hζ' h5 => by rw [(hi ζ hζ ζ' hζ' h5).1, (hi ζ hζ ζ' hζ' h5).2])
    fun ζ hζ h5 => hχV ζ hζ fun h6 => h5 (by rw [h6, ofReal_zero, zero_mul])
  refine ⟨f, fun p hp => h2 p fun ⟨ζ, hζ, h5⟩ => h.mem_interior hζ (h5 ▸ hp), h4, fun z => ?_,
    fun z => ?_⟩
  · by_cases hz : z ∈ Ψ '' Ω
    · obtain ⟨ζ, hζ, rfl⟩ := hz
      rw [h1 ζ hζ, norm_mul, norm_real, Real.norm_of_nonneg (hχ1 ζ).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 ζ).2).trans (hwm ζ hζ)
    · rwa [h2 z hz, norm_zero]
  · by_cases hz : z ∈ Ψ '' Ω
    · obtain ⟨ζ, hζ, rfl⟩ := hz
      have h5 := h.operator_eq (T := fun _ => r • (conjCLE : ℂ →L[ℝ] ℂ)) hζ
        ((h4.contMDiffAt (isOpen_punctured.mem_nhds (h.mem_interior hζ))).mdifferentiableAt
          (by simp))
      have h6 (c : ℂ) : fderiv ℝ (f ∘ Ψ) ζ c = χ ζ * fderiv ℝ w ζ c + fderiv ℝ χ ζ c * w ζ := by
        have h7 : f ∘ Ψ =ᶠ[𝓝 ζ] fun ζ => χ ζ * w ζ := by
          filter_upwards [h.isOpen.mem_nhds hζ] with ζ' hζ' using h1 ζ' hζ'
        have h8 := (ofRealCLM.hasFDerivAt.comp ζ (hχ.differentiable (by simp) ζ).hasFDerivAt).mul
          ((hw.contDiffAt (h.isOpen.mem_nhds hζ)).differentiableAt (by simp)).hasFDerivAt
        rw [h7.fderiv_eq, HasFDerivAt.fderiv (f := fun ζ => χ ζ * w ζ) h8]
        simp
        ring
      have h7 : χ ζ * g (Ψ ζ) = g (Ψ ζ) := by
        by_cases h8 : g (Ψ ζ) = 0
        · rw [h8, mul_zero]
        · obtain ⟨ζ', hζ', h9, h10⟩ := hg _ h8
          rw [(hi ζ hζ ζ' hζ' h9.symm).1, h10, ofReal_one, one_mul]
      have h8 : χ ζ * (fderiv ℝ w ζ 1 + I * fderiv ℝ w ζ I + r * b ζ * conj (w ζ)) =
          χ ζ * (b ζ * g (Ψ ζ)) := by
        by_cases h9 : χ ζ = 0
        · rw [h9, ofReal_zero, zero_mul, zero_mul]
        · rw [he ζ hζ h9]
      have h9 : b ζ * (surfaceOperator v X (fun _ => r • (conjCLE : ℂ →L[ℝ] ℂ)) f (Ψ ζ) - g (Ψ ζ)) =
          (fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) * w ζ := by
        have h10 : (r • (conjCLE : ℂ →L[ℝ] ℂ)) (f (Ψ ζ)) = r * (χ ζ * conj (w ζ)) := by
          rw [h1 ζ hζ]
          simp
        rw [h6, h6, h10] at h5
        linear_combination h8 - h5 + b ζ * h7
      have hb : 0 < ‖b ζ‖ := norm_pos_iff.2 (h.ne_zero hζ)
      refine le_of_mul_le_mul_left ?_ hb
      rw [← norm_mul, h9, norm_mul]
      refine (mul_le_mul (hχN ζ hζ) (hwm ζ hζ) (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    · have h5 : g z = 0 := by
        by_contra h5
        obtain ⟨ζ, hζ, h6, -⟩ := hg z h5
        exact hz ⟨ζ, hζ, h6⟩
      rw [surfaceOperator_eq_zero (h3 z hz), h5, sub_zero, norm_zero]
      positivity

/-- A coordinate on a smaller set. -/
theorem IsCoordinate.mono (h : IsCoordinate v X Ψ b Ω) {Ω' : Set ℂ} (hΩ' : IsOpen Ω')
    (hs : Ω' ⊆ Ω) : IsCoordinate v X Ψ b Ω' where
  isOpen := hΩ'
  mem_interior hζ := h.mem_interior (hs hζ)
  contMDiffOn := h.contMDiffOn.mono hs
  contDiffOn := h.contDiffOn.mono hs
  ne_zero hζ := h.ne_zero (hs hζ)
  exists_inverse hζ := h.exists_inverse (hs hζ)
  apply_deriv hζ := h.apply_deriv (hs hζ)

/-- Coordinates of the same point of an end differ by a multiple of `i`. -/
theorem exists_eq_add_of_endMap_eq {ζ' : ℂ}
    (h : chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ)) ∈ (chartAt ℂ p).target)
    (h' : chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ')) ∈ (chartAt ℂ p).target)
    (he : endMap v p s ζ = endMap v p s ζ') : ∃ n : ℤ, ζ' = ζ + n * I := by
  obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h
  obtain ⟨n', hn'⟩ := exists_endCoordinate_endMap h'
  refine ⟨n' - n, ?_⟩
  rw [he, hn'] at hn
  push_cast
  linear_combination hn

/-- Right sides with support in `U` have bounded solutions up to a small error, if the mass `r` is
large. -/
private def HasSolutions (v : Parametrisation M) (X : v.Domain → ℂ) (U : Set v.Domain) : Prop :=
  ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r ≥ r₀, ∀ g : v.Domain → ℂ, (∀ p ∈ v.punctures, g p = 0) →
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g v.interior → (∀ z, g z ≠ 0 → z ∈ U) →
      ∀ G : ℝ, (∀ z, ‖g z‖ ≤ G) → ∃ f : v.Domain → ℂ, (∀ p ∈ v.punctures, f p = 0) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧ ∀ z, r * ‖f z‖ ≤ C * G ∧
          r * ‖surfaceOperator v X (fun _ => r • (conjCLE : ℂ →L[ℝ] ℂ)) f z - g z‖ ≤ C * G

/-- Solutions near a point off the punctures. -/
private theorem exists_hasSolutions_of_mem [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) {z₀ : v.Domain} (hz₀ : z₀ ∈ v.interior) :
    ∃ U ∈ 𝓝 z₀, HasSolutions v X U := by
  have h := isCoordinate_chart hX z₀
  set φ := chartAt ℂ z₀ with hφ
  have h0 : φ z₀ ∈ φ.target ∩ φ.symm ⁻¹' v.interior :=
    ⟨mem_chart_target ℂ z₀, by simpa [hφ] using hz₀⟩
  obtain ⟨ρ, C, hρ, hρΩ, h1⟩ := exists_massive_solution_disc h.isOpen h.contDiffOn h0 (h.ne_zero h0)
  set b := fun w => (conj (fieldInChart v X z₀ w))⁻¹ with hb
  let χ : ContDiffBump (φ z₀) := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  have hχs : tsupport χ = Metric.closedBall (φ z₀) (2 * ρ) := χ.tsupport_eq
  have hχ1 : Continuous (fderiv ℝ χ) := χ.contDiff.continuous_fderiv (n := ∞) (by simp)
  have hχ2 (ζ) (hζ : χ ζ ≠ 0) : ζ ∈ Metric.closedBall (φ z₀) (2 * ρ) :=
    Metric.ball_subset_closedBall (χ.support_eq ▸ hζ)
  obtain ⟨N, hN⟩ := (isCompact_closedBall (φ z₀) (2 * ρ)).exists_bound_of_continuousOn
    (f := fun ζ => (b ζ)⁻¹ * ((fderiv ℝ χ ζ 1 : ℂ) + I * fderiv ℝ χ ζ I))
    (((h.contDiffOn.continuousOn.mono hρΩ).inv₀ fun ζ hζ => h.ne_zero (hρΩ hζ)).mul
      (((ofRealCLM.continuous.comp (hχ1.clm_apply continuous_const)).add
        (continuous_const.mul (ofRealCLM.continuous.comp (hχ1.clm_apply continuous_const))))
          ).continuousOn)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ z₀) ρ, (φ.isOpen_inter_preimage
    Metric.isOpen_ball).mem_nhds ⟨mem_chart_source ℂ z₀, Metric.mem_ball_self hρ⟩,
    max C 0 * (1 + |N|), 1, one_pos, fun r hr g hg0 hg hgU G hG => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG z₀)
  obtain ⟨w, h2, h3, h4⟩ := h1 r hr0 (g ∘ φ.symm) (h.contDiffOn_comp hg) (fun ζ hζ hgζ => by
    have h5 := (hgU _ hgζ).2
    rwa [mem_preimage, φ.right_inv hζ.1] at h5) G fun ζ _ => hG _
  have hV : IsClosed (φ.symm '' Metric.closedBall (φ z₀) (2 * ρ)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (φ.continuousOn_symm.mono fun ζ hζ => (hρΩ hζ).1)).isClosed
  have hχN (ζ) (hζ : ζ ∈ φ.target ∩ φ.symm ⁻¹' v.interior) :
      ‖(fderiv ℝ χ ζ 1 : ℂ) + I * fderiv ℝ χ ζ I‖ ≤ |N| * ‖b ζ‖ := by
    by_cases h5 : ζ ∈ Metric.closedBall (φ z₀) (2 * ρ)
    · have h6 := hN ζ h5
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (h.ne_zero hζ))] at h6
      exact h6.trans ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_right (le_abs_self N) (norm_nonneg _)))
    · rw [(notMem_tsupport_iff_eventuallyEq.1 (hχs ▸ h5)).fderiv_eq]
      simp
      positivity
  have hm (ζ) : ‖w ζ‖ ≤ max C 0 * G / r := by
    rw [le_div_iff₀ hr0, mul_comm]
    exact (h4 ζ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hG0)
  have hgχ (z) (hz : g z ≠ 0) : ∃ ζ ∈ φ.target ∩ φ.symm ⁻¹' v.interior, φ.symm ζ = z ∧ χ ζ = 1 := by
    obtain ⟨h5, h6⟩ := hgU z hz
    exact ⟨φ z, hρΩ (Metric.closedBall_subset_closedBall (by linarith)
      (Metric.ball_subset_closedBall h6)), φ.left_inv h5,
      χ.one_of_mem_closedBall (Metric.ball_subset_closedBall h6)⟩
  obtain ⟨f, h5, h6, h7, h8⟩ := h.exists_cut_solution (g := g) hV
    (fun z hz _ => image_mono hρΩ hz) χ.contDiff h2.contDiffOn
    (fun ζ hζ ζ' hζ' h5 => by rw [φ.symm.injOn hζ.1 hζ'.1 h5]; exact ⟨rfl, rfl⟩)
    (fun ζ _ h5 => mem_image_of_mem _ (hχ2 ζ h5)) (fun ζ => ⟨χ.nonneg, χ.le_one⟩) (by positivity)
    (abs_nonneg N) hχN (fun ζ _ => hm ζ) hgχ fun ζ _ h5 => h3 ζ (hχ2 ζ h5)
  have h9 : 0 ≤ max C 0 * |N| * G := by positivity
  have h10 : 0 ≤ max C 0 * G := by positivity
  refine ⟨f, h5, h6, fun z => ⟨?_, ?_⟩⟩
  · have h11 := h7 z
    rw [le_div_iff₀ hr0] at h11
    linarith
  · have h11 := h8 z
    rw [mul_div_assoc', le_div_iff₀ hr0] at h11
    linarith

/-- The distance of a point of an end to the puncture. -/
private theorem norm_exp_end (s : ℤˣ) (ζ : ℂ) :
    ‖exp (-(2 * Real.pi * (s : ℤ) * ζ))‖ = Real.exp (-(2 * Real.pi * (s * ζ.re))) := by
  rw [norm_exp, show (2 * Real.pi * (s : ℤ) * ζ : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * ζ by
    push_cast; ring, neg_re, re_ofReal_mul, mul_assoc]

/-- Every point near a puncture has a coordinate of the end. -/
private theorem exists_exp_end_eq (s : ℤˣ) {w : ℂ} (hw : w ≠ 0) :
    ∃ ζ : ℂ, exp (-(2 * Real.pi * (s : ℤ) * ζ)) = w := by
  have h1 : ((s : ℤ) : ℂ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨-((s : ℤ) / (2 * Real.pi)) * log w, ?_⟩
  rw [← exp_log hw]
  congr 1
  rw [exp_log hw]
  field_simp
  linear_combination log w * h1

/-- Solutions near a puncture. -/
private theorem exists_hasSolutions_of_mem_punctures [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures) :
    ∃ U ∈ 𝓝 p, HasSolutions v X U := by
  obtain ⟨R, h, -⟩ := exists_isCoordinate_end hX hp (P := fun _ => True) (by simp)
  obtain ⟨R', hR'⟩ := exists_endMap (p := p) (P := fun _ => True) (σ p) (by simp)
  set R₁ := max R R' with hR₁
  set φ := chartAt ℂ p with hφ
  set b : ℂ → ℂ := fun ζ => exp (2 * Real.pi * l p * ζ.im * I) with hb
  have hΩ : IsOpen {ζ : ℂ | R₁ < σ p * ζ.re} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_re)
  replace h := h.mono hΩ fun ζ (hζ : R₁ < σ p * ζ.re) => (le_max_left R R').trans_lt hζ
  replace hR' (ζ : ℂ) (hζ : R₁ < σ p * ζ.re) := (hR' ζ ((le_max_right R R').trans_lt hζ)).1
  obtain ⟨C, r₀, hr₀, h1⟩ := exists_massive_solution_periodic (l p)
  -- the cut-off
  set χ : ℂ → ℝ := fun ζ => Real.smoothTransition (σ p * ζ.re - (R₁ + 1)) with hχ
  have hχc : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul reCLM.contDiff).sub contDiff_const)
  have hχ0 (ζ) (hζ : χ ζ ≠ 0) : R₁ + 1 < σ p * ζ.re := by
    by_contra h2
    exact hζ (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hχs : tsupport χ ⊆ {ζ : ℂ | R₁ < σ p * ζ.re} :=
    (closure_minimal (t := {ζ : ℂ | R₁ + 1 ≤ σ p * ζ.re}) (fun ζ hζ => (hχ0 ζ hζ).le)
      (isClosed_le continuous_const (continuous_const.mul continuous_re))).trans
        fun ζ (hζ : R₁ + 1 ≤ σ p * ζ.re) => (lt_add_one R₁).trans_le hζ
  have hs : |((σ p : ℤ) : ℝ)| = 1 := by
    rw [← Int.cast_abs, Int.isUnit_iff_abs_eq.1 (σ p).isUnit, Int.cast_one]
  have hb1 (ζ) : ‖b ζ‖ = 1 := norm_turn (l p) _
  have hχN (ζ) : ‖(fderiv ℝ χ ζ 1 : ℂ) + I * fderiv ℝ χ ζ I‖ ≤ 2 * ‖b ζ‖ := by
    have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (σ p * ζ.re - (R₁ + 1))).hasDerivAt.comp_hasFDerivAt ζ
        ((reCLM.hasFDerivAt.const_mul (σ p : ℝ)).sub_const (R₁ + 1))
    have h3 : ‖deriv Real.smoothTransition (σ p * ζ.re - (R₁ + 1))‖ ≤ 2 := by
      rw [Real.norm_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
      exact Real.deriv_smoothTransition_le_two _
    rw [HasFDerivAt.fderiv (f := χ) h2, hb1, mul_one]
    simpa [abs_mul, hs] using h3
  set δ := Real.exp (-(2 * Real.pi * (R₁ + 1))) with hδ
  have hball (w) (hw : w ∈ Metric.closedBall (φ p) δ) (hwp : w ≠ φ p) :
      ∃ ζ : ℂ, R₁ < σ p * ζ.re ∧ φ p + exp (-(2 * Real.pi * (σ p : ℤ) * ζ)) = w := by
    obtain ⟨ζ, hζ⟩ := exists_exp_end_eq (σ p) (sub_ne_zero.2 hwp)
    refine ⟨ζ, ?_, by rw [hζ, add_sub_cancel]⟩
    rw [mem_closedBall_iff_norm, ← hζ, norm_exp_end, Real.exp_le_exp, neg_le_neg_iff] at hw
    linarith [le_of_mul_le_mul_left hw Real.two_pi_pos]
  have hV : IsClosed (φ.symm '' Metric.closedBall (φ p) δ) := by
    refine ((isCompact_closedBall _ _).image_of_continuousOn
      (φ.continuousOn_symm.mono fun w hw => ?_)).isClosed
    by_cases hwp : w = φ p
    · exact hwp ▸ mem_chart_target ℂ p
    · obtain ⟨ζ, hζ, rfl⟩ := hball w hw hwp
      exact hR' ζ hζ
  refine ⟨{z | z ≠ p → z ∈ φ.source ∧ R₁ + 2 < σ p * (endCoordinate v p (σ p) z).re}, ?_,
    max C 0 * 3, r₀, hr₀, fun r hr g hg0 hg hgU G hG => ?_⟩
  · have h2 : ∀ᶠ z in 𝓝[≠] p, z ∈ φ.source :=
      nhdsWithin_le_nhds (φ.open_source.mem_nhds (mem_chart_source ℂ p))
    exact eventually_nhdsWithin_iff.1
      (h2.and ((tendsto_re_endCoordinate p (σ p)).eventually_gt_atTop (R₁ + 2)))
  have hr0 : 0 < r := hr₀.trans_le hr
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG p)
  have hχ01 (ζ) : χ ζ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hbp (ζ) : b (ζ + I) = b ζ := by
    have h2 : (2 * Real.pi * l p * (ζ + I).im * I : ℂ) =
        2 * Real.pi * l p * ζ.im * I + l p * (2 * Real.pi * I) := by
      rw [add_im, I_im]
      push_cast
      ring
    simp only [hb, h2, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨w, hw, hwp, h2, h3⟩ := h1 r hr (fun ζ => χ ζ * (b ζ * g (endMap v p (σ p) ζ)))
    (contDiff_cutoff_mul hΩ hχc hχs (h.contDiffOn.mul (h.contDiffOn_comp hg)))
    (fun ζ => by simp only [hbp, endMap_add_I, hχ, add_re, I_re, add_zero]) G (fun ζ => by
      rw [norm_mul, norm_mul, hb1, one_mul, norm_real, Real.norm_of_nonneg (hχ01 ζ).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 ζ).2).trans (hG _))
  have hgχ (z) (hz : g z ≠ 0) :
      ∃ ζ ∈ {ζ : ℂ | R₁ < σ p * ζ.re}, endMap v p (σ p) ζ = z ∧ χ ζ = 1 := by
    have hzp : z ≠ p := fun h2 => hz (h2 ▸ hg0 p hp)
    obtain ⟨h4, h5⟩ := hgU z hz hzp
    exact ⟨endCoordinate v p (σ p) z, by change R₁ < _; linarith, endMap_endCoordinate _ h4 hzp,
      Real.smoothTransition.one_of_one_le (by linarith)⟩
  have hm (ζ) : ‖w ζ‖ ≤ max C 0 * G / r := by
    rw [le_div_iff₀ hr0, mul_comm]
    exact (h3 ζ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hG0)
  have hi (ζ) (hζ : ζ ∈ {ζ : ℂ | R₁ < σ p * ζ.re}) (ζ') (hζ' : ζ' ∈ {ζ : ℂ | R₁ < σ p * ζ.re})
      (he : endMap v p (σ p) ζ = endMap v p (σ p) ζ') : χ ζ = χ ζ' ∧ w ζ = w ζ' := by
    obtain ⟨n, rfl⟩ := exists_eq_add_of_endMap_eq (hR' ζ hζ) (hR' ζ' hζ') he
    refine ⟨?_, (Function.Periodic.int_mul hwp n ζ).symm⟩
    simp only [hχ, add_re, mul_re, intCast_re, intCast_im, I_re, I_im, mul_zero, zero_mul, sub_self,
      add_zero]
  have hV' (z) (hz : z ∈ φ.symm '' Metric.closedBall (φ p) δ) (hzi : z ∈ v.interior) :
      z ∈ endMap v p (σ p) '' {ζ : ℂ | R₁ < σ p * ζ.re} := by
    obtain ⟨ξ, hξ, rfl⟩ := hz
    obtain ⟨ζ, hζ, rfl⟩ := hball ξ hξ fun h4 => hzi (by
      rw [h4, φ.left_inv (mem_chart_source ℂ p)]
      exact hp)
    exact ⟨ζ, hζ, endMap_eq v p (σ p) ζ⟩
  have hχV (ζ) (_ : ζ ∈ {ζ : ℂ | R₁ < σ p * ζ.re}) (hζ : χ ζ ≠ 0) :
      endMap v p (σ p) ζ ∈ φ.symm '' Metric.closedBall (φ p) δ := by
    refine ⟨φ p + exp (-(2 * Real.pi * (σ p : ℤ) * ζ)), ?_, (endMap_eq v p (σ p) ζ).symm⟩
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_exp_end, Real.exp_le_exp]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hχ0 ζ hζ).le Real.two_pi_pos.le)
  obtain ⟨f, h5, h6, h7, h8⟩ := h.exists_cut_solution (g := g) (r := r) hV hV' hχc hw.contDiffOn hi
    hχV hχ01 (by positivity) zero_le_two (fun ζ _ => hχN ζ) (fun ζ _ => hm ζ) hgχ
    fun ζ hζ _ => by
      have h4 := h2 ζ
      by_cases h5 : g (endMap v p (σ p) ζ) = 0
      · simpa only [h5, mul_zero] using h4
      · obtain ⟨ζ', hζ', h6, h7⟩ := hgχ _ h5
        rwa [(hi ζ hζ ζ' hζ' h6.symm).1, h7, ofReal_one, one_mul] at h4
  have h9 : 0 ≤ max C 0 * G := by positivity
  refine ⟨f, h5, h6, fun z => ⟨?_, ?_⟩⟩
  · have h10 := h7 z
    rw [le_div_iff₀ hr0] at h10
    linarith
  · have h10 := h8 z
    rw [mul_div_assoc', le_div_iff₀ hr0] at h10
    linarith

/-- **Approximate solutions** of the equation with a large mass `r`. -/
theorem exists_approximate_solution [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r ≥ r₀, ∀ g : v.Domain → ℂ, (∀ p ∈ v.punctures, g p = 0) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g v.interior → ∀ G : ℝ, (∀ z, ‖g z‖ ≤ G) →
        ∃ f : v.Domain → ℂ, (∀ p ∈ v.punctures, f p = 0) ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧ ∀ z, r * ‖f z‖ ≤ C * G ∧
            r * ‖surfaceOperator v X (fun _ => r • (conjCLE : ℂ →L[ℝ] ℂ)) f z - g z‖ ≤ C * G := by
  have h0 (z : v.Domain) : ∃ U ∈ 𝓝 z, HasSolutions v X U := by
    by_cases hz : z ∈ v.interior
    · exact exists_hasSolutions_of_mem hX hz
    · exact exists_hasSolutions_of_mem_punctures hX (not_not.1 hz)
  choose U hU C r₀ hr₀ h using h0
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ fun z => interior_mem_nhds.2 (hU z)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (s := univ) isClosed_univ
    (fun i : t => interior (U i)) (fun _ => isOpen_interior) fun z _ => by
      obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 (ht.ge (mem_univ z))
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hz⟩
  refine ⟨∑ i : t, C i, 1 + ∑ i : t, r₀ i, ?_, fun r hr g hg0 hg G hG => ?_⟩
  · exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hr₀ i).le)
  have hr' (i : t) : r₀ i ≤ r := by
    have h1 := Finset.single_le_sum (f := fun i : t => r₀ i) (fun i _ => (hr₀ i).le)
      (Finset.mem_univ i)
    linarith
  have hsum (z) : ∑ i : t, χ i z = 1 := by
    rw [← finsum_eq_sum_of_fintype, χ.sum_eq_one (mem_univ z)]
  have h1 (i : t) := h i r (hr' i) (fun z => χ i z • g z) (fun p hp => by rw [hg0 p hp, smul_zero])
    ((χ i).contMDiff.contMDiffOn.smul hg)
    (fun z hz => interior_subset (hχ i (subset_closure fun h1 => hz (by
      rw [h1, zero_smul])))) G (fun z => by
        rw [norm_smul, Real.norm_of_nonneg (χ.nonneg i z)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (χ.le_one i z)).trans (hG z))
  choose f hf0 hf hfr using h1
  have hr0 : 0 ≤ r := by
    refine le_trans ?_ hr
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (hr₀ i).le)
  refine ⟨∑ i, f i, fun p hp => ?_, contMDiffOn_finsetSum' fun i _ => hf i, fun z => ⟨?_, ?_⟩⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => hf0 i p hp
  · rw [Finset.sum_apply]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr0).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (hfr i z).1
  · have h2 : g z = ∑ i, χ i z • g z := by
      rw [← Finset.sum_smul, hsum, one_smul]
    rw [surfaceOperator_sum _ fun i _ z hz => mdifferentiableAt_of_contMDiffOn (hf i) hz,
      Finset.sum_apply, h2, ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr0).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (hfr i z).2

end FarFloer.Taubes
