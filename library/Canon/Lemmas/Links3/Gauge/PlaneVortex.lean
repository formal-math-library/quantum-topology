/-
The radially symmetric vortices of the Euclidean plane.
-/
import Canon.Lemmas.Links3.Gauge.RadialVortex
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The radially symmetric vortices of the Euclidean plane

## Main results

* `Published3.Gauge.exists_isVortexOn_univ`: for every `N` there is a smooth vortex on the whole
  plane with a zero of order `N` at the origin and no other zero.
* `Published3.Gauge.existsUnique_isRadialVortex`: the functions of a radially symmetric vortex of
  degree `N` exist and are unique.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate
open Complex (I)

namespace Published3.Gauge

/-- The derivative of a function of the squared radius. -/
private theorem hasFDerivAt_comp_normSq {f : ℝ → ℝ} {f' : ℝ} {z : ℂ}
    (hf : HasDerivWithinAt f f' (Ici 0) (‖z‖ ^ 2)) :
    HasFDerivAt (fun w : ℂ => f (‖w‖ ^ 2)) (f' • 2 • innerSL ℝ z) z :=
  hasFDerivWithinAt_univ.1 (hf.comp_hasFDerivWithinAt z
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.hasFDerivWithinAt
    fun w _ => mem_Ici.2 (by positivity))

/-- A smooth solution of the equations in terms of `σ = |z|²` gives a smooth vortex on the whole
plane, with a zero of order `N` at the origin and no other zero. -/
theorem isVortexOn_of_sq {N : ℕ} {q v u : ℝ → ℝ} (hv : ContDiffOn ℝ ∞ v (Ici 0))
    (hu : ContDiffOn ℝ ∞ u (Ici 0)) (hvu : ∀ σ, 0 ≤ σ → HasDerivWithinAt v (u σ) (Ici 0) σ)
    (hode : ∀ σ, 0 ≤ σ →
      u σ + σ * derivWithin u (Ici 0) σ = q σ * (σ ^ N * Real.exp (v σ) - 1)) :
    IsVortexOn (fun z => 4 * q (‖z‖ ^ 2))
      (fun z => -u (‖z‖ ^ 2) • Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj z)))
      (fun z => Real.exp (v (‖z‖ ^ 2) / 2) * z ^ N) univ := by
  have hn : ∀ z : ℂ, (0 : ℝ) ≤ ‖z‖ ^ 2 := fun z => by positivity
  have hvs : ContDiff ℝ ∞ fun z : ℂ => v (‖z‖ ^ 2) := hv.comp_contDiff (contDiff_norm_sq ℝ) hn
  have hus : ContDiff ℝ ∞ fun z : ℂ => u (‖z‖ ^ 2) := hu.comp_contDiff (contDiff_norm_sq ℝ) hn
  have hA : ContDiff ℝ ∞ fun z : ℂ => -u (‖z‖ ^ 2) •
      Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj z)) :=
    hus.neg.smul (contDiff_const.clm_comp
      ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp Complex.conjCLE.contDiff))
  refine ⟨hA.contDiffOn, contDiffOn_univ.2
    ((Complex.ofRealCLM.contDiff.comp (hvs.div_const 2).exp).mul (contDiff_id.pow N)),
    fun z _ => ?_, fun z _ => ?_⟩
  · have h1 := (Complex.ofRealCLM.hasFDerivAt.comp z
      ((hasFDerivAt_comp_normSq (hvu _ (hn z))).mul_const (1 / 2)).exp).mul
      ((hasFDerivAt_id (𝕜 := ℝ) z).pow N)
    have h2 := (h1.congr_of_eventuallyEq (.of_forall fun w => by
      simp [div_eq_mul_inv] : (fun w : ℂ => (Real.exp (v (‖w‖ ^ 2) / 2) : ℂ) * w ^ N) =ᶠ[𝓝 z]
        _)).fderiv
    simp only [sectionDerivative, h2]
    simp [div_eq_mul_inv]
    linear_combination (Complex.exp (v (‖z‖ ^ 2) * 2⁻¹) * (N * z ^ (N - 1)) +
      u (‖z‖ ^ 2) * z.re * Complex.exp (v (‖z‖ ^ 2) * 2⁻¹) * z ^ N) * Complex.I_sq
  · set u' := derivWithin u (Ici 0) (‖z‖ ^ 2)
    have hu' : HasDerivWithinAt u u' (Ici 0) (‖z‖ ^ 2) :=
      (hu.differentiableOn (by simp) _ (hn z)).hasDerivWithinAt
    have h1 : ∀ b c : ℂ, fderiv ℝ (fun w => -u (‖w‖ ^ 2) •
        Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj w))) z b c =
        -(u' * (2 * inner ℝ z b) * (conj z * c).im + u (‖z‖ ^ 2) * (conj b * c).im) := fun b c => by
      have h3 := (hA.differentiable (by simp) z).hasFDerivAt.clm_apply (hasFDerivAt_const c z)
      have h4 := (hasFDerivAt_comp_normSq hu').neg.mul (Complex.imCLM.hasFDerivAt.comp z
        ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := z)).mul_const c))
      have h5 := DFunLike.congr_fun (h3.unique h4) b
      simp at h5
      rw [h5]
      simp
      ring
    have h2 : ‖(Real.exp (v (‖z‖ ^ 2) / 2) : ℂ) * z ^ N‖ ^ 2 =
        (‖z‖ ^ 2) ^ N * Real.exp (v (‖z‖ ^ 2)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, mul_pow,
        ← Real.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero, ← pow_mul, ← pow_mul,
        mul_comm N, mul_comm]
    have h3 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [h1, h1, h2]
    simp
    linear_combination -2 * hode _ (hn z) - 2 * u' * h3

/-- On the Euclidean plane there is, for every `N`, a smooth vortex with a zero of order `N` at the
origin and no other zero. -/
theorem exists_isVortexOn_univ (N : ℕ) : ∃ (A : ℂ → ℂ →L[ℝ] ℝ) (g : ℂ → ℝ),
    (∀ z, 0 < g z) ∧ IsVortexOn (fun _ => 1) A (fun z => g z * z ^ N) univ := by
  obtain ⟨v, u, hv, hu, -, -, hvu, hode⟩ :=
    SeibergWitten.SolidTorus.exists_smooth_radialVortex (q := fun _ => 1 / 4) contDiff_const
      (fun _ _ => by norm_num) (L := 1 / 4) (fun _ _ => le_rfl)
      (by simpa using tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4)) N
  have h := isVortexOn_of_sq hv hu hvu hode
  beta_reduce at h
  rw [mul_one_div_cancel four_ne_zero] at h
  exact ⟨_, _, fun z => Real.exp_pos _, h⟩

/-- On the Euclidean plane the functions of a radially symmetric vortex of degree `N` exist and are
unique. -/
theorem existsUnique_isRadialVortex (N : ℕ) : ∃ f a, IsRadialVortex (fun _ => 1) N f a ∧
    (∀ r, 0 < r → f r ≤ 1) ∧
    ∀ f' a', IsRadialVortex (fun _ => 1) N f' a' → EqOn f' f (Ioi 0) ∧ EqOn a' a (Ioi 0) := by
  obtain ⟨v, w, h, -, hle, -⟩ :=
    SeibergWitten.SolidTorus.exists_isRadialVortex (q := fun _ => 1 / 4) continuousOn_const
      (fun _ _ => by norm_num) (L := 1 / 4) (fun _ _ => le_rfl)
      (by simpa using tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4)) N
  have h1 := isRadialVortex_of_sq h
  norm_num at h1
  refine ⟨_, _, h1, fun r hr => ?_, fun f a h2 => ?_⟩
  · rw [← sq_le_one_iff₀ (by positivity), sq_pow_mul_exp]
    exact hle _ (pow_pos hr 2).le
  · obtain ⟨v', w', h3, h4⟩ := h2.exists_isRadialVortex_sq (C := 1) (by simp)
    have h5 : EqOn f (fun r => r ^ N * Real.exp (v (r ^ 2) / 2)) (Ioi 0) := fun r hr => by
      rw [(h4 r hr).1, h3.eq (fun _ _ => by norm_num) h (pow_pos hr 2).le]
    exact ⟨h5, h2.eqOn_form h1 h5⟩

end Published3.Gauge
