/-
The Laplace equation of a cylinder over a torus seen through an exponential weight.
-/
import Canon.Lemmas.GaugeAnalysis.TorusFraming.TiltedModes
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.CylinderLaplace

/-!
# The tilted Laplacian of a cylinder

Seen through the weight `exp (η t)` the Laplacian of the cylinder is
`u ↦ Δ u - 2 η ∂u + η² u`.  For `0 < |η| ≤ 1/2` it is bijective on all functions that are periodic
in space and decay exponentially, with all derivatives, at a rate at most `|η| / 2`.

## Main results

* `GaugeAnalysis.TorusFraming.exists_tiltedLaplace_eq`: the decaying solution.
* `GaugeAnalysis.TorusFraming.eq_zero_of_tiltedLaplace_eq_zero`: uniqueness.
-/

open MeasureTheory Set EllipticTorus
open scoped ContDiff
open GaugeAnalysis.WebIndexValue

noncomputable section

namespace GaugeAnalysis.TorusFraming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {δ η : ℝ}

omit [DecidableEq ι] in
/-- A mode has length zero or at least one. -/
theorem modeLength_eq_zero_or (n : ι → ℤ) : modeLength n = 0 ∨ 1 ≤ modeLength n := by
  by_cases hn : n = 0
  · exact Or.inl (by simp [hn, modeLength])
  · exact Or.inr (one_le_modeLength hn)

/-- The tilted Laplace equation with a complex right-hand side. -/
theorem exists_tiltedLaplace_eq_complex (hη0 : η ≠ 0) (hη : |η| ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hδη : δ ≤ |η| / 2) {f : ℝ × (ι → ℝ) → ℂ} (hf : IsDecaying δ f) (hp : IsSlicePeriodic f) :
    ∃ u, IsDecaying δ u ∧ IsSlicePeriodic u ∧ ∀ p,
      cylinderLaplace u p - 2 * (η : ℂ) * dirDeriv (1, 0) u p + (η : ℂ) ^ 2 * u p = f p := by
  have hb : ∀ n k, ∃ K, ∀ t, ‖iteratedDeriv k (sliceCoeff f n) t‖ ≤ K * Real.exp (-δ * |t|) :=
    fun n k => by
    obtain ⟨C, hC⟩ := (hf.iterate_dirDeriv (1, 0) k).exists_bound
    exact ⟨C, fun t => by rw [iteratedDeriv_sliceCoeff hδ hf]; exact norm_sliceCoeff_le hC n t⟩
  choose c hc hce hcb using fun n : ι → ℤ => exists_tiltedSecondOrder hη0 hη
    (modeLength_eq_zero_or n) hδ hδη (contDiff_sliceCoeff hδ hf n) (hb n)
  have hwb := exists_weight_bound hδ hf hp (w := c) (B := (4 / |η|) ^ 2)
    fun n k K _ hK => hcb n k K hK
  obtain ⟨hu, hup, huc, hul, hut⟩ := exists_modeSeries hδ hc hwb
  refine ⟨_, hu, hup, fun p => ?_⟩
  have key : ∀ (e : (ι → ℤ) → ℝ → ℂ) (v : ℝ × (ι → ℝ) → ℂ), IsDecaying δ v → IsSlicePeriodic v →
      (∀ n, sliceCoeff v n p.1 = e n p.1) →
        Summable (fun n => character n p.2 * e n p.1) ∧
          ∑' n, character n p.2 * e n p.1 = v p := fun e v hv hvp hve => by
    have hk := kerNorm_coeff_ne_top 0 (hvp p.1) (contDiff_slice hv p.1)
    have e' : coeff (fun x => v (p.1, x)) = fun n => e n p.1 := funext hve
    refine ⟨?_, ?_⟩
    · refine Summable.of_norm ?_
      simpa [e', norm_character] using summable_norm_of_kerNorm hk
    · simpa [e'] using tsum_character_smul_coeff (hvp p.1) (contDiff_slice hv p.1).continuous
        (summable_norm_of_kerNorm hk) p.2
  obtain ⟨hsu, -⟩ := key c _ hu hup fun n => huc n p.1
  have hfun : ∀ n, sliceCoeff (fun p => ∑' n, character n p.2 * c n p.1) n = c n := fun n =>
    funext (huc n)
  obtain ⟨hst, -⟩ := key (fun n => deriv (c n)) _ (hu.dirDeriv (1, 0)) (hup.dirDeriv _) fun n => by
    rw [← (hasDerivAt_sliceCoeff hδ hu n p.1).deriv, hfun]
  obtain ⟨hs2, -⟩ := key (fun n => deriv (deriv (c n))) _ ((hu.dirDeriv (1, 0)).dirDeriv (1, 0))
    ((hup.dirDeriv _).dirDeriv _) fun n => by
    rw [← (hasDerivAt_sliceCoeff hδ (hu.dirDeriv _) n p.1).deriv]
    congr 1
    exact funext fun t => by rw [← (hasDerivAt_sliceCoeff hδ hu n t).deriv, hfun]
  obtain ⟨hsf, hf'⟩ := key (fun n => sliceCoeff f n) f hf hp fun n => rfl
  have hlen : Summable fun n => character n p.2 * ((modeLength n : ℂ) ^ 2 * c n p.1) := by
    refine ((hs2.sub (hst.mul_left (2 * (η : ℂ)))).add (hsu.mul_left ((η : ℂ) ^ 2))).sub hsf
      |>.congr fun n => ?_
    linear_combination character n p.2 * hce n p.1
  have hlap : Summable fun n => character n p.2 *
      (deriv (deriv (c n)) p.1 - (modeLength n : ℂ) ^ 2 * c n p.1) :=
    (hs2.sub hlen).congr fun n => by ring
  rw [hul, hut, ← tsum_mul_left, ← tsum_mul_left, ← hlap.tsum_sub (hst.mul_left _),
    ← (hlap.sub (hst.mul_left _)).tsum_add (hsu.mul_left _), ← hf']
  refine tsum_congr fun n => ?_
  linear_combination character n p.2 * hce n p.1

/-- The decaying periodic solution of the tilted Laplace equation. -/
theorem exists_tiltedLaplace_eq (hη0 : η ≠ 0) (hη : |η| ≤ 1 / 2) (hδ : 0 ≤ δ) (hδη : δ ≤ |η| / 2)
    {f : ℝ × (ι → ℝ) → ℝ} (hf : IsDecaying δ f) (hp : IsSlicePeriodic f) :
    ∃ u, IsDecaying δ u ∧ IsSlicePeriodic u ∧ ∀ p,
      cylinderLaplace u p - 2 * η * dirDeriv (1, 0) u p + η ^ 2 * u p = f p := by
  obtain ⟨u, hu, hup, he⟩ := exists_tiltedLaplace_eq_complex hη0 hη hδ hδη
    (hf.clm_comp Complex.ofRealCLM) (hp.comp _)
  refine ⟨fun p => Complex.reCLM (u p), hu.clm_comp _, hup.comp _, fun p => ?_⟩
  have e := congrArg Complex.reCLM (he p)
  have h1 : dirDeriv (1, 0) (fun q => Complex.reCLM (u q)) p =
      Complex.reCLM (dirDeriv (1, 0) u p) := by
    simp only [dirDeriv]
    rw [fderiv_fun_comp p Complex.reCLM.differentiableAt (hu.1.differentiable (by simp) p)]
    simp
  rw [cylinderLaplace_clm_comp _ hu.1, h1]
  simpa [sq, mul_assoc, Complex.ofRealCLM] using e

/-- A decaying periodic solution without right-hand side is zero. -/
theorem eq_zero_of_tiltedLaplace_eq_zero (hη0 : η ≠ 0) (hη : |η| ≤ 1 / 2) (hδ : 0 ≤ δ)
    {u : ℝ × (ι → ℝ) → ℝ} (hu : IsDecaying δ u) (hp : IsSlicePeriodic u)
    (h : ∀ p, cylinderLaplace u p - 2 * η * dirDeriv (1, 0) u p + η ^ 2 * u p = 0) : u = 0 := by
  let f : ℝ × (ι → ℝ) → ℂ := fun p => Complex.ofRealCLM (u p)
  have hf : IsDecaying δ f := hu.clm_comp _
  have hfp : IsSlicePeriodic f := hp.comp _
  have hd : IsDecaying δ (dirDeriv (1, 0) f) := hf.dirDeriv _
  obtain ⟨A, hA⟩ := hf.exists_bound
  obtain ⟨B, hB⟩ := hd.exists_bound
  have hexp : ∀ {K : ℝ}, (∀ t : ℝ, (0 : ℝ) ≤ K * Real.exp (-δ * |t|)) → ∀ t,
      K * Real.exp (-δ * |t|) ≤ K := fun hK t =>
    mul_le_of_le_one_right (by simpa using hK 0)
      (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))
  have e : ∀ p, cylinderLaplace f p =
      2 * (η : ℂ) * dirDeriv (1, 0) f p - (η : ℂ) ^ 2 * f p := fun p => by
    have h1 : dirDeriv (1, 0) f p = Complex.ofRealCLM (dirDeriv (1, 0) u p) := by
      simp only [f, dirDeriv]
      rw [fderiv_fun_comp p Complex.ofRealCLM.differentiableAt (hu.1.differentiable (by simp) p)]
      simp
    have h2 : cylinderLaplace u p = 2 * η * dirDeriv (1, 0) u p - η ^ 2 * u p := by linarith [h p]
    rw [h1, show f = fun q => Complex.ofRealCLM (u q) from rfl, cylinderLaplace_clm_comp _ hu.1, h2]
    simp
  have hz : ∀ n t, sliceCoeff f n t = 0 := by
    intro n
    refine congrFun (eq_zero_of_tiltedSecondOrder hη0 hη (modeLength_eq_zero_or n) (C := max A B)
      (hasDerivAt_sliceCoeff hδ hf n) (fun t => ?_) fun t => ⟨?_, ?_⟩)
    · refine (hasDerivAt_sliceCoeff hδ hd n t).congr_deriv ?_
      have h1 := sliceCoeff_cylinderLaplace hf hfp n t
      have hi : ∀ {g : ℝ × (ι → ℝ) → ℂ}, IsDecaying δ g →
          IntegrableOn (fun x => character (-n) x • g (t, x)) (unitCube ι) := fun hg =>
        integrable_character_smul (integrableOn_unitCube (contDiff_slice hg t).continuous) _
      have h3 : sliceCoeff (cylinderLaplace f) n t =
          2 * (η : ℂ) * sliceCoeff (dirDeriv (1, 0) f) n t - (η : ℂ) ^ 2 * sliceCoeff f n t := by
        simp only [sliceCoeff, coeff, e]
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub ((hi hd).const_mul _) ((hi hf).const_mul _)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp; ring)
      linear_combination -h1 + h3
    · exact (norm_sliceCoeff_le hA n t).trans ((hexp (fun s => (norm_nonneg _).trans
        (hA (s, 0))) t).trans (le_max_left _ _))
    · exact (norm_sliceCoeff_le hB n t).trans ((hexp (fun s => (norm_nonneg _).trans
        (hB (s, 0))) t).trans (le_max_right _ _))
  funext p
  have hsl := contDiff_slice hf p.1
  have hcz : coeff (fun x => f (p.1, x)) = fun _ => 0 := funext fun n => hz n p.1
  have e' := tsum_character_smul_coeff (hfp p.1) hsl.continuous
    (by simp [hcz, summable_zero]) p.2
  simp only [hcz, smul_zero, tsum_zero] at e'
  simpa [f] using e'.symm

end GaugeAnalysis.TorusFraming

end
