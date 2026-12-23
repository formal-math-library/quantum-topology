/-
The root along a path on which `u` is a square.
-/
import Canon.FurtherTheory.RamifiedRoot
import Canon.Lemmas.Checks.RiemannTheta
import Canon.Lemmas.FurtherTheory.FinitePart.Series
import Canon.Lemmas.FurtherTheory.LogCurve.Marking
import Canon.Lemmas.FurtherTheory.NonperturbativeKernel
import Canon.Lemmas.FurtherTheory.RamifiedRoot.PrimeFactor
import Canon.Lemmas.FurtherTheory.RamifiedRoot.Cases

/-!
# The root along a path on which `u` is a square

Let `u` be a multiple of `t²` along a path from a ramification point, and let the Bergman kernel be
continuous along the path and its image, up to its double pole.  Then there is a root, unless the
theta function vanishes.

## Main results

* `FurtherTheory.exists_theta_ne_zero`: for some characteristic the theta function vanishes at
  neither of two points.
* `FurtherTheory.exists_isLogBranch`: there is a branch of the logarithm.
* `FurtherTheory.exists_isRamifiedRoot_of_path`: there is a root.
-/

noncomputable section

open Filter Set TopologicalRecursion RiemannSurface
open scoped Topology Manifold ContDiff

namespace FurtherTheory

/-- For some characteristic the theta function vanishes at neither of two points. -/
theorem exists_theta_ne_zero {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : (τ.map Complex.im).PosDef)
    (μ w w' : Fin g → ℂ) :
    ∃ ν, thetaWithCharacteristic τ μ ν w ≠ 0 ∧ thetaWithCharacteristic τ μ ν w' ≠ 0 := by
  obtain ⟨c, hc⟩ := Checks.RiemannTheta.exists_thetaWithCharacteristic_ne_zero hτ μ 0
  set b : Fin g → ℂ := fun i => c i
  let ν : ℂ → Fin g → ℂ := fun t => b - w + t • (w - w')
  have hν : ∀ t v, thetaWithCharacteristic τ μ (ν t) v = thetaWithCharacteristic τ μ 0 (v + ν t) :=
    fun t v => by simp only [thetaWithCharacteristic, thetaTerm, add_zero]
  have hd : ∀ v, Differentiable ℂ fun t => thetaWithCharacteristic τ μ 0 (v + ν t) := fun v =>
    (Checks.RiemannTheta.differentiable_thetaWithCharacteristic hτ μ 0).comp
      (f := fun t => v + ν t) (by fun_prop)
  have h1 : ∀ᶠ t in 𝓝[≠] 0, thetaWithCharacteristic τ μ 0 (w' + ν t) ≠ 0 := by
    by_contra h
    rw [not_eventually] at h
    have h2 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (fun t _ => (hd w').analyticAt t) isPreconnected_univ (mem_univ 0)
      (h.mono fun t ht => not_not.1 ht) (mem_univ 1)
    refine hc (Eq.trans (congrArg _ ?_) h2)
    simp only [ν, one_smul]
    abel
  have h3 : ∀ᶠ t in 𝓝 0, thetaWithCharacteristic τ μ 0 (w + ν t) ≠ 0 :=
    (hd w).continuous.continuousAt.eventually_ne (by simpa [ν] using hc)
  obtain ⟨t, ht, ht'⟩ := (h1.and (mem_nhdsWithin_of_mem_nhds h3)).exists
  exact ⟨ν t, by rwa [hν], by rwa [hν]⟩

/-- There is a branch of `log ℓ` along each path on which `ℓ` is continuous without zeros. -/
theorem exists_isLogBranch {X : Type*} {ℓ : X → ℂ} {γ : ℝ → X} (h : Continuous fun t => ℓ (γ t))
    (h0 : ∀ t, ℓ (γ t) ≠ 0) : ∃ v, IsLogBranch ℓ γ v := by
  obtain ⟨v, ⟨-, hv⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨_, h⟩ (a₀ := 0) (Complex.exp_log (h0 0)) h0
  exact ⟨v, v.continuous.continuousOn, fun t _ => congrFun hv t⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : X → X} {hη : IsPeriodData A B η τ} {hσ : IsInversion x ℓ σ} {vA vB : Fin g → ℝ → ℂ}
  {γ : ℝ → X} {v : ℝ → ℂ} {k : ℂ} {R R' M : ℝ → ℝ → ℂ}

/-- The integrals over `[s, 1]` of a continuous function tend to that over `[0, 1]`. -/
theorem tendsto_integral_right {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun s => ∫ t in s..1, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
  have h := intervalIntegral.continuousOn_primitive_interval_left (μ := MeasureTheory.volume)
    (a := 0) (b := 1) (f := f) (by rw [uIcc_of_le zero_le_one]; exact hf.integrableOn_Icc)
  rw [uIcc_of_le zero_le_one] at h
  exact (h 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT zero_lt_one))

/-- Along a path on which `u` is a multiple of `t²` there is a root, unless the theta function
vanishes. -/
theorem exists_isRamifiedRoot_of_path
    (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) (hv : IsLogBranch ℓ γ v)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ) (ha : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S.ramification ↔ s = 0)
    (hk : k ≠ 0) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, formAlong S.du γ t = k * t)
    (h1' : ∀ t ∈ Ioc (0 : ℝ) 1, formAlong S.du (σ ∘ γ) t = -k * t)
    (hf : ∀ i, ContinuousOn (formAlong (η i) γ) (Icc 0 1) ∧
      ContinuousOn (formAlong (η i) (σ ∘ γ)) (Icc 0 1))
    (hR : Continuous (Function.uncurry R)) (hR' : Continuous (Function.uncurry R'))
    (hM : Continuous (Function.uncurry M))
    (h2 : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, a ≠ b →
      formAlong (fun q => formAlong (S.bergman q) γ b) γ a = (1 / (a - b) ^ 2 : ℝ) + R a b)
    (h2' : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, a ≠ b →
      formAlong (fun q => formAlong (S.bergman q) (σ ∘ γ) b) (σ ∘ γ) a =
        (1 / (a - b) ^ 2 : ℝ) + R' a b)
    (h3 : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1,
      formAlong (fun q => formAlong (S.bergman q) (σ ∘ γ) b) γ a = M a b) :
    ∃ z : ℝ → ℂ, ∀ (μ ν : Fin g → ℂ) (ħ : ℂ),
      let ζ := thetaArgument τ (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t)
        (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t) ħ
      thetaWithCharacteristic τ μ ν ζ ≠ 0 →
      thetaWithCharacteristic τ μ ν
        (ζ + fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)) ≠ 0 →
      ∃ r T, IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ ^ 2 = k / 2 := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hκ0 : κ ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hκ
    exact div_ne_zero hk two_ne_zero hκ.symm
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => t ^ 2 / 2) t = t := fun t => by
    simp
  obtain ⟨C, hC, hlim⟩ := exists_tendsto_mul_primeFactor (S := S) (φ := fun t => t ^ 2 / 2)
    (k := k) (k' := -k) (γ := γ) (δ := σ ∘ γ) (fun t _ => by fun_prop) (fun t ht => by
      rw [hd]; exact ht.1) (hd 0) (by rw [funext hd]; simp) hk (neg_ne_zero.2 hk) hR hR' hM
    (fun t ht => by rw [hd, h1 t (Ioc_subset_Icc_self ht)])
    (fun t ht => by rw [hd, h1' t ht]) h2 h2' h3
  refine ⟨fun s => κ * s, fun μ ν ħ => ?_⟩
  intro ζ hζ hζa
  set a : Fin g → ℂ := fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)
  have hdu : ContinuousOn (formAlong S.du γ) (Icc 0 1) :=
    (by fun_prop : Continuous fun t : ℝ => k * t).continuousOn.congr h1
  have hc : ContinuousOn (fun t : ℝ => -v t * (-k * t)) (Icc 0 1) :=
    hv.1.fun_neg.fun_mul (by fun_prop)
  have e1 := (tendsto_integral_right (hv.1.fun_mul hdu)).add (tendsto_integral_right hc)
  have e2 : Tendsto (fun s i => (∫ t in s..1, formAlong (η i) γ t) +
      ∫ t in s..1, formAlong (η i) (σ ∘ γ) t) (𝓝[>] (0 : ℝ)) (𝓝 a) :=
    tendsto_pi_nhds.2 fun i =>
      (tendsto_integral_right (hf i).1).add (tendsto_integral_right (hf i).2)
  have e3 := ((Checks.RiemannTheta.differentiable_thetaWithCharacteristic
    (Marking.isSymm_and_posDef hη).2 μ ν).continuous.tendsto (ζ + a)).comp (e2.const_add ζ)
  have e4 := ((e1.div_const ħ).cexp.mul hlim).mul (e3.div_const (thetaWithCharacteristic τ μ ν ζ))
  have e5 := e4.const_mul κ
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (κ * (Complex.exp
    (((∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t) +
      ∫ t in (0 : ℝ)..1, -v t * (-k * t)) / ħ) * C *
        (thetaWithCharacteristic τ μ ν (ζ + a) / thetaWithCharacteristic τ μ ν ζ))) two_pos
  rw [← hr] at e5
  obtain ⟨T, hT, hT0⟩ := (exists_sq_eq_thetaMean_iff (τ := τ) (μ := μ) (ν := ν) (w := ζ + a)
    (w' := ζ)
    (fun q => constantCoeff_finitePartSeries S (fun s => κ * s) (Sum.elim (fun _ => 1) q)
      (Sum.elim ![γ, σ ∘ γ] B)) (fun q => constantCoeff_chainSeries S q B)).2 ⟨hζa, hζ⟩
  refine ⟨r, T, (Supplements.RamifiedRoot.isRamifiedRoot_and_mem_iff.2
    ⟨h, hv, hγ, ha, by fun_prop, fun s hs => ?_, ?_, ?_, hT, hT0⟩).1⟩
  · have h4 : ∫ t in (0 : ℝ)..s, formAlong S.du γ t = ∫ t in (0 : ℝ)..s, k * t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hs.1] at ht
        exact h1 t ⟨ht.1, ht.2.trans hs.2⟩
    rw [h4, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_id,
      mul_pow, hκ]
    push_cast
    ring
  · rintro rfl
    rw [zero_pow two_ne_zero] at hr
    exact mul_ne_zero hκ0 (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hC)
      (div_ne_zero hζa hζ)) hr.symm
  · refine e5.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have h5 : (∫ t in (0 : ℝ)..1, cut s v t * formAlong S.du (cut s γ) t) +
        ∫ t in (0 : ℝ)..1, (-cut s v) t * formAlong S.du (σ ∘ cut s γ) t =
          (∫ t in s..1, v t * formAlong S.du γ t) + ∫ t in s..1, -v t * (-k * t) := by
      refine congrArg₂ (· + ·) (integral_mul_formAlong_cut hs' v S.du γ)
        ((integral_mul_formAlong_cut hs' (-v) S.du (σ ∘ γ)).trans ?_)
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hs.2.le] at ht
      exact congrArg (-v t * ·) (h1' t ⟨hs.1.trans_le ht.1, ht.2⟩)
    have h6 : (fun i => integralAlong (η i) (cut s γ) + integralAlong (η i) (σ ∘ cut s γ)) =
        fun i => (∫ t in s..1, formAlong (η i) γ t) + ∫ t in s..1, formAlong (η i) (σ ∘ γ) t :=
      funext fun i => congrArg₂ (· + ·) (integralAlong_cut hs' (η i) γ)
        (integralAlong_cut hs' (η i) (σ ∘ γ))
    rw [nonperturbativeKernel_eq _ _ _ _ _ _ hη]
    simp only [Fin.sum_univ_two]
    refine Eq.trans ?_ (congrArg₂ (fun u w => κ * s * (Complex.exp (u / ħ) *
      primeFactor S ![cut s γ, σ ∘ cut s γ] * (thetaWithCharacteristic τ μ ν (ζ + w) /
        thetaWithCharacteristic τ μ ν ζ))) h5 h6).symm
    simp only [Function.comp_apply]
    rw [mul_assoc κ, mul_left_comm _ (s : ℂ), mul_assoc (s : ℂ)]
    rfl

end FurtherTheory

end
