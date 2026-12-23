/-
The periods of the volume form of the three-sphere pulled back to a manifold.
-/
import Canon.Lemmas.Analysis.Multiplicity
import Canon.Lemmas.Analysis.RadialCone
import Canon.Lemmas.Geometry.Manifold.ChainStokes
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Periods of the volume form of the three-sphere

Let `ι` be a smooth map of a manifold to the unit sphere of `ℝ⁴`. The pull-back of the three-form
`ι_y det`, whose integral over the unit sphere is `2π²`, has integrals in `2π² ℤ` over smooth
singular cycles. The cones over the images of the simplices of a cycle cover the unit ball with a
signed multiplicity `N`. Stokes' formula shows that the directional derivatives of `N` vanish
inside the ball, so it is an integer near the origin, and the integral over the cycle is four times
the integral of `N` over a ball around the origin, divided by the fourth power of the radius.

## Main results

* `Manifold.exists_chainIntegral_sphereForm_eq`: the periods are integral multiples of `2π²`.
-/

open MeasureTheory Set Filter RadialCone
open scoped Manifold ContDiff Topology Convolution Real

universe u

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {ι : M → (Fin 4 → ℝ)}

/-- A form on `ℝ⁴` as a form on the manifold `ℝ⁴`. -/
abbrev coordForm {k : ℕ} (β : (Fin 4 → ℝ) → (Fin 4 → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    (y : (Fin 4 → ℝ)) → TangentSpace 𝓘(ℝ, (Fin 4 → ℝ)) y [⋀^Fin k]→L[ℝ] ℝ :=
  β

/-- A simplex followed by a map to `ℝ⁴` has a smooth extension in the unit sphere along which
pull-backs of forms are integrated in coordinates. -/
theorem SmoothSimplex.exists_coordinates (hι : ContMDiff I 𝓘(ℝ, (Fin 4 → ℝ)) ∞ ι)
    (hS : ∀ x, ∑ i, ι x i ^ 2 = 1) (σ : SmoothSimplex I M 3) :
    ∃ (V : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → (Fin 4 → ℝ)), IsOpen V ∧
      {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} ⊆ V ∧ ContDiffOn ℝ ∞ f V ∧
      (∀ x, ∑ i, f x i ^ 2 = 1) ∧ ∀ β : (Fin 4 → ℝ) → (Fin 4 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ,
        σ.integral I (pullback I 𝓘(ℝ, (Fin 4 → ℝ)) ι (coordForm β)) =
          ∫ x in {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1},
            β (f x) fun j => fderiv ℝ f x (Pi.single j 1) := by
  obtain ⟨V, g, hV, hsub, hg, hσ⟩ := σ.exists_contMDiffOn_affine
  refine ⟨V, ι ∘ g, hV, hsub, contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hg),
    fun x => hS (g x), fun β => ?_⟩
  refine setIntegral_congr_fun (AffineSimplex.isClosed 3).measurableSet fun x hx => ?_
  refine (σ.integrand_eq _ hV hsub hg hσ hx).trans ?_
  have hgx : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) I g x :=
    ((hg x (hsub hx)).contMDiffAt (hV.mem_nhds (hsub hx))).mdifferentiableAt (by simp)
  have hd := mfderiv_comp x ((hι (g x)).mdifferentiableAt (by simp)) hgx
  rw [mfderiv_eq_fderiv] at hd
  show β (ι (g x)) (fun j => mfderiv I 𝓘(ℝ, (Fin 4 → ℝ)) ι (g x)
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g x (Pi.single j 1))) = _
  exact congrArg (β (ι (g x))) (funext fun j =>
    (congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) => T (Pi.single j 1)) hd).symm)

/-- The integral of the indicator of a centred ball along the cone over a map to the unit
sphere. -/
theorem setIntegral_cone_ball {V : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → (Fin 4 → ℝ)} (hV : IsOpen V)
    (hsub : {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} ⊆ V) (hf : ContDiffOn ℝ ∞ f V)
    (hS : ∀ x, ∑ i, f x i ^ 2 = 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∫ p in coneDomain, {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < r ^ 2}.indicator 1 (cone f p) *
        (fderiv ℝ (cone f) p).det =
      r ^ 4 / 4 * ∫ x in {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}, jacobian f x := by
  let G : ℝ → (Fin 3 → ℝ) → ℝ := fun t x => (Iio r).indicator (fun t => t ^ 3) t * jacobian f x
  have hq : ∀ p ∈ coneDomain, ∑ i, cone f p i ^ 2 = p 0 ^ 2 := fun p _ => by
    simp [cone, mul_pow, ← Finset.mul_sum, hS]
  have e : ∀ p ∈ coneDomain, {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < r ^ 2}.indicator 1 (cone f p) *
      (fderiv ℝ (cone f) p).det = G (p 0) (Fin.tail p) := fun p hp => by
    have h0 : 0 ≤ p 0 := hp.1.1.le
    have hiff : (cone f p ∈ {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < r ^ 2}) ↔ p 0 ∈ Iio r := by
      rw [mem_ofPred_eq, hq p hp, mem_Iio]
      exact pow_lt_pow_iff_left₀ h0 hr.le (by norm_num)
    rw [(det_fderiv_cone hV hf (hsub hp.2)).2]
    by_cases h : p 0 ∈ Iio r
    · simp only [G, indicator_of_mem h, indicator_of_mem (hiff.2 h), Pi.one_apply]
      ring
    · simp [G, indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h)]
  rw [setIntegral_congr_fun measurableSet_coneDomain e, setIntegral_coneDomain (G := G),
    ← integral_const_mul]
  · refine setIntegral_congr_fun (AffineSimplex.isClosed 3).measurableSet fun x _ => ?_
    simp only [G, intervalIntegral.integral_mul_const]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Iio,
      show Ioc (0 : ℝ) 1 ∩ Iio r = Ioo 0 r by
        ext t
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hr1.le⟩, h.2⟩⟩,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_pow]
    ring
  · have hc : IntegrableOn (fun q : ℝ × (Fin 3 → ℝ) => q.1 ^ 3 * jacobian f q.2)
        (Ioo (0 : ℝ) 1 ×ˢ {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}) :=
      IntegrableOn.mono_set (ContinuousOn.integrableOn_compact
        (isCompact_Icc.prod (AffineSimplex.isCompact 3))
        ((continuous_fst.pow 3).continuousOn.mul (((continuousOn_jacobian hV hf).mono hsub).comp
          continuous_snd.continuousOn fun q hq => hq.2)))
        (prod_mono Ioo_subset_Icc_self subset_rfl)
    refine IntegrableOn.congr_fun
      (hc.indicator ((measurableSet_Iio (a := r)).preimage measurable_fst))
      (fun q _ => ?_) (measurableSet_Ioo.prod (AffineSimplex.isClosed 3).measurableSet)
    by_cases h : q.1 ∈ Iio r <;> simp [G, h]

/-- The signed multiplicity of the cone over a map of the simplex to the sphere. -/
theorem exists_coneMultiplicity {V : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → (Fin 4 → ℝ)}
    (hV : IsOpen V)
    (hsub : {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} ⊆ V) (hf : ContDiffOn ℝ ∞ f V) :
    ∃ N : (Fin 4 → ℝ) → ℝ, Integrable N ∧ (∀ y, ∃ n : ℤ, N y = n) ∧
      ∀ ρ : (Fin 4 → ℝ) → ℝ, Measurable ρ → (∃ C, ∀ y, |ρ y| ≤ C) →
        ∫ p in coneDomain, ρ (cone f p) * (fderiv ℝ (cone f) p).det = ∫ y, ρ y * N y := by
  refine exists_signed_multiplicity volume measurableSet_coneDomain
    (fun p hp => (det_fderiv_cone hV hf (hsub hp.2)).1) ?_
  have hK : IsCompact ((fun q : ℝ × (Fin 3 → ℝ) => (Fin.cons q.1 q.2 : (Fin 4 → ℝ))) ''
      (Icc (0 : ℝ) 1 ×ˢ {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1})) :=
    (isCompact_Icc.prod (AffineSimplex.isCompact 3)).image
      (continuous_pi fun j => by
        induction j using Fin.cases with
        | zero => exact continuous_fst
        | succ j => exact (continuous_apply j).comp continuous_snd)
  have hc : ContinuousOn (fun p : (Fin 4 → ℝ) => p 0 ^ 3 * jacobian f (Fin.tail p))
      ((fun q : ℝ × (Fin 3 → ℝ) => (Fin.cons q.1 q.2 : (Fin 4 → ℝ))) ''
        (Icc (0 : ℝ) 1 ×ˢ {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1})) := by
    refine ((continuous_apply 0).pow 3).continuousOn.mul
      (((continuousOn_jacobian hV hf).mono hsub).comp
        (continuous_pi fun j => continuous_apply j.succ).continuousOn ?_)
    rintro p ⟨q, hq, rfl⟩
    simpa [Fin.tail_cons] using hq.2
  refine ((hc.integrableOn_compact hK).mono_set fun p hp =>
    ⟨(p 0, Fin.tail p), ⟨Ioo_subset_Icc_self hp.1, hp.2⟩, Fin.cons_self_tail p⟩).congr_fun
      (fun p hp => ?_) measurableSet_coneDomain
  exact (det_fderiv_cone hV hf (hsub hp.2)).2.symm

variable [IsManifold I ∞ M]

/-- A cycle of maps to the sphere has a signed multiplicity of its cone, an integrable function
with integer values and with vanishing directional derivatives inside the ball. -/
theorem exists_cycleMultiplicity (hι : ContMDiff I 𝓘(ℝ, (Fin 4 → ℝ)) ∞ ι)
    (hS : ∀ x, ∑ i, ι x i ^ 2 = 1) (z : SmoothSimplex I M 3 →₀ ℤ) (hz : chainBoundary 2 z = 0) :
    ∃ N : (Fin 4 → ℝ) → ℝ, Integrable N ∧ (∀ y, ∃ n : ℤ, N y = n) ∧
      (∀ ρ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
        (∀ y : (Fin 4 → ℝ), ∑ i, y i ^ 2 = 1 → ρ y = 0) → ∀ e, ∫ y, fderiv ℝ ρ y e * N y = 0) ∧
      ∀ r : ℝ, 0 < r → r < 1 → ∫ y, {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < r ^ 2}.indicator 1 y * N y =
        r ^ 4 / 4 * chainIntegral I (pullback I 𝓘(ℝ, (Fin 4 → ℝ)) ι (coordForm sphereForm)) z := by
  choose V f hV hsub hf hf1 hint using fun σ : SmoothSimplex I M 3 =>
    SmoothSimplex.exists_coordinates hι hS σ
  choose N hN hNint hNρ using fun σ => exists_coneMultiplicity (hV σ) (hsub σ) (hf σ)
  refine ⟨fun y => ∑ σ ∈ z.support, (z σ : ℝ) * N σ y,
    integrable_finsetSum _ fun σ _ => (hN σ).const_mul _, fun y => ?_, ?_, ?_⟩
  · choose n hn using fun σ => hNint σ y
    exact ⟨∑ σ ∈ z.support, z σ * n σ, by push_cast [hn]; rfl⟩
  all_goals
    have key : ∀ ρ : (Fin 4 → ℝ) → ℝ, Measurable ρ → (∃ C, ∀ y, |ρ y| ≤ C) →
        ∫ y, ρ y * ∑ σ ∈ z.support, (z σ : ℝ) * N σ y = ∑ σ ∈ z.support, (z σ : ℝ) *
          ∫ p in coneDomain, ρ (cone (f σ) p) * (fderiv ℝ (cone (f σ)) p).det := by
      intro ρ hρ hρb
      obtain ⟨C, hC⟩ := hρb
      simp only [Finset.mul_sum, fun σ => hNρ σ ρ hρ ⟨C, hC⟩, ← integral_const_mul]
      rw [integral_finsetSum _ fun σ _ => ((hN σ).const_mul _).bdd_mul (c := C)
        hρ.aestronglyMeasurable (Eventually.of_forall fun y => by simpa using hC y)]
      exact Finset.sum_congr rfl fun σ _ => integral_congr_ae
        (Eventually.of_forall fun y => by ring)
    have hchain : ∀ β : (Fin 4 → ℝ) → (Fin 4 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ,
        chainIntegral I (pullback I 𝓘(ℝ, (Fin 4 → ℝ)) ι (coordForm β)) z = ∑ σ ∈ z.support,
            (z σ : ℝ) *
          ∫ x in {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1},
            β (f σ x) fun j => fderiv ℝ (f σ) x (Pi.single j 1) := fun β => by
      rw [chainIntegral, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun σ _ => by rw [zsmul_eq_mul, hint]
  · intro ρ hρ hsupp hzero e
    let g : (Fin 4 → ℝ) → ℝ := fun y => fderiv ℝ ρ y e
    have hg : Continuous g := (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hgc : HasCompactSupport g := hsupp.fderiv_apply ℝ e
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
    rw [key g hg.measurable ⟨C, fun y => by simpa using hC y⟩]
    obtain ⟨θ, hθ, hdθ⟩ := exists_extDeriv_eq_coneForm_sub hρ e
    have hform : pullback I 𝓘(ℝ, (Fin 4 → ℝ)) ι (coordForm (coneForm g)) =
        Manifold.extDeriv I (pullback I 𝓘(ℝ, (Fin 4 → ℝ)) ι (coordForm θ)) := by
      rw [extDeriv_pullback (I' := 𝓘(ℝ, (Fin 4 → ℝ))) ((isSmoothForm_self_iff θ).2 hθ) hι,
        extDeriv_self]
      funext x
      show (coneForm g (ι x)).compContinuousLinearMap _ =
        (_root_.extDeriv θ (ι x)).compContinuousLinearMap _
      rw [hdθ, hzero (ι x) (hS x), zero_smul, sub_zero]
    have h0 : chainIntegral I (pullback I 𝓘(ℝ, (Fin 4 → ℝ)) ι (coordForm (coneForm g))) z = 0 := by
      rw [hform, chainIntegral_extDeriv_three
        (IsSmoothForm.pullback ((isSmoothForm_self_iff θ).2 hθ) hι), hz, map_zero]
    rw [hchain] at h0
    refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h0
    rw [setIntegral_cone (hV σ) (hsub σ) (hf σ) hg]
    rfl
  · intro r hr hr1
    have hm : MeasurableSet {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < r ^ 2} :=
      (isOpen_lt (by fun_prop) continuous_const).measurableSet
    rw [key _ (measurable_one.indicator hm) ⟨1, fun y => by
      by_cases h : y ∈ {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < r ^ 2} <;> simp [h]⟩, hchain,
          Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [setIntegral_cone_ball (hV σ) (hsub σ) (hf σ) (hf1 σ) hr hr1]
    show _ = r ^ 4 / 4 * ((z σ : ℝ) * ∫ x in _, jacobian (f σ) x)
    ring

/-- An integrable function with integer values whose directional derivatives vanish inside the
unit ball is almost everywhere equal to an integer near the origin. -/
theorem exists_ae_eq_intCast {N : (Fin 4 → ℝ) → ℝ} (hN : Integrable N)
    (hint : ∀ y, ∃ n : ℤ, N y = n)
    (hder : ∀ ρ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
      (∀ y : (Fin 4 → ℝ), ∑ i, y i ^ 2 = 1 → ρ y = 0) → ∀ e, ∫ y, fderiv ℝ ρ y e * N y = 0) :
    ∃ m : ℤ, ∀ᵐ y : (Fin 4 → ℝ), y ∈ Metric.ball (0 : (Fin 4 → ℝ)) (1 / 4) → N y = m := by
  let φ : ℕ → ContDiffBump (0 : (Fin 4 → ℝ)) := fun n =>
    ⟨1 / (16 * ((n : ℝ) + 1)), 1 / (8 * ((n : ℝ) + 1)), by positivity, by
      have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hlim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 8 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    show _ = 1 / (8 * ((n : ℝ) + 1))
    rw [one_div_mul_one_div]
  let K : ℕ → (Fin 4 → ℝ) → ℝ := fun n => N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ n).normed
      volume
  have hK : ∀ n, ∀ c ∈ Metric.ball (0 : (Fin 4 → ℝ)) (1 / 4), HasFDerivAt (K n)
      (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) c := by
    intro n c hc
    have hd := HasCompactSupport.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      ((φ n).hasCompactSupport_normed (μ := volume)) hN.locallyIntegrable (φ n).contDiff_normed c
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun e => ?_)
    rw [convolution_precompR_apply _ hN.locallyIntegrable
      ((φ n).hasCompactSupport_normed.fderiv (𝕜 := ℝ))
      ((φ n).contDiff_normed.continuous_fderiv (n := (∞ : WithTop ℕ∞)) (by simp)), zero_apply,
      convolution_def]
    let ρ : (Fin 4 → ℝ) → ℝ := fun t => (φ n).normed volume (c - t)
    have hρ : ContDiff ℝ ∞ ρ := (φ n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
    have hρs : HasCompactSupport ρ :=
      (φ n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft c)
    have hρ0 : ∀ y : (Fin 4 → ℝ), ∑ i, y i ^ 2 = 1 → ρ y = 0 := fun y hy => by
      by_contra h
      have hm : c - y ∈ Metric.ball (0 : (Fin 4 → ℝ)) ((φ n).rOut) :=
        (φ n).support_normed_eq (μ := volume) ▸ h
      have hR : (φ n).rOut ≤ 1 / 8 := by
        show 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / 8
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
      rw [mem_ball_zero_iff] at hm hc
      have hy1 : ‖y‖ < 3 / 8 := by
        have h2 := norm_sub_le c (c - y)
        rw [sub_sub_cancel] at h2
        linarith
      have hb : ∀ i, y i ^ 2 ≤ (3 / 8) ^ 2 := fun i => by
        rw [sq_le_sq]
        calc |y i| = ‖y i‖ := rfl
          _ ≤ ‖y‖ := norm_le_pi_norm y i
          _ ≤ |(3 / 8 : ℝ)| := by rw [abs_of_pos (by norm_num)]; linarith
      have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i
      rw [hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h3
      norm_num at h3
    have hderiv : ∀ t, fderiv ℝ ρ t e = -fderiv ℝ ((φ n).normed volume) (c - t) e := fun t => by
      have h1 := (((φ n).contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).differentiable
        (by simp) (c - t)).hasFDerivAt
      have h2 : HasFDerivAt (fun t : (Fin 4 → ℝ) => c - t) (-ContinuousLinearMap.id ℝ (Fin 4 → ℝ))
          t :=
        (hasFDerivAt_id t).const_sub c
      rw [show fderiv ℝ ρ t = _ from (h1.comp t h2).fderiv]
      simp
    refine neg_eq_zero.1 ?_
    rw [← integral_neg]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) (hder ρ hρ hρs hρ0 e)
    simp only [ContinuousLinearMap.mul_apply', hderiv]
    ring
  have hconst : ∀ n, ∀ c ∈ Metric.ball (0 : (Fin 4 → ℝ)) (1 / 4), K n c = K n 0 := fun n c hc =>
    (convex_ball (0 : (Fin 4 → ℝ)) (1 / 4)).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hK n x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hx, (hK n x hx).fderiv])
      hc (Metric.mem_ball_self (by norm_num))
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := φ) (K := 2) hlim (Eventually.of_forall fun n => le_of_eq (by
      show 1 / (8 * ((n : ℝ) + 1)) = 2 * (1 / (16 * ((n : ℝ) + 1)))
      field_simp
      ring)) hN.locallyIntegrable
  have hswap : ∀ n c, ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] N) c =
      K n c := fun n c => by
    simp only [K, convolution_eq_swap (L := ContinuousLinearMap.lsmul ℝ ℝ), convolution_def]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp [mul_comm])
  have hl : ∀ᵐ c : (Fin 4 → ℝ), c ∈ Metric.ball (0 : (Fin 4 → ℝ)) (1 / 4) →
      Tendsto (fun n => K n 0) atTop (𝓝 (N c)) := by
    filter_upwards [hae] with c hc hcb
    exact hc.congr fun n => by rw [hswap, hconst n c hcb]
  obtain ⟨c₀, hc₀, h₀⟩ : ∃ c₀ ∈ Metric.ball (0 : (Fin 4 → ℝ)) (1 / 4),
      Tendsto (fun n => K n 0) atTop (𝓝 (N c₀)) := by
    by_contra h
    push Not at h
    have h0 : volume (Metric.ball (0 : (Fin 4 → ℝ)) (1 / 4)) = 0 :=
      measure_mono_null (fun c hc => fun hP => h c hc (hP hc)) (ae_iff.1 hl)
    exact (Metric.measure_ball_pos volume (0 : (Fin 4 → ℝ)) (by norm_num)).ne' h0
  obtain ⟨m, hm⟩ := hint c₀
  exact ⟨m, hl.mono fun c hc hcb => (tendsto_nhds_unique (hc hcb) h₀).trans hm⟩

/-- The volume of a centred Euclidean ball of `ℝ⁴`. -/
theorem volume_real_ball_fin_four {r : ℝ} (hr : 0 ≤ r) :
    volume.real {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < r ^ 2} = π ^ 2 / 2 * r ^ 4 := by
  have e : {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < r ^ 2} =
      WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) r := by
    ext y
    rw [mem_preimage, mem_ball_zero_iff, EuclideanSpace.norm_eq, mem_ofPred_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    constructor
    · intro h
      rcases hr.eq_or_lt with rfl | hr'
      · exact absurd h (not_lt.2 (by simpa using Finset.sum_nonneg fun i _ => sq_nonneg (y i)))
      · exact (Real.sqrt_lt' hr').2 h
    · intro h
      exact (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt h)).1 h
  rw [measureReal_def, e, (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
    measurableSet_ball.nullMeasurableSet, EuclideanSpace.volume_ball, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity),
    Fintype.card_fin, show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial]
  have h4 : √π ^ 4 = π ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  rw [h4]
  norm_num
  ring

/-- **Periods of the volume form of the sphere**: for a smooth map `ι` to the unit sphere of
`ℝ⁴`, the integral of the pull-back of `ι_y det` over a smooth cycle is `2π²` times an integer. -/
theorem exists_chainIntegral_sphereForm_eq (hι : ContMDiff I 𝓘(ℝ, (Fin 4 → ℝ)) ∞ ι)
    (hS : ∀ x, ∑ i, ι x i ^ 2 = 1) (z : SmoothSimplex I M 3 →₀ ℤ) (hz : chainBoundary 2 z = 0) :
    ∃ m : ℤ,
      chainIntegral I (pullback I 𝓘(ℝ, (Fin 4 → ℝ)) ι (coordForm sphereForm)) z = 2 * π ^ 2 * m :=
          by
  obtain ⟨N, hN, hint, hder, hball⟩ := exists_cycleMultiplicity hι hS z hz
  obtain ⟨m, hm⟩ := exists_ae_eq_intCast hN hint hder
  refine ⟨m, ?_⟩
  have hsub : {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < (1 / 8 : ℝ) ^ 2} ⊆ Metric.ball (0 : (Fin 4 → ℝ))
      (1 / 4) := by
    intro y hy
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
    intro i
    have h1 : y i ^ 2 ≤ ∑ j, y j ^ 2 :=
      Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : y i ^ 2 < (1 / 4 : ℝ) ^ 2 :=
      h1.trans_lt (lt_trans hy (by norm_num))
    exact abs_lt_of_sq_lt_sq h2 (by norm_num)
  have hms : MeasurableSet {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < (1 / 8 : ℝ) ^ 2} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have h := hball (1 / 8) (by norm_num) (by norm_num)
  have he : ∫ y, {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < (1 / 8 : ℝ) ^ 2}.indicator 1 y * N y =
      ∫ y in {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < (1 / 8 : ℝ) ^ 2}, (m : ℝ) := by
    rw [← integral_indicator hms]
    refine integral_congr_ae ?_
    filter_upwards [hm] with y hy
    by_cases hy' : y ∈ {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < (1 / 8 : ℝ) ^ 2}
    · rw [indicator_of_mem hy', indicator_of_mem hy', hy (hsub hy'), Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hy', indicator_of_notMem hy', zero_mul]
  rw [he, setIntegral_const, volume_real_ball_fin_four (by norm_num), smul_eq_mul] at h
  linarith

end Manifold
