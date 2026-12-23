/-
The derivative of a cylinder function along a line of connections as an integral over time and
disc.
-/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import Canon.Lemmas.InstantonFloer.Closed.HolonomyWeight

/-!
# The variation of a cylinder function

The derivative along `b` of the cylinder function of `D` at `A` is the integral over time and disc
of `ρ (τ) μ (y) ⟨w k, b⟩`, summed over the loops, with `w k` the weight of the loop `k` and `ρ` a
cut-off in the time with translates by `2π` summing to `1`; as the weights agree near the ends,
it may be taken smooth.

## Main results

* `PlaneIntegral.iteratedDeriv_integral`, `PlaneIntegral.contDiff_integral`: parametric integrals.
* `InstantonFloer.Closed.deriv_comp_loopHolonomy`: the pointwise derivative.
* `InstantonFloer.Closed.hasDerivAt_eval_eq_integral`: the derivative of the cylinder function.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

namespace PlaneIntegral

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]

omit [FiniteDimensional ℝ Y] in
/-- The integral of a smooth family supported in a compact set may be differentiated under the
sign. -/
theorem hasDerivAt_integral {F : ℝ × Y → ℝ} (hF : ContDiff ℝ ∞ F) {K : Set Y} (hK : IsCompact K)
    (hF0 : ∀ s, ∀ y ∉ K, F (s, y) = 0) (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ y, F (s, y) ∂μ) (∫ y, deriv (fun r => F (r, y)) s₀ ∂μ) s₀ := by
  set F' : ℝ → Y → ℝ := fun s y => deriv (fun r => F (r, y)) s with hF'
  have hd : ∀ s y, HasDerivAt (fun r => F (r, y)) (F' s y) s := fun s y =>
    ((hF.comp (by fun_prop : ContDiff ℝ ∞ fun r : ℝ => (r, y))).differentiable
      (by simp) s).hasDerivAt
  have hF'0 : ∀ s, ∀ y ∉ K, F' s y = 0 := fun s y hy => by
    simp [hF', show (fun r => F (r, y)) = fun _ => 0 from funext fun r => hF0 r y hy]
  have hc : Continuous fun p : ℝ × Y => F' p.1 p.2 := (LineJets.contDiff_deriv_slice hF).continuous
  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).prod hK).exists_bound_of_continuousOn
    hc.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s₀ 1)
    (F := fun s y => F (s, y)) (F' := F') (bound := K.indicator fun _ => C)
    (Metric.ball_mem_nhds _ one_pos) (Filter.Eventually.of_forall fun s => ?_) ?_ ?_
    (ae_of_all _ fun y s hs => ?_) ?_ (ae_of_all _ fun y s _ => hd s y)).2
  · exact (hF.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact (hF.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun y hy => hF0 _ y hy)
  · exact (hc.comp (by fun_prop : Continuous fun y => (s₀, y))).aestronglyMeasurable
  · by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      refine hC (s, y) ⟨?_, hy⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · simp [hF'0 s y hy, indicator_of_notMem hy]
  · exact (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet

omit [FiniteDimensional ℝ Y] in
/-- The derivatives of the integral are the integrals of the derivatives. -/
theorem iteratedDeriv_integral {F : ℝ × Y → ℝ} (hF : ContDiff ℝ ∞ F) {K : Set Y} (hK : IsCompact K)
    (hF0 : ∀ s, ∀ y ∉ K, F (s, y) = 0) (j : ℕ) (s₀ : ℝ) :
    iteratedDeriv j (fun s => ∫ y, F (s, y) ∂μ) s₀ =
      ∫ y, iteratedDeriv j (fun r => F (r, y)) s₀ ∂μ := by
  induction j generalizing F with
  | zero => simp
  | succ j ih =>
    simp only [iteratedDeriv_succ']
    rw [show deriv (fun s => ∫ y, F (s, y) ∂μ) = fun s => ∫ y, deriv (fun r => F (r, y)) s ∂μ from
      funext fun s => (hasDerivAt_integral μ hF hK hF0 s).deriv]
    exact ih (F := fun p => deriv (fun r => F (r, p.2)) p.1) (LineJets.contDiff_deriv_slice hF)
      fun s y hy => by simp [show (fun r => F (r, y)) = fun _ => 0 from funext fun r => hF0 r y hy]

/-- The integral of a smooth family supported in a compact set is smooth. -/
theorem contDiff_integral {μ : Measure Y} [μ.IsAddHaarMeasure] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P]
    {F : P × Y → ℝ} (hF : ContDiff ℝ ∞ F) {K : Set Y} (hK : IsCompact K)
    (hF0 : ∀ s, ∀ y ∉ K, F (s, y) = 0) : ContDiff ℝ ∞ fun s => ∫ y, F (s, y) ∂μ := by
  have h := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (μ := μ) (n := (⊤ : ℕ∞))
    (f := fun _ : Y => (1 : ℝ)) (ContinuousLinearMap.mul ℝ ℝ) (g := fun s z => F (s, -z))
    (s := (univ : Set P)) isOpen_univ (k := (fun y => -y) '' K) (hK.image continuous_neg)
    (fun s z _ hz => hF0 s _ fun h => hz ⟨-z, h, neg_neg z⟩) (locallyIntegrable_const _)
    (hF.comp (by fun_prop : ContDiff ℝ ∞ fun p : P × Y => (p.1, -p.2))).contDiffOn
  have h0 := (contDiffOn_univ.1 (by rwa [univ_prod_univ] at h)).comp
    (by fun_prop : ContDiff ℝ ∞ fun s : P => (s, (0 : Y)))
  simpa [MeasureTheory.convolution_def, Function.comp_def] using h0

end PlaneIntegral

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {l : ℕ}

/-- The inner product with a product on both sides. -/
theorem inner_mul_mul (g a x c : ℍ[ℝ]) : ⟪g, a * x * c⟫ = ⟪star a * g * star c, x⟫ := by
  have hre : ∀ p q : ℍ[ℝ], (p * q).re = (q * p).re := fun p q => by simp; ring
  rw [Quaternion.inner_def, Quaternion.inner_def, StarMul.star_mul, StarMul.star_mul,
    ← mul_assoc, ← mul_assoc, hre (g * star c * star x) (star a)]
  simp only [mul_assoc]

/-- The holonomies round the loops through a point of the disc, from the transports. -/
def loopHolonomy (L : ℝ) (q : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → M) (A : Form M)
    (y : EuclideanSpace ℝ (Fin 2)) : Fin l → ℍ[ℝ] :=
  fun k => LinearTransport.transport L (loopPullback e (q k) A) (2 * Real.pi, y)

variable (L : ℝ) {q : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → M}
  (hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k))

include hq in
/-- The holonomies along an affine family of connections are smooth. -/
theorem contDiff_loopHolonomy_family {n : ℕ} {A : Form M} {b : Fin n → Form M}
    (hA : IsConnection A) (hb : ∀ k, IsConnection (b k)) :
    ContDiff ℝ ∞ fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin 2) =>
      loopHolonomy e L q (A + ∑ k, p.1 k • b k) p.2 :=
  contDiff_pi.2 fun k =>
    ((contDiff_fromBase_family e (hq k) L hA hb).comp
      (f := fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin 2) => (p.1, (2 * Real.pi, p.2)))
      (by fun_prop)).mul
    (LinearTransport.contDiff_quaternion_star.comp
      ((contDiff_fromBase_family e (hq k) L hA hb).comp
        (f := fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin 2) => (p.1, ((0 : ℝ), p.2)))
        (by fun_prop)))

include hq in
/-- The holonomies along a line of connections are smooth. -/
theorem contDiff_loopHolonomy_line {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => loopHolonomy e L q (A + p.1 • b) p.2 := by
  have h := (contDiff_loopHolonomy_family e L hq (n := 1) hA (b := fun _ => b) fun _ => hb).comp
    (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ((fun _ : Fin 1 => p.1), p.2))
    ((contDiff_pi.2 fun _ => contDiff_fst).prodMk contDiff_snd)
  simpa [Function.comp_def] using h

include hq in
/-- The derivative of the transport round a loop along a line of connections. -/
theorem hasDerivAt_loopHolonomy {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (k : Fin l) (y : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s : ℝ => loopHolonomy e L q (A + s • b) y k)
      (-(loopHolonomy e L q A y k * ∫ τ in (0 : ℝ)..2 * Real.pi,
        star (LinearTransport.transport L (loopPullback e (q k) A) (τ, y)) *
          loopPullback e (q k) b (τ, y) *
            LinearTransport.transport L (loopPullback e (q k) A) (τ, y))) 0 := by
  set a := loopPullback e (q k) A with ha
  set β := loopPullback e (q k) b with hβ
  have hac : ContDiff ℝ ∞ a := contDiff_loopPullback e (hq k) hA
  have hare := re_loopPullback e (q := q k) hA
  have hβc : ContDiff ℝ ∞ β := contDiff_loopPullback e (hq k) hb
  have hβre := re_loopPullback e (q := q k) hb
  set V := LinearTransport.fromBase L a
  have hline : ∀ τ : ℝ, HasDerivAt (fun s : ℝ => LinearTransport.fromBase L (a + s • β) (τ, y))
      (-(V (τ, y) * ∫ σ in (-L)..τ, star (V (σ, y)) * β (σ, y) * V (σ, y))) 0 := by
    intro τ
    have hd : ContDiff ℝ ∞ fun s : ℝ => LinearTransport.fromBase L (a + s • β) (τ, y) := by
      have h := (contDiff_fromBase_family e (hq k) L (n := 1) hA (b := fun _ => b) fun _ => hb).comp
        (f := fun s : ℝ => ((fun _ : Fin 1 => s), (τ, y)))
        ((contDiff_pi.2 fun _ => contDiff_id).prodMk contDiff_const)
      simpa [Function.comp_def, loopPullback_add_smul] using h
    rw [← LinearTransport.deriv_fromBase_add_smul L hac hare hβc τ y]
    exact (hd.differentiable (by simp) 0).hasDerivAt
  set S : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
    ({ toFun := star, map_add' := star_add, map_smul' := fun c q => by simp } :
      ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) with hS
  have h1 := (hline (2 * Real.pi)).mul (S.hasFDerivAt.comp_hasDerivAt 0 (hline 0))
  have he : (fun s : ℝ => loopHolonomy e L q (A + s • b) y k) = fun s =>
      LinearTransport.fromBase L (a + s • β) (2 * Real.pi, y) *
        S (LinearTransport.fromBase L (a + s • β) (0, y)) := funext fun s => by
    simp [loopHolonomy, LinearTransport.transport, loopPullback_add_smul, ha, hβ, hS]
  rw [he]
  refine h1.congr_deriv ?_
  set f : ℝ → ℍ[ℝ] := fun σ => star (V (σ, y)) * β (σ, y) * V (σ, y) with hf
  have hVc : Continuous fun σ => V (σ, y) :=
    (LinearTransport.contDiff_fromBase L hac).continuous.comp (by fun_prop)
  have hfc : Continuous f := ((LinearTransport.contDiff_quaternion_star.continuous.comp hVc).mul
    (hβc.continuous.comp (by fun_prop))).mul hVc
  have hfs : ∀ σ, S (f σ) = -f σ := fun σ => by
    have h : star (β (σ, y)) = -β (σ, y) := Quaternion.star_eq_neg.2 (hβre (σ, y))
    simp [hS, hf, h, mul_assoc]
  have hI : S (∫ σ in (-L)..0, f σ) = -∫ σ in (-L)..0, f σ := by
    rw [← S.intervalIntegral_comp_comm (hfc.intervalIntegrable _ _),
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun σ _ => hfs σ
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hfc.intervalIntegrable (-L) 0) (hfc.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  have htr : (fun τ => star (LinearTransport.transport L a (τ, y)) * β (τ, y) *
      LinearTransport.transport L a (τ, y)) = fun τ =>
      LinearTransport.mulLeftRight (V (0, y)) (star (V (0, y))) (f τ) := funext fun τ => by
    simp [LinearTransport.transport, LinearTransport.mulLeftRight_apply, hf, mul_assoc, V]
  have hint : (∫ τ in (0 : ℝ)..2 * Real.pi, star (LinearTransport.transport L a (τ, y)) * β (τ, y) *
      LinearTransport.transport L a (τ, y)) =
      V (0, y) * (∫ τ in (0 : ℝ)..2 * Real.pi, f τ) * star (V (0, y)) := by
    rw [htr, ContinuousLinearMap.intervalIntegral_comp_comm _ (hfc.intervalIntegrable _ _),
      LinearTransport.mulLeftRight_apply, mul_assoc]
  have hV0 : star (V (0, y)) * V (0, y) = 1 :=
    (LinearTransport.star_mul_self_of_norm_eq_one (LinearTransport.norm_fromBase L hac hare _)).1
  rw [hint]
  simp only [loopHolonomy, LinearTransport.transport, Function.comp_apply, zero_smul, add_zero]
  change -(V (2 * Real.pi, y) * ∫ σ in (-L)..2 * Real.pi, f σ) * S (V (0, y)) +
      V (2 * Real.pi, y) * S (-(V (0, y) * ∫ σ in (-L)..0, f σ)) = _
  have hS' : S (-(V (0, y) * ∫ σ in (-L)..0, f σ)) =
      (∫ σ in (-L)..0, f σ) * star (V (0, y)) := by
    rw [map_neg, show S (V (0, y) * ∫ σ in (-L)..0, f σ) =
      S (∫ σ in (-L)..0, f σ) * star (V (0, y)) by simp [hS], hI]
    simp
  rw [hS', ← hsplit, show S (V (0, y)) = star (V (0, y)) from rfl]
  simp only [mul_add, neg_add_rev, add_mul, neg_mul, mul_assoc, V, ← ha]
  rw [← mul_assoc (star (LinearTransport.fromBase L a (0, y)))
      (LinearTransport.fromBase L a (0, y)),
    hV0, one_mul]
  abel

include hq in
/-- **The pointwise derivative.**  The derivative of a smooth function of the holonomies is the
sum over the loops of the integrals of `⟨w k, b⟩`. -/
theorem deriv_comp_loopHolonomy {h : (Fin l → ℍ[ℝ]) → ℝ} (hh : ContDiff ℝ ∞ h) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) (y : EuclideanSpace ℝ (Fin 2)) :
    _root_.deriv (fun s : ℝ => h (loopHolonomy e L q (A + s • b) y)) 0 =
      ∑ k, ∫ τ in (0 : ℝ)..2 * Real.pi,
        ⟪weightFun h k (loopArg e L q k A (τ, y)), loopPullback e (q k) b (τ, y)⟫ := by
  have hU := hasDerivAt_pi.2 fun k => hasDerivAt_loopHolonomy e L hq hA hb k y
  refine (((hh.differentiable (by simp)
    (loopHolonomy e L q A y)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hU (by simp)).deriv).trans ?_
  rw [fderiv_eq_sum_inner_partialGradient]
  refine Finset.sum_congr rfl fun k _ => ?_
  set a := loopPullback e (q k) A with ha
  set β := loopPullback e (q k) b with hβ
  set u := loopHolonomy e L q A y with hu
  have hTc : Continuous fun τ => LinearTransport.transport L a (τ, y) :=
    (LinearTransport.contDiff_transport L (contDiff_loopPullback e (hq k) hA)).continuous.comp
      (by fun_prop)
  have hfc : Continuous fun τ => star (LinearTransport.transport L a (τ, y)) * β (τ, y) *
      LinearTransport.transport L a (τ, y) :=
    ((LinearTransport.contDiff_quaternion_star.continuous.comp hTc).mul
      ((contDiff_loopPullback e (hq k) hb).continuous.comp (by fun_prop))).mul hTc
  simp only [inner_neg_right]
  rw [show ∀ v, ⟪partialGradient h k u, u k * v⟫ = innerSL ℝ (star (u k) * partialGradient h k u) v
    from fun v => by
      rw [innerSL_apply_apply, show u k * v = u k * v * 1 from (mul_one _).symm,
        inner_mul_mul, star_one, mul_one],
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hfc.intervalIntegrable _ _),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [innerSL_apply_apply]
  rw [inner_mul_mul, star_star, weightFun, inner_neg_left, inner_imPart (re_loopPullback e hb _)]
  rfl

/-- The cut-off in the time with translates by `2π` summing to `1`. -/
def timeCut (η τ : ℝ) : ℝ :=
  Real.smoothTransition ((τ + η) / η) - Real.smoothTransition ((τ - 2 * Real.pi + η) / η)

/-- The cut-off is smooth. -/
theorem contDiff_timeCut (η : ℝ) : ContDiff ℝ ∞ (timeCut η) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The cut-off vanishes outside `[-η, 2π]`. -/
theorem timeCut_eq_zero {η τ : ℝ} (hη : 0 < η) (h : τ ∉ Icc (-η) (2 * Real.pi)) :
    timeCut η τ = 0 := by
  have hπ := Real.pi_pos
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · rw [timeCut, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hη.le), Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hη.le), sub_zero]
  · rw [timeCut, Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith)), sub_self]

/-- The integral against the cut-off is the one over a period, for summands which agree in sum at
the two ends. -/
theorem sum_integral_timeCut {η L : ℝ} (hη : 0 < η) (hη2 : η ≤ 2 * Real.pi)
    (hL : η ≤ L) (hL' : 2 * Real.pi ≤ L) {f : Fin l → ℝ → ℝ} (hf : ∀ k, Continuous (f k))
    (hends : ∀ τ ∈ Icc (-η) 0, ∑ k, f k (τ + 2 * Real.pi) = ∑ k, f k τ) :
    ∑ k, ∫ τ in (0 : ℝ)..2 * Real.pi, f k τ =
      ∑ k, ∫ τ in (-L)..L, timeCut η τ * f k τ := by
  set F : ℝ → ℝ := fun τ => ∑ k, f k τ with hF
  have hFc : Continuous F := continuous_finsetSum _ fun k _ => hf k
  have hg : Continuous (timeCut η) := (contDiff_timeCut η).continuous
  rw [← intervalIntegral.integral_finsetSum fun k _ => (hf k).intervalIntegrable _ _,
    ← intervalIntegral.integral_finsetSum fun k _ => (hg.fun_mul (hf k)).intervalIntegrable _ _]
  simp only [← Finset.mul_sum]
  change ∫ τ in (0 : ℝ)..2 * Real.pi, F τ = ∫ τ in (-L)..L, timeCut η τ * F τ
  set S : ℝ → ℝ := fun τ => Real.smoothTransition ((τ + η) / η) with hS
  have hSc : Continuous S := Real.smoothTransition.continuous.comp (by fun_prop)
  have hi : ∀ a b, IntervalIntegrable (fun τ => timeCut η τ * F τ) volume a b := fun a b =>
    (hg.fun_mul hFc).intervalIntegrable a b
  have hz : ∀ a b, a ≤ b → (b ≤ -η ∨ 2 * Real.pi ≤ a) →
      ∫ τ in a..b, timeCut η τ * F τ = 0 := fun a b hab h => by
    have hπ := Real.pi_pos
    refine intervalIntegral.integral_zero_ae (ae_iff.2 ?_)
    refine measure_mono_null (fun τ hτ => ?_) ((Set.finite_singleton (-η)).insert (2 * Real.pi)
      |>.measure_zero volume)
    simp only [mem_ofPred_eq, Classical.not_imp] at hτ
    obtain ⟨h1, h2⟩ := hτ
    rw [uIoc_of_le hab, mem_Ioc] at h1
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    refine h2 ?_
    rw [timeCut_eq_zero hη fun hm => ?_, zero_mul]
    rcases h with h | h
    · exact hne.2 (le_antisymm (h1.2.trans h) hm.1)
    · exact absurd (hm.2.trans h) (not_le.2 h1.1)
  have hwin : ∫ τ in (-η)..0, timeCut η τ * F τ = ∫ τ in (-η)..0, S τ * F (τ + 2 * Real.pi) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le (by linarith)] at hτ
    change timeCut η τ * (∑ k, f k τ) = S τ * ∑ k, f k (τ + 2 * Real.pi)
    rw [hends τ hτ]
    simp only [timeCut, hS]
    rw [Real.smoothTransition.zero_of_nonpos (x := (τ - 2 * Real.pi + η) / η)
      (div_nonpos_of_nonpos_of_nonneg (by linarith [hτ.2]) hη.le), sub_zero]
  have hmid : ∫ τ in (0 : ℝ)..2 * Real.pi, timeCut η τ * F τ =
      (∫ τ in (0 : ℝ)..2 * Real.pi, F τ) -
        ∫ τ in (2 * Real.pi - η)..2 * Real.pi, S (τ - 2 * Real.pi) * F τ := by
    have hS2 : Continuous fun τ => S (τ - 2 * Real.pi) * F τ := (hSc.comp (by fun_prop)).mul hFc
    have hzero : ∫ τ in (0 : ℝ)..2 * Real.pi - η, S (τ - 2 * Real.pi) * F τ = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun τ hτ => ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le (by linarith)] at hτ
      simp only [hS]
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hτ.2]) hη.le), zero_mul]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hS2.intervalIntegrable 0 (2 * Real.pi - η)) (hS2.intervalIntegrable _ (2 * Real.pi))
    rw [hzero, zero_add] at hsplit
    rw [hsplit, ← intervalIntegral.integral_sub (hFc.intervalIntegrable _ _)
        (hS2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le (by linarith)] at hτ
    simp only [timeCut, hS]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith [hτ.1])), sub_mul,
      one_mul]
  have hshift : ∫ τ in (2 * Real.pi - η)..2 * Real.pi, S (τ - 2 * Real.pi) * F τ =
      ∫ τ in (-η)..0, S τ * F (τ + 2 * Real.pi) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun τ => S (τ - 2 * Real.pi) * F τ) (2 * Real.pi) (a := -η) (b := 0)
    simp only [add_sub_cancel_right, zero_add, neg_add_eq_sub] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-L) (-η)) (hi (-η) L),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-η) 0) (hi 0 L),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 * Real.pi)) (hi (2 * Real.pi) L),
    hz (-L) (-η) (by linarith) (Or.inl le_rfl),
    hz (2 * Real.pi) L hL' (Or.inr le_rfl), hwin, hmid, hshift]
  ring

variable [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The cylinder function is the integral of `h` of the transports round the loops. -/
theorem CylinderData.eval_eq_loopHolonomy (D : CylinderData M) (L : ℝ) {A : Form M}
    (hA : IsConnection A) : D.eval e A =
      ∫ y, D.h (loopHolonomy e L (fun k p => D.q k p.1 p.2) A y) * D.μ y := by
  simp only [CylinderData.eval]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  congr 2
  funext k
  exact holonomy_eq_transport e (D.contMDiff_q k) hA L y

omit [MeasurableSpace M] [BorelSpace M] in
/-- Near the base disc the loops have one pull-back, and the weights agree in sum at the two
ends. -/
theorem CylinderData.sum_weight_ends (D : CylinderData M) (L : ℝ) {η : ℝ} (hη : 0 < η)
    (hbase : ∀ j j' τ y, |τ| ≤ 2 * η → ‖y‖ ≤ 1 → D.q j τ y = D.q j' τ y) {A b : Form M}
    (hA : IsConnection A) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ ≤ 1) {τ : ℝ} (hτ : |τ| ≤ η) :
    ∑ k, ⟪weightFun D.h k (loopArg e L (fun k p => D.q k p.1 p.2) k A (τ + 2 * Real.pi, y)),
        loopPullback e (fun p => D.q k p.1 p.2) b (τ + 2 * Real.pi, y)⟫ =
      ∑ k, ⟪weightFun D.h k (loopArg e L (fun k p => D.q k p.1 p.2) k A (τ, y)),
        loopPullback e (fun p => D.q k p.1 p.2) b (τ, y)⟫ := by
  rcases isEmpty_or_nonempty (Fin D.l) with hl | ⟨⟨k₀⟩⟩
  · simp
  set q : Fin D.l → ℝ × EuclideanSpace ℝ (Fin 2) → M := fun k p => D.q k p.1 p.2 with hqdef
  have hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k) := D.contMDiff_q
  have heq : ∀ (C : Form M) k r, r ∈ Icc (-η) η →
      loopPullback e (q k) C (r, y) = loopPullback e (q k₀) C (r, y) := fun C k r hr => by
    refine loopPullback_congr e (hq k₀) (hq k) ?_ C
    have h1 : ∀ᶠ r' in 𝓝 r, |r'| < 2 * η :=
      (continuous_abs.tendsto r).eventually
        (Iio_mem_nhds (lt_of_le_of_lt (abs_le.2 hr) (by linarith)))
    filter_upwards [h1] with r' hr'
    exact hbase k k₀ r' y hr'.le hy
  have hper : ∀ (C : Form M) k r,
      loopPullback e (q k) C (r + 2 * Real.pi, y) = loopPullback e (q k) C (r, y) := fun C k r =>
    loopPullback_periodic e (hq k) (fun r' => D.periodic_q k y r') C r
  have hτ' : τ ∈ Icc (-η) η := abs_le.1 hτ
  have hz : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη.le⟩
  set T : Fin D.l → ℝ → ℍ[ℝ] := fun k r =>
    LinearTransport.transport L (loopPullback e (q k) A) (r, y) with hT
  have hc := fun k => contDiff_loopPullback e (hq k) hA
  have hr := fun k => re_loopPullback e (q := q k) hA
  have hT0 : ∀ k, T k τ = T k₀ τ := fun k =>
    LinearTransport.transport_congr L (hc k₀) (hc k) (hr k₀) (hr k) y (convex_Icc _ _) hz
      (fun r hr' => heq A k r hr') hτ'
  have hT1 : ∀ k, T k (τ + 2 * Real.pi) = T k τ * T k (2 * Real.pi) := fun k =>
    LinearTransport.transport_add_period L (hc k) (hr k) y (hper A k) τ
  have hU1 : ∀ k, T k (2 * Real.pi) * star (T k (2 * Real.pi)) = 1 := fun k =>
    (LinearTransport.star_mul_self_of_norm_eq_one
      (LinearTransport.norm_transport L (hc k) (hr k) _)).2
  set U : Fin D.l → ℍ[ℝ] := fun k => T k (2 * Real.pi)
  have hw : ∀ k r, weightFun D.h k (loopArg e L q k A (r, y)) =
      -imPart (T k r * (star (U k) * partialGradient D.h k U) * star (T k r)) := fun k r => rfl
  set u := T k₀ τ
  set β := loopPullback e (q k₀) b (τ, y)
  change ∑ k, ⟪weightFun D.h k (loopArg e L q k A (τ + 2 * Real.pi, y)),
      loopPullback e (q k) b (τ + 2 * Real.pi, y)⟫ =
    ∑ k, ⟪weightFun D.h k (loopArg e L q k A (τ, y)), loopPullback e (q k) b (τ, y)⟫
  simp only [hw, hper b, hT1, hT0, fun k => heq b k τ hτ']
  have hjump : ∀ k, u * T k (2 * Real.pi) * (star (U k) * partialGradient D.h k U) *
      star (u * T k (2 * Real.pi)) = u * (partialGradient D.h k U * star (U k)) * star u :=
    fun k => by
    rw [StarMul.star_mul]
    simp only [U, mul_assoc]
    rw [← mul_assoc (T k (2 * Real.pi)) (star (T k (2 * Real.pi))), hU1 k, one_mul]
  simp only [hjump, imPart_conj, inner_neg_left, ← sum_inner, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_neg_distrib]
  have hlin : ∀ f : Fin D.l → ℍ[ℝ], ∑ k, imPart (f k) = imPart (∑ k, f k) := fun f => by
    simp [imPart, ← Finset.smul_sum, Finset.sum_sub_distrib]
  rw [hlin, hlin, imPart_sum_partialGradient D.contDiff_h D.invariant_h U]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The derivative of a cylinder function.**  Along `b` it is the integral over time and disc of
the cut-off, the density and the pairing of the weights with `b`. -/
theorem hasDerivAt_eval_eq_integral (D : CylinderData M) {η L : ℝ} (hη : 0 < η)
    (hη2 : η ≤ 2 * Real.pi) (hbase : ∀ j j' τ y, |τ| ≤ 2 * η → ‖y‖ ≤ 1 → D.q j τ y = D.q j' τ y)
    (hL' : 2 * Real.pi ≤ L) {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) :
    HasDerivAt (fun s : ℝ => D.eval e (A + s • b))
      (∑ k, ∫ t : ℝ × EuclideanSpace ℝ (Fin 2), timeCut η t.1 * D.μ t.2 *
        ⟪weightFun D.h k (loopArg e L (fun k p => D.q k p.1 p.2) k A t),
          loopPullback e (fun p => D.q k p.1 p.2) b t⟫) 0 := by
  set q : Fin D.l → ℝ × EuclideanSpace ℝ (Fin 2) → M := fun k p => D.q k p.1 p.2 with hqdef
  have hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k) := D.contMDiff_q
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  set K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 with hK
  have hμK : ∀ y ∉ K, D.μ y = 0 := fun y hy => hμ y <| by
    rw [hK, mem_closedBall_zero_iff, not_le] at hy
    linarith
  set F : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p =>
    D.h (loopHolonomy e L q (A + p.1 • b) p.2) * D.μ p.2 with hF
  have hline := contDiff_loopHolonomy_line e L hq hA hb
  have hFc : ContDiff ℝ ∞ F := (D.contDiff_h.comp hline).mul (D.contDiff_μ.comp contDiff_snd)
  have hev : (fun s : ℝ => D.eval e (A + s • b)) = fun s => ∫ y, F (s, y) := funext fun s =>
    D.eval_eq_loopHolonomy e L fun a => ⟨(hA a).1.add
      ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := s)).smul (hb a).1),
      fun x => by simp [(hA a).2 x, (hb a).2 x]⟩
  rw [hev]
  refine (PlaneIntegral.hasDerivAt_integral volume hFc (isCompact_closedBall 0 1)
    (fun s y hy => by simp [hF, hμK y hy]) 0).congr_deriv ?_
  set g : Fin D.l → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun k t => timeCut η t.1 * D.μ t.2 *
    ⟪weightFun D.h k (loopArg e L q k A t), loopPullback e (q k) b t⟫ with hg
  have hw : ∀ k, Continuous fun t => weightFun D.h k (loopArg e L q k A t) := fun k => by
    have h := (contDiff_loopArg_family e hq L k (n := 0) hA (b := Fin.elim0) fun i => i.elim0).comp
      (f := fun t : ℝ × EuclideanSpace ℝ (Fin 2) => ((fun i => i.elim0 : Fin 0 → ℝ), t))
      (contDiff_const.prodMk contDiff_id)
    simpa [Function.comp_def] using ((contDiff_weightFun D.contDiff_h k).comp h).continuous
  have hpair : ∀ k, Continuous fun t =>
      ⟪weightFun D.h k (loopArg e L q k A t), loopPullback e (q k) b t⟫ := fun k =>
    (hw k).inner (contDiff_loopPullback e (hq k) hb).continuous
  have hgc : ∀ k, Continuous (g k) := fun k =>
    (((contDiff_timeCut η).continuous.comp continuous_fst).mul
      (D.contDiff_μ.continuous.comp continuous_snd)).mul (hpair k)
  have hgs : ∀ k, ∀ t ∉ Icc (-L) L ×ˢ K, g k t = 0 := fun k t ht => by
    rw [mem_prod, not_and_or] at ht
    rcases ht with ht | ht
    · simp [hg, timeCut_eq_zero hη fun h => ht ⟨by linarith [h.1], h.2.trans hL'⟩]
    · simp [hg, hμK _ ht]
  have hgi : ∀ k, Integrable (g k) := fun k => (hgc k).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc.prod (isCompact_closedBall 0 1)) (hgs k))
  simp only [Measure.volume_eq_prod] at hgi
  have hfub : ∀ k, ∫ t, g k t = ∫ y, ∫ τ, g k (τ, y) := fun k => by
    rw [Measure.volume_eq_prod, integral_prod_symm _ (hgi k)]
  change _ = ∑ k, ∫ t, g k t
  rw [Finset.sum_congr rfl fun k _ => hfub k,
    ← integral_finsetSum _ fun k _ => (hgi k).integral_prod_right]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hd : _root_.deriv (fun s : ℝ => F (s, y)) 0 =
      _root_.deriv (fun s : ℝ => D.h (loopHolonomy e L q (A + s • b) y)) 0 * D.μ y :=
    ((((D.contDiff_h.comp hline).comp
      (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (s, y))).differentiable (by simp)
        0).hasDerivAt.mul_const (D.μ y)).deriv
  simp only [hd, deriv_comp_loopHolonomy e L hq D.contDiff_h hA hb y]
  have hint : ∀ k, ∫ τ, g k (τ, y) = (∫ τ in (-L)..L, timeCut η τ *
      ⟪weightFun D.h k (loopArg e L q k A (τ, y)), loopPullback e (q k) b (τ, y)⟫) * D.μ y := by
    intro k
    rw [← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ => ?_]
    · exact integral_congr_ae (ae_of_all _ fun τ => by simp only [hg]; ring)
    · rw [timeCut_eq_zero hη fun h => hτ ⟨by linarith [h.1], h.2.trans hL'⟩]
      ring
  rw [Finset.sum_congr rfl fun k _ => hint k, ← Finset.sum_mul]
  by_cases hy : y ∈ K
  · congr 1
    rw [hK, mem_closedBall_zero_iff] at hy
    refine sum_integral_timeCut hη hη2 (hη2.trans hL') hL'
      (fun k => (hpair k).comp (by fun_prop)) fun τ hτ => ?_
    exact D.sum_weight_ends e L hη hbase hA hy (abs_le.2 ⟨hτ.1, hτ.2.trans hη.le⟩)
  · simp [hμK y hy]

end InstantonFloer.Closed
