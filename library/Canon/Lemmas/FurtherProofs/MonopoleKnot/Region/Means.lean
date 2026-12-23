/-
Means with weights of functions of time.
-/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.OfDimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceCondition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SlicePath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Curves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineJets

/-!
# Means with weights

A continuous function of time is determined by its means with smooth weights, and the means of a
function which moves in time have derivatives, which are again means.  For an invariant function of
the pairs on a slice the means along a path are conditions on the fields of the cylinder.

## Main results

* `FurtherProofs.MonopoleKnot.means_of_continuous`: means of continuous functions.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.isCondition_mean`: means on a neck are conditions.
* `FurtherProofs.MonopoleKnot.SliceDatum.isObservable_means`: means of invariant functions.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {G : Type*}

private theorem eq_of_means_eq {a b : ℝ → G → ℝ} (ha : ∀ g, Continuous fun t => a t g)
    (hb : ∀ g, Continuous fun t => b t g) (h : means a = means b) : a = b := by
  funext t g
  have h₁ := ae_eq_of_integral_contDiff_smul_eq (ha g).locallyIntegrable (hb g).locallyIntegrable
    (fun ρ hρ hρ' => congrFun h (⟨ρ, hρ, hρ'⟩, g))
  exact congrFun ((ha g).ae_eq_iff_eq volume (hb g) |>.1 h₁) t

private theorem means_shift (a : ℝ → G → ℝ) (k : Weight × G) (τ : ℝ) :
    means (fun t => a (t + τ)) k = ∫ t, k.1.1 (-t) * a (τ - t) k.2 := by
  rw [means, ← integral_neg_eq_self]
  simp only [neg_add_eq_sub]

private theorem hasDerivAt_means {a : ℝ → G → ℝ} (ha : ∀ g, Continuous fun t => a t g)
    (k : Weight × G) (τ : ℝ) : HasDerivAt (fun τ => means (fun t => a (t + τ)) k)
      (means (fun t => a (t + τ)) (Prod.map Weight.velocity id k)) τ := by
  obtain ⟨ρ, g⟩ := k
  have h := (ρ.2.2.comp_homeomorph (Homeomorph.neg ℝ)).hasDerivAt_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) ((ρ.2.1.comp contDiff_neg).of_le (by simp))
    (ha g).locallyIntegrable τ
  simp only [means_shift]
  refine h.congr_deriv (integral_congr_ae (.of_forall fun t => ?_))
  have : deriv (ρ.1 ∘ Neg.neg) t = -deriv ρ.1 (-t) := deriv_comp_neg ρ.1 t
  simp [Weight.velocity, this]

private theorem tendsto_means {a : ℝ → G → ℝ} (ha : ∀ g, Continuous fun t => a t g)
    {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl : ∀ C : ℝ, ∀ s ∈ l, ∀ᶠ τ in l, ∀ t, |t| ≤ C → t + τ ∈ s) {e : G → ℝ}
    (he : Tendsto a l (𝓝 e)) :
    Tendsto (fun τ => means fun t => a (t + τ)) l (𝓝 (means fun _ => e)) := by
  refine tendsto_pi_nhds.2 fun ⟨ρ, g⟩ => ?_
  have hg := tendsto_pi_nhds.1 he g
  obtain ⟨C, hC⟩ := ρ.2.2.isCompact.isBounded.exists_norm_le
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖ρ.1 t‖ * (|e g| + 1))
    (.of_forall fun τ => (ρ.2.1.continuous.mul ((ha g).comp
      (continuous_add_const τ))).aestronglyMeasurable) ?_
    ((ρ.2.1.continuous.integrable_of_hasCompactSupport ρ.2.2).norm.mul_const _)
    (.of_forall fun t => (hg.comp fun s hs => ?_).const_mul (ρ.1 t))
  · filter_upwards [hl C _ (hg (Metric.ball_mem_nhds _ one_pos))] with τ hτ
    refine .of_forall fun t => ?_
    by_cases ht : ρ.1 t = 0
    · simp [ht]
    · rw [norm_mul]
      gcongr
      have : |a (t + τ) g - e g| < 1 := hτ t (hC t (subset_tsupport _ ht))
      exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right this.le _)
  · exact (hl |t| s hs).mono fun τ hτ => hτ t le_rfl

/-- **Means determine continuous functions**, together with their velocities and limits. -/
theorem means_of_continuous {a b : ℝ → G → ℝ} (ha : ∀ g, Continuous fun t => a t g)
    (hb : ∀ g, Continuous fun t => b t g) :
    (means a = means b → a = b) ∧
    ((∀ k, means a (Prod.map Weight.velocity id k) = 0) → ∃ e, a = fun _ => e) ∧
    (∀ k τ, HasDerivAt (fun τ => means (fun t => a (t + τ)) k)
      (means (fun t => a (t + τ)) (Prod.map Weight.velocity id k)) τ) ∧
    ∀ e, (Tendsto a atBot (𝓝 e) →
        Tendsto (fun τ => means fun t => a (t + τ)) atBot (𝓝 (means fun _ => e))) ∧
      (Tendsto a atTop (𝓝 e) →
        Tendsto (fun τ => means fun t => a (t + τ)) atTop (𝓝 (means fun _ => e))) := by
  refine ⟨eq_of_means_eq ha hb, fun h => ?_, hasDerivAt_means ha, fun e => ⟨?_, ?_⟩⟩
  · refine ⟨a 0, funext fun τ => ?_⟩
    have hc (k : Weight × G) (τ : ℝ) :
        means (fun t => a (t + τ)) (Prod.map Weight.velocity id k) = 0 := by
      obtain ⟨ρ, g⟩ := k
      rw [← h (⟨fun t => ρ.1 (t - τ), ρ.2.1.comp (contDiff_id.sub contDiff_const),
        ρ.2.2.comp_homeomorph (Homeomorph.subRight τ)⟩, g)]
      refine .trans (integral_congr_ae (.of_forall fun t => ?_)) (integral_add_right_eq_self _ τ)
      simp [Weight.velocity, deriv_comp_sub_const]
    have := eq_of_means_eq (a := fun t => a (t + τ)) (b := fun t => a (t + 0))
      (fun g => (ha g).comp (continuous_add_const τ))
      (fun g => (ha g).comp (continuous_add_const 0)) (funext fun k =>
        is_const_of_deriv_eq_zero (fun τ => (hasDerivAt_means ha k τ).differentiableAt)
          (fun τ => (hasDerivAt_means ha k τ).deriv.trans (hc k τ)) τ 0)
    simpa using congrFun this 0
  · refine tendsto_means ha fun C s hs => ?_
    obtain ⟨b, hb⟩ := mem_atBot_sets.1 hs
    filter_upwards [eventually_le_atBot (b - C)] with τ hτ t ht
    exact hb _ (by linarith [le_abs_self t])
  · refine tendsto_means ha fun C s hs => ?_
    obtain ⟨b, hb⟩ := mem_atTop_sets.1 hs
    filter_upwards [eventually_ge_atTop (b + C)] with τ hτ t ht
    exact hb _ (by linarith [neg_abs_le t])

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}

omit [T2Space M] in
/-- Only the values on smooth fields matter for conditions. -/
private theorem isCondition_congr {C C' : Unit → (M → PairSpace) → ℝ}
    (hC : S.theory.IsCondition C) (h : ∀ l v, S.pairs.IsSmooth v → C' l v = C l v) :
    S.theory.IsCondition C' where
  eq_of_isGaugeEquivalent l hA hAB := by
    rw [h l _ hA.1, h l _ (IsGaugeEquivalent.isSmooth hAB hA.1),
      hC.eq_of_isGaugeEquivalent l hA hAB]
  exists_contDiff hA := by
    obtain ⟨c, hc, h'⟩ := hC.exists_contDiff hA
    exact ⟨c, hc, fun l J w hJ => (h l _ (hA.1.add hJ.isSmooth)).trans (h' l J w hJ)⟩
  exists_isCompact := by
    obtain ⟨K, hK, h'⟩ := hC.exists_isCompact
    refine ⟨K, hK, fun l A hA ε hε => ?_⟩
    obtain ⟨δ, hδ, h'⟩ := h' l A hA ε hε
    refine ⟨δ, hδ, fun l' A' hA' hl hx => ?_⟩
    rw [h _ _ hA'.1, h _ _ hA.1]
    exact h' l' A' hA' hl hx

variable {N : S.Neck} {f : MonopoleFloer.Field N.datum.Slice → ℝ}
  (hf : N.datum.IsInvariantFunction f) {w : ℝ → ℝ} (hw : Continuous w) (hc : HasCompactSupport w)
  (hN : tsupport w ⊆ N.times)
include hf hw hc hN

/-- Means with weights which are not negative are conditions. -/
private theorem isCondition_integral_mul (h0 : ∀ t, 0 ≤ w t) :
    S.theory.IsCondition fun (_ : Unit) v => ∫ t, w t * f (N.slice v t) := by
  let ν : Measure ℝ := volume.withDensity fun t => (w t).toNNReal
  have hν : ν (tsupport w)ᶜ = 0 := by
    have hm := (isClosed_tsupport w).measurableSet.compl
    rw [withDensity_apply _ hm]
    exact setLIntegral_eq_zero hm fun t ht => by simp [image_eq_zero_of_notMem_tsupport ht]
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity_ofReal (hw.integrable_of_hasCompactSupport hc).2
  convert N.isCondition_integral hf ν hc hN hν Unit using 3 with l v
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    (integral_withDensity_eq_integral_smul hw.measurable.real_toNNReal _).symm
  exact congrArg (· * _) (Real.coe_toNNReal _ (h0 t)).symm

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The values of an invariant function along a neck are continuous where the weight is not zero. -/
private theorem continuous_mul_slice {v : M → PairSpace} (hv : S.pairs.IsSmooth v) :
    Continuous fun t => w t * f (N.slice v t) := by
  obtain ⟨χ, δ, χ', h1, -, h⟩ := N.exists_isSharedCutoff hc hN
  have h2 := SliceDatum.isSmoothFamily_slices (h.isSmooth_smul_comp N.isIdentification_pairs hv)
  refine (hw.mul (hf.continuous_comp h2)).congr fun t => ?_
  by_cases ht : w t = 0
  · simp [ht]
  · refine congrArg (w t * f ·) (SliceDatum.slices_congr fun y => ?_)
    exact (congrArg (· • v (N.map (t, y))) (h1 t (subset_tsupport _ ht))).trans (one_smul _ _)

/-- **Means of invariant functions** over times of a neck are conditions. -/
theorem SpincBundle.Neck.isCondition_mean :
    S.theory.IsCondition fun (_ : Unit) v => ∫ t, w t * f (N.slice v t) := by
  have h0 (s : ℝ) : Continuous fun t => max (s * w t) 0 :=
    (continuous_const.mul hw).max continuous_const
  have h1 (s : ℝ) : Function.support (fun t => max (s * w t) 0) ⊆ Function.support w :=
    fun t ht h => ht (by simp [h])
  have h2 (s : ℝ) : HasCompactSupport fun t => max (s * w t) 0 := hc.mono (h1 s)
  have h3 (s : ℝ) : tsupport (fun t => max (s * w t) 0) ⊆ N.times :=
    (closure_mono (h1 s)).trans hN
  have h4 (s : ℝ) := isCondition_integral_mul hf (h0 s) (h2 s) (h3 s) fun t => le_max_right _ _
  refine isCondition_congr (((h4 1).prodMk (h4 (-1))).comp (f := fun q => q.2.1 - q.2.2)
    (by fun_prop)) fun _ v hv => ?_
  have hi (s : ℝ) : Integrable fun t => max (s * w t) 0 * f (N.slice v t) :=
    (continuous_mul_slice hf (h0 s) (h2 s) (h3 s) hv).integrable_of_hasCompactSupport
      (h2 s).mul_right
  refine .trans (integral_congr_ae (ae_of_all _ fun t => ?_)) (integral_sub (hi 1) (hi (-1)))
  simp only [← sub_mul, one_mul, neg_one_mul, max_zero_sub_eq_self]

end Neck

namespace SliceDatum

variable {D : SliceDatum}

variable (D) in
/-- **Means of invariant functions** are conditions which have velocities. -/
theorem isObservable_means {f : MonopoleFloer.Field D.Slice → G → ℝ}
    (hf : ∀ g, D.IsInvariantFunction fun x => f x g) :
    D.IsObservable (Prod.map Weight.velocity id) fun v => means fun t => f (D.neck.slice v t) := by
  have hs (c : ℝ → D.Slice → ℝ) (w : ℝ → MonopoleFloer.Field D.Slice) :
      D.neck.slice (D.pathEquiv (c, w)) = w := congrArg Prod.snd (D.pathEquiv.symm_apply_apply _)
  refine ⟨fun ⟨ρ, g⟩ => SpincBundle.Neck.isCondition_mean (N := D.neck) (hf g) ρ.2.1.continuous
    ρ.2.2 (subset_univ _), fun {w} hw k τ => ?_, fun {w} hw ⟨ρ, g⟩ => ?_⟩
  · simp only [hs]
    exact hasDerivAt_means (fun g => (hf g).continuous_comp hw) k τ
  · obtain ⟨a, h1, h2⟩ := (hf g).exists_hasDerivAt_integral hw continuous_id ρ.2.1.continuous ρ.2.2
    have h3 := hasDerivAt_means (fun g => (hf g).continuous_comp hw) (ρ, g) 0
    simp only [add_zero] at h3
    simp only [D.neck.slice_add_smul, hs]
    exact h1.congr_deriv (h2.unique h3)

end SliceDatum

end FurtherProofs.MonopoleKnot
