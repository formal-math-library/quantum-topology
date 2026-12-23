/-
Connections with points which are close to each other.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Close
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Separation
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ApproximateCount

/-!
# Connections which are close to each other

If there are equivalent connections with points as near as one likes to two connections with points,
then these are equivalent, too.

## Main result

* `FurtherProofs.PropertyP.eventually_isGaugeEquivalent`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {ι : Type*} [Fintype ι]
  {A A' : Fin 4 → M → ℍ[ℝ]}

/-- **Connections with points are equivalent** if there are equivalent ones as near to them as one
likes. -/
theorem eventually_isGaugeEquivalent (ht : IsTwist e q) (hA : IsConnection I q A)
    (hA' : IsConnection I q A') (x x' : ι → M) : ∀ᶠ η : ℝ≥0 in 𝓝[>] 0,
      ∀ {J J' : TwistedJets (twistForm q) imaginaryForms he} {w w' : M → FormSpace}
        {v v' : ι → ℍ[ℝ]}, IsSmoothJet J w → IsSmoothJet J' w' → ‖J‖ ≤ η → ‖J'‖ ≤ η → ‖v‖ ≤ η →
        ‖v'‖ ≤ η → IsGaugeEquivalent e q (A + components w) (A' + components w') →
        ((fun i => frameShift e (x i) (v i)) = fun i => frameShift e (x' i) (v' i)) →
          IsGaugeEquivalent e q A A' ∧ x = x' := by
  have h0 : IsGaugeEquivalent e q A A' ∨ ∀ᶠ η : ℝ≥0 in 𝓝[>] 0, ∀ u ∈ gaugeGroup I q,
      (2 * η : ℝ≥0) < eLpNorm (toForm (gaugeTransform e u A - A')) 2 (frameVolume e) := by
    refine or_iff_not_imp_left.2 fun h => ?_
    obtain ⟨K, ε, -, hε, hK⟩ := exists_le_eLpNorm_gaugeTransform_sub he ht (fun i => (hA i).1)
      (fun i => (hA' i).1) h
    have h2 : ∀ᶠ η : ℝ≥0 in 𝓝[>] 0, 2 * η < ε :=
      (((by fun_prop : Continuous fun η : ℝ≥0 => 2 * η).tendsto' 0 0
        (mul_zero 2)).eventually_lt_const hε).filter_mono nhdsWithin_le_nhds
    filter_upwards [h2] with η hη
    refine fun u hu => (ENNReal.coe_lt_coe.2 hη).trans_le ((hK u fun x _ =>
      ⟨(hu.1 x).of_le ?_, hu.2.1 x, fun g _ => hu.2.2 g x⟩).trans
        (eLpNorm_mono_measure _ Measure.restrict_le_self))
    simp
  have h1 : x = x' ∨ ∀ᶠ η : ℝ≥0 in 𝓝[>] 0, ∀ v v' : ι → ℍ[ℝ], ‖v‖ ≤ η → ‖v'‖ ≤ η →
      (fun i => frameShift e (x i) (v i)) ≠ fun i => frameShift e (x' i) (v' i) := by
    refine or_iff_not_imp_left.2 fun h => ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have hc : ∀ x : M, Tendsto (frameShift e x) (𝓝 0) (𝓝 x) := fun x => by
      have h1 := (eventually_contMDiffAt_frameShift (e := e) (x := x)).self_of_nhds.continuousAt
      rwa [ContinuousAt, frameShift_zero] at h1
    obtain ⟨U, V, hU, hV, hUV⟩ := t2_separation_nhds hi
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (((hc (x i)).eventually hU).and
      ((hc (x' i)).eventually hV))
    have h2 : ∀ᶠ η : ℝ≥0 in 𝓝[>] 0, (η : ℝ) < r :=
      (((by fun_prop : Continuous fun η : ℝ≥0 => (η : ℝ)).tendsto' 0 0 rfl).eventually_lt_const
        hr).filter_mono nhdsWithin_le_nhds
    filter_upwards [h2] with η hη
    refine fun v v' hv hv' hvv => hUV.ne_of_mem (hr' (v i) (mem_ball_zero_iff.2 ?_)).1
      (hr' (v' i) (mem_ball_zero_iff.2 ?_)).2 (congrFun hvv i)
    · exact (norm_le_pi_norm v i).trans_lt (hv.trans_lt hη)
    · exact (norm_le_pi_norm v' i).trans_lt (hv'.trans_lt hη)
  have h2 : ∀ᶠ η : ℝ≥0 in 𝓝[>] 0, IsGaugeEquivalent e q A A' ∨ ∀ u ∈ gaugeGroup I q,
      (2 * η : ℝ≥0) < eLpNorm (toForm (gaugeTransform e u A - A')) 2 (frameVolume e) :=
    h0.elim (fun h => .of_forall fun _ => .inl h) fun h => h.mono fun _ => .inr
  have h3 : ∀ᶠ η : ℝ≥0 in 𝓝[>] 0, x = x' ∨ ∀ v v' : ι → ℍ[ℝ], ‖v‖ ≤ η → ‖v'‖ ≤ η →
      (fun i => frameShift e (x i) (v i)) ≠ fun i => frameShift e (x' i) (v' i) :=
    h1.elim (fun h => .of_forall fun _ => .inl h) fun h => h.mono fun _ => .inr
  filter_upwards [h2, h3] with η h2 h3 J J' w w' v v' hw hw' hJ hJ' hv hv' ⟨u, hu, huB⟩ hx
  refine ⟨h2.resolve_right fun h => (h u hu).not_ge ?_, h3.resolve_right fun h => h v v' hv hv' hx⟩
  have h4 : toForm (gaugeTransform e u A - A') = toForm (gaugeTransform e u A -
      gaugeTransform e u (A + components w)) + toForm (A' + components w' - A') := by
    rw [huB]
    funext x
    ext i : 1
    exact (sub_add_sub_cancel _ _ _).symm
  have hn : ∀ {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace},
      IsSmoothJet J w → ‖J‖ ≤ η → eLpNorm w 2 (frameVolume e) ≤ η := fun {J _} hw hJ =>
    hw.eLpNorm_two_le.trans (by rw [enorm_eq_nnnorm]; exact_mod_cast (hJ : (‖J‖₊ : ℝ) ≤ η))
  have h5 : ∀ (A : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace), toForm (A + components w - A) = w :=
    fun A w => by
      rw [add_sub_cancel_left]
      rfl
  have h6 : eLpNorm (toForm (gaugeTransform e u A - gaugeTransform e u (A + components w))) 2
      (frameVolume e) = eLpNorm w 2 (frameVolume e) := by
    refine eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)
    rw [norm_toForm_gaugeTransform_sub hu.2.1, toForm_sub, Pi.sub_apply, norm_sub_rev,
      ← Pi.sub_apply, ← toForm_sub, h5 A w]
  rw [h4, two_mul, ENNReal.coe_add]
  refine (eLpNorm_add_le ?_ ?_ one_le_two).trans (add_le_add (h6.trans_le (hn hw hJ)) ?_)
  · exact ((hA.gaugeTransform ht he hu).continuous_toForm_sub ((hA.add
      hw.isConnection).gaugeTransform ht he hu)).aestronglyMeasurable
  · exact ((hA'.add hw'.isConnection).continuous_toForm_sub hA').aestronglyMeasurable
  · rw [h5]
    exact hn hw' hJ'

end FurtherProofs.PropertyP
