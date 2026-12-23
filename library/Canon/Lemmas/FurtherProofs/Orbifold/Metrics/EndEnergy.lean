/-
The energy of connections over four-orbifolds with ends for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LimitEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.TimeEnergy
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The energy over orbifolds with ends for another metric

Let a Riemannian metric on an orbifold with cylindrical ends be changed on a compact set.  The ends
begin later for the new metric.  Only the curvature in the direction of the time counts there.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.endDensity_stretch`: far out the density is
  the same.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_lintegral_stretch_le_of_lt`: the
  energy on parts of the ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_lintegral_stretch_le`: the energy on
  the orbifold.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
  {A : X → FormSpace}

section

variable {G : T.Stretch} {R : ℝ} (hR : 0 ≤ R) (h : ∀ x, R < W.time x → G.toFun x = 1)

/-- The energy on the ends for another metric. -/
theorem endDensity_stretch {x : X} (hA : F.forms.IsSmoothAt A x) (hx : R < W.time x) :
    (F.stretch G).endDensity (W.stretch hR h).time (G.components A) x =
      F.endDensity W.time A x := by
  have h1 : 0 < (W.stretch hR h).time x := sub_pos.2 hx
  rw [endDensity, endDensity, if_pos h1, if_pos (hR.trans_lt hx)]
  simp only [F.curvature_stretch G hA, h x hx, PropertyP.rotated_one]

end

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- The energy on parts of the ends for another metric. -/
theorem exists_lintegral_stretch_le_of_lt {G : T.Stretch} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x, R < W.time x → G.toFun x = 1) : ∃ C : ℝ≥0, 0 < C ∧ ∀ (A : X → FormSpace) (U : Set X),
      F.IsConnection A → MeasurableSet U → (∀ x ∈ U, R < W.time x) →
        ∫⁻ x in U, (F.stretch G).endDensity (W.stretch hR h).time (G.components A) x
          ∂(T.stretch G).volume ≤ C * ∫⁻ x in U, F.endDensity W.time A x ∂T.volume := by
  by_contra hG
  obtain ⟨C, hC, h1, -⟩ := G.exists_volume_le (W.isEndSystem.isCompact_le R)
    fun x hx => h x (not_le.1 hx)
  refine hG ⟨C, zero_lt_one.trans_le hC, fun A U hA hU hUR => ?_⟩
  calc _ = ∫⁻ x in U, F.endDensity W.time A x ∂(T.stretch G).volume :=
        setLIntegral_congr_fun hU fun x hx =>
          W.endDensity_stretch hR h (hA.1.isSmoothAt x) (hUR x hx)
    _ ≤ ∫⁻ x in U, F.endDensity W.time A x ∂(C : ℝ≥0∞) • T.volume :=
        lintegral_mono' (Measure.restrict_mono subset_rfl h1) le_rfl
    _ = _ := by rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Stretch} {R : ℝ}

section

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- **The density of the energy for the metric `G l₀`** is bounded by that for the given metric, of
which only a part counts on the ends, and by the self-dual curvature for any metric near `G l₀`. -/
theorem exists_endDensity_stretch_le (hG : MetricFrame.IsSmoothFamily G) (l₀ : Λ) (hR : 0 ≤ R)
    (h : ∀ x, R < W.time x → (G l₀).toFun x = 1) :
    ∃ C : ℝ≥0, ∀ᶠ l in 𝓝 l₀, ∀ (A : X → FormSpace) (b : ℝ≥0) (x : X), F.forms.IsSmoothAt A x →
      (W.time x ≤ R →
        ∑ i, ‖(F.stretch (G l)).selfDualCurvature ((G l).components A) i x‖ ^ 2 ≤ b) →
      (F.stretch (G l₀)).endDensity (W.stretch hR h).time ((G l₀).components A) x ≤
        C * (F.endDensity W.time A x + b) := by
  by_contra hgoal
  obtain ⟨C, hC, h2⟩ := hG.exists_energyDensity_le_sum F (W.isEndSystem.isCompact_le R) l₀
  refine hgoal ⟨max 1 C.toNNReal, h2.mono fun l hl A b x hA hb => ?_⟩
  by_cases hx : W.time x ≤ R
  · refine ((F.stretch (G l₀)).isEnergyPart_endDensity _ |>.le _ x).trans ?_
    have h6 : ENNReal.ofReal (∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2) ≤
        F.endDensity W.time A x := by
      refine ENNReal.ofReal_le_ofReal ?_
      split_ifs
      · exact le_rfl
      · exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)
    refine (ENNReal.ofReal_le_ofReal ((hl x hx A hA).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hb hx)) hC.le))).trans ?_
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) b.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right _ _)) (add_le_add h6 le_rfl)
  · rw [W.endDensity_stretch hR h hA (not_le.1 hx)]
    exact le_self_add.trans (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 (le_max_left _ _)))

end

/-- **The energy for the metric `G l₀`** is bounded in the same way. -/
theorem exists_lintegral_stretch_le (hG : MetricFrame.IsSmoothFamily G) (l₀ : Λ)
    (hR : 0 ≤ R) (h : ∀ x, R < W.time x → (G l₀).toFun x = 1) :
    ∃ C : ℝ≥0, ∀ᶠ l in 𝓝 l₀, ∀ (A : X → FormSpace) (b : ℝ≥0), F.IsConnection A →
      (∀ x, W.time x ≤ R →
        ∑ i, ‖(F.stretch (G l)).selfDualCurvature ((G l).components A) i x‖ ^ 2 ≤ b) →
      ∀ U : Set X,
        ∫⁻ x in U, (F.stretch (G l₀)).endDensity (W.stretch hR h).time ((G l₀).components A) x
          ∂(T.stretch (G l₀)).volume ≤ C * (∫⁻ x in U, F.endDensity W.time A x ∂T.volume + b) := by
  classical
  have hK := W.isEndSystem.isCompact_le R
  by_contra hgoal
  obtain ⟨c, hc⟩ := W.exists_endDensity_stretch_le hG l₀ hR h
  obtain ⟨v, hv, h3, -⟩ := (G l₀).exists_volume_le hK fun x hx => h x (not_le.1 hx)
  set V : ℝ≥0 := (T.volume {x | W.time x ≤ R}).toNNReal
  have hV : T.volume {x | W.time x ≤ R} = V := (ENNReal.coe_toNNReal hK.measure_lt_top.ne).symm
  have hKm : MeasurableSet {x | W.time x ≤ R} :=
    measurableSet_le W.isEndSystem.contMDiff.continuous.measurable measurable_const
  refine hgoal ⟨v * (c * (1 + V)), hc.mono fun l hl A b hA hb U => ?_⟩
  have h4 (x : X) : (F.stretch (G l₀)).endDensity (W.stretch hR h).time ((G l₀).components A) x ≤
      c * (F.endDensity W.time A x + {x | W.time x ≤ R}.indicator (fun _ => (b : ℝ≥0∞)) x) := by
    by_cases hx : W.time x ≤ R
    · rw [indicator_of_mem (show x ∈ {x | W.time x ≤ R} from hx)]
      exact hl A b x (hA.1.isSmoothAt x) (hb x)
    · rw [indicator_of_notMem (show x ∉ {x | W.time x ≤ R} from hx)]
      exact_mod_cast hl A 0 x (hA.1.isSmoothAt x) fun h => absurd h hx
  have hm : Measurable ({x | W.time x ≤ R}.indicator fun _ => (b : ℝ≥0∞)) :=
    measurable_const.indicator hKm
  calc _ ≤ ∫⁻ x in U, c * (F.endDensity W.time A x + {x | W.time x ≤ R}.indicator
          (fun _ => (b : ℝ≥0∞)) x) ∂(v : ℝ≥0∞) • T.volume :=
        (lintegral_mono h4).trans (lintegral_mono' (Measure.restrict_mono subset_rfl h3) le_rfl)
    _ = v * (c * (∫⁻ x in U, F.endDensity W.time A x ∂T.volume +
          ∫⁻ x in U, {x | W.time x ≤ R}.indicator (fun _ => (b : ℝ≥0∞)) x ∂T.volume)) := by
        rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
          lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_right _ hm]
    _ ≤ v * (c * (∫⁻ x in U, F.endDensity W.time A x ∂T.volume + b * V)) := by
        gcongr
        refine (setLIntegral_le_lintegral _ _).trans_eq ?_
        rw [lintegral_indicator hKm, setLIntegral_const, hV]
    _ ≤ _ := by
        push_cast
        rw [mul_assoc, mul_assoc]
        gcongr
        rw [add_mul, one_mul, mul_comm (b : ℝ≥0∞)]
        have h5 : (V : ℝ≥0∞) * b ≤ V * (∫⁻ x in U, F.endDensity W.time A x ∂T.volume + b) := by
          gcongr
          exact le_add_self
        exact add_le_add le_self_add h5

end FurtherProofs.Orbifold.QuaternionBundle.Ends
