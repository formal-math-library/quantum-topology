/-
The energy of paths of monopole fields that converge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.FlowBetween
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeFlow
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Limits of the energy

## Main results

* `FurtherProofs.MonopoleKnot.TendsToPath.tendsto_energy`: the energies of paths which converge do
  so.
* `FurtherProofs.MonopoleKnot.TendsToPath.tendsto_fieldNorm_gaugeField`,
  `FurtherProofs.MonopoleKnot.TendsToPath.tendsto_energy_of_gaugeField`: values and energies of
  paths which converge up to gauge transformations, near times that may depend on the path.
-/

open scoped Manifold ContDiff Topology
open Set MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {J : Set ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y} {a b : ℝ}
include he

/-- **The energies of paths which converge** tend to the energy of the limit. -/
theorem TendsToPath.tendsto_energy (h : TendsToPath e J z w) (hz : ∀ n, IsSmoothFamily (z n))
    (hw : IsSmoothFamily w) (ha : a ∈ J) (hb : b ∈ J) (hab : a + 1 ≤ b) :
    Tendsto (fun n => ∫ t in a..b, fieldNorm e 0 (MonopoleFloer.timeDeriv 1 (z n) t) ^ 2) atTop
      (𝓝 (∫ t in a..b, fieldNorm e 0 (MonopoleFloer.timeDeriv 1 w t) ^ 2)) := by
  have hd {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) :=
    MonopoleFloer.isSmoothFamily_timeDeriv hw 1
  have hc {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) :=
    continuous_fieldNorm_family he (hd hw) 0
  have h0 (x : MonopoleFloer.Field Y) : 0 ≤ fieldNorm e 0 x := Real.sqrt_nonneg _
  -- the speeds converge uniformly
  have h1 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      |fieldNorm e 0 (MonopoleFloer.timeDeriv 1 (z n) t) -
        fieldNorm e 0 (MonopoleFloer.timeDeriv 1 w t)| ≤ ε := by
    filter_upwards [(h.timeDeriv (he := he) hz hw).eventually_fieldNorm_le he (fun n => hd (hz n))
      (hd hw) ha hb hab 0 hε] with n hn t ht
    have h2 := isSmoothField_slice (hd (hz n)) t
    have h3 := isSmoothField_slice (hd hw) t
    have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
    have h4 := fieldNorm_sub_le he h2 h3 h0 0
    have h5 := fieldNorm_sub_le he h3 h2 h0 0
    rw [sub_zero, sub_zero] at h4 h5
    rw [fieldNorm_sub_comm he h3 h2] at h5
    exact abs_sub_le_iff.2
        ⟨(sub_le_iff_le_add.2 h4).trans (hn t ht), (sub_le_iff_le_add.2 h5).trans (hn t ht)⟩
  have hI {t : ℝ} (ht : t ∈ uIoc a b) : t ∈ Icc a b := by
    rw [uIoc_of_le ((le_add_of_nonneg_right zero_le_one).trans hab)] at ht
    exact Ioc_subset_Icc_self ht
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => (fieldNorm e 0 (MonopoleFloer.timeDeriv 1 w t) + 1) ^ 2)
    (.of_forall fun n => ((hc (hz n)).pow 2).aestronglyMeasurable) ?_
    ((((hc hw).add continuous_const).pow 2).intervalIntegrable _ _)
    (ae_of_all _ fun t ht => (Metric.tendsto_nhds.2 fun ε hε => ?_).pow 2)
  · filter_upwards [h1 one_pos] with n hn
    refine ae_of_all _ fun t ht => ?_
    rw [norm_pow, Real.norm_of_nonneg (h0 _)]
    exact pow_le_pow_left₀ (h0 _) (sub_le_iff_le_add'.1 (abs_le.1 (hn t (hI ht))).2) 2
  · filter_upwards [h1 (half_pos hε)] with n hn
    exact (hn t (hI ht)).trans_lt (half_lt_self hε)

section Gauge

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {τ : ℕ → ℝ}
  {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y)
  (h : TendsToPath e J (fun n t => gaugeField he u (g n) (z n (τ n + t))) w)
  (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) (ha : a ∈ J) (hb : b ∈ J)
  (hab : a + 1 ≤ b)
include hu hu0 hg h hz hw ha hb hab

/-- **Paths which converge up to gauge transformations**, near the times `τ n`, do so at each
time. -/
theorem TendsToPath.tendsto_fieldNorm_gaugeField {t : ℝ} (ht : t ∈ Icc a b) (k : ℕ) :
    Tendsto (fun n => fieldNorm e k (gaugeField he u (g n) (z n (τ n + t)) - w t)) atTop (𝓝 0) := by
  have hv (n : ℕ) : IsSmoothFamily fun t => z n (τ n + t) := by
    simpa only [add_comm] using isSmoothFamily_shift (hz n) (τ n)
  refine tendsto_order.2 ⟨fun r hr => .of_forall fun n => hr.trans_le (Real.sqrt_nonneg _),
    fun r hr => ?_⟩
  filter_upwards [h.eventually_fieldNorm_le he (fun n => isSmoothFamily_gaugeField he hu hu0 (hv n)
    (G := fun _ => g n) ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2) hw ha hb hab k
      (half_pos hr)] with n hn
  exact (hn t ht).trans_lt (half_lt_self hr)

/-- **The energies of paths which converge up to gauge transformations**, near the times `τ n`, tend
to the energy of the limit. -/
theorem TendsToPath.tendsto_energy_of_gaugeField :
    Tendsto (fun n => ∫ t in (τ n + a)..(τ n + b),
      fieldNorm e 0 (MonopoleFloer.timeDeriv 1 (z n) t) ^ 2) atTop
      (𝓝 (∫ t in a..b, fieldNorm e 0 (MonopoleFloer.timeDeriv 1 w t) ^ 2)) := by
  let v (n : ℕ) (t : ℝ) : MonopoleFloer.Field Y := z n (t + τ n)
  have hv (n : ℕ) : IsSmoothFamily (v n) := isSmoothFamily_shift (hz n) (τ n)
  have h' : TendsToPath e J (fun n t => gaugeField he u (g n) (v n t)) w := by
    simpa only [v, add_comm] using h
  refine (h'.tendsto_energy he (fun n => isSmoothFamily_gaugeField he hu hu0 (hv n)
    (G := fun _ => g n) ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2) hw ha hb hab).congr
      fun n => ?_
  simp only [timeDeriv_gaugeField he (g n) (hv n), fieldNorm_zero_turnField hu0 (hg n)]
  simp only [v, timeDeriv_shift]
  rw [intervalIntegral.integral_comp_add_right
    fun t => fieldNorm e 0 (MonopoleFloer.timeDeriv 1 (z n) t) ^ 2, add_comm a, add_comm b]

end Gauge

end FurtherProofs.MonopoleKnot
