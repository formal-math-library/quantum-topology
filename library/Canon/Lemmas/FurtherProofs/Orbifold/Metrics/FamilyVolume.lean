/-
The volumes of an orbifold for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Embedding

/-!
# Volumes for the metrics of a family on an orbifold

The volumes for nearby metrics of a smooth family are bounded by each other, on compact sets and if
the metrics are equal off a compact set.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.eventually_volume_le`: compact sets.
* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.exists_volume_le`: metrics which are equal
  off a compact set.
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter

namespace FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {G : P → T.Stretch} (hG : IsSmoothFamily G) {K : Set X} (hK : IsCompact K)
  (s₀ : P)
include hG hK

/-- The determinants are at most twice as large as each other. -/
private theorem eventually_det_le : ∀ᶠ s in 𝓝 s₀, ∀ x ∈ K,
    ((G s).toFun x).det ≤ 2 * ((G s₀).toFun x).det ∧
      ((G s₀).toFun x).det ≤ 2 * ((G s).toFun x).det := by
  refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
  have h1 := hG.continuous_det.continuousAt (x := (s₀, x))
  have h2 : ContinuousAt (fun z : P × X => ((G s₀).toFun z.2).det) (s₀, x) :=
    ((G s₀).continuous_det.comp continuous_snd).continuousAt
  have h3 : ((G s₀).toFun x).det < 2 * ((G s₀).toFun x).det := by linarith [(G s₀).det_pos x]
  filter_upwards [h1.eventually_lt (continuousAt_const.mul h2) h3,
    h2.eventually_lt (continuousAt_const.mul h1) h3] with z hz hz'
  exact ⟨hz.le, hz'.le⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [I.Boundaryless]

/-- **The volumes for the metrics of a family** on a compact set. -/
theorem eventually_volume_le : ∀ᶠ s in 𝓝 s₀, ∀ U ⊆ K, MeasurableSet U →
    (T.stretch (G s)).volume.restrict U ≤ (2 : ℝ≥0∞) • (T.stretch (G s₀)).volume.restrict U ∧
      (T.stretch (G s₀)).volume.restrict U ≤ (2 : ℝ≥0∞) • (T.stretch (G s)).volume.restrict U := by
  filter_upwards [hG.eventually_det_le hK s₀] with s hs U hU hUm
  have h {G G' : T.Stretch} (h : ∀ x ∈ K, (G'.toFun x).det ≤ 2 * (G.toFun x).det) :
      (T.stretch G).volume.restrict U ≤ (2 : ℝ≥0∞) • (T.stretch G').volume.restrict U := by
    rw [G.volume_stretch, G'.volume_stretch, restrict_withDensity hUm, restrict_withDensity hUm,
      ← withDensity_smul' _ _ (by simp)]
    refine withDensity_mono ((ae_restrict_mem hUm).mono fun x hx => ?_)
    have h1 := G.det_pos x
    have h2 := G'.det_pos x
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, inv_le_comm₀ h1 (by positivity), inv_div]
    linarith [h x (hU hx)]
  exact ⟨h fun x hx => (hs x hx).2, h fun x hx => (hs x hx).1⟩

/-- **The volumes of the metrics of a smooth family** are bounded by each other if the metrics are
equal off a compact set. -/
theorem exists_volume_le (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) : ∃ C : ℝ≥0, 1 ≤ C ∧
    ∀ᶠ s in 𝓝 s₀, (T.stretch (G s)).volume ≤ (C : ℝ≥0∞) • T.volume ∧
      T.volume ≤ (C : ℝ≥0∞) • (T.stretch (G s)).volume := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (G s₀).continuous_det.continuousOn
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn
    ((G s₀).continuous_det.inv₀ fun x => ((G s₀).det_pos x).ne').continuousOn
  set B : ℝ≥0 := 1 + 2 * C.toNNReal + 2 * C'.toNNReal with hBdef
  have hB : (B : ℝ) = 1 + 2 * max C 0 + 2 * max C' 0 := by simp [hBdef]
  have h1 := le_max_left C 0
  have h2 := le_max_right C 0
  have h3 := le_max_left C' 0
  have h4 := le_max_right C' 0
  refine ⟨B, (le_add_of_nonneg_right zero_le).trans (le_of_eq (add_assoc _ _ _).symm), ?_⟩
  filter_upwards [hG.eventually_det_le hK s₀] with s hs
  refine Stretch.volume_le_smul fun x => ?_
  by_cases hx : x ∈ K
  · have h5 := (le_abs_self _).trans (hC x hx)
    have h6 : ((G s₀).toFun x).det⁻¹ ≤ C' := (le_abs_self _).trans (hC' x hx)
    have h7 := (G s).det_pos x
    have h8 := (G s₀).det_pos x
    refine ⟨by linarith [hs x hx], ?_⟩
    have h9 : ((G s).toFun x).det⁻¹ ≤ 2 * ((G s₀).toFun x).det⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_comm₀ h7 (by positivity), inv_div]
      linarith [hs x hx]
    linarith
  · rw [h s x hx, Matrix.det_one, inv_one]
    constructor <;> linarith

end FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily
