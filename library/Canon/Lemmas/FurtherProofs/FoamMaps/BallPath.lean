/-
Balls at infinity which avoid a foam.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SharpAtlas

/-!
# Paths of balls at infinity

Small balls at infinity avoid a foam.  So any two balls which avoid its ends are joined by a path of
balls which avoid it.

## Main results

* `FurtherProofs.FoamMaps.exists_radii`: balls which avoid a compact set.
* `FurtherProofs.FoamMaps.exists_isBallPath`: balls which avoid a foam.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter InstantonWeb
open GaugeAnalysis.WebAtlas (norm_mul_norm_eq_one norm_mul_lt_one)

noncomputable section

namespace FurtherProofs.FoamMaps

/-- A smooth path of radii of balls at infinity which avoid a compact set, with given ends. -/
theorem exists_radii {T : Set SpaceTime} (hT : IsCompact T) {α β r₀ r₁ : ℝ} (hαβ : α < β)
    (h₀ : 0 < r₀) (h₁ : 0 < r₁) (hT₀ : ∀ q ∈ T, q.1 ≤ α → ‖q.2‖ * r₀ < 1)
    (hT₁ : ∀ q ∈ T, β ≤ q.1 → ‖q.2‖ * r₁ < 1) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, 0 < σ t) ∧ (∀ t ≤ α, σ t = r₀) ∧ (∀ t, β ≤ t → σ t = r₁) ∧
      ∀ q ∈ T, ‖q.2‖ * σ q.1 < 1 := by
  let C (t : ℝ) : Set ℝ := {v | 0 < v ∧ (∀ x, (t, x) ∈ T → ‖x‖ * v < 1) ∧ (t ≤ α → v = r₀) ∧
    (β ≤ t → v = r₁)}
  have h1 (r : ℝ) (t : ℝ) (ht : ∀ x, (t, x) ∈ T → ‖x‖ * r < 1) :
      ∀ᶠ t' in 𝓝 t, ∀ x, (t', x) ∈ T → ‖x‖ * r < 1 := by
    have h2 : IsClosed (Prod.fst '' (T ∩ {q : SpaceTime | 1 ≤ ‖q.2‖ * r})) :=
      ((hT.inter_right (isClosed_le continuous_const
        (continuous_snd.norm.mul continuous_const))).image continuous_fst).isClosed
    filter_upwards [h2.isOpen_compl.mem_nhds fun ⟨q, hq, e⟩ => (ht q.2 (e ▸ hq.1)).not_ge hq.2]
      with t' ht' x hx
    exact not_le.1 fun h3 => ht' ⟨_, ⟨hx, h3⟩, rfl⟩
  have h2 (t : ℝ) : Convex ℝ (C t) := by
    rintro v ⟨h3, h4, h5, h6⟩ w ⟨h3', h4', h5', h6'⟩ a b ha hb hab
    refine ⟨convex_Ioi (0 : ℝ) h3 h3' ha hb hab, fun x hx => ?_, fun ht => ?_, fun ht => ?_⟩
    · have h7 := convex_Iio (𝕜 := ℝ) (1 : ℝ) (h4 x hx) (h4' x hx) ha hb hab
      exact lt_of_eq_of_lt (by simp only [smul_eq_mul]; ring) h7
    · rw [h5 ht, h5' ht, ← add_smul, hab, one_smul]
    · rw [h6 ht, h6' ht, ← add_smul, hab, one_smul]
  have h3 (t : ℝ) : ∃ v, ∀ᶠ t' in 𝓝 t, v ∈ C t' := by
    rcases le_or_gt t α with ht | ht
    · refine ⟨r₀, ?_⟩
      filter_upwards [h1 r₀ t fun x hx => hT₀ (t, x) hx ht,
        eventually_lt_nhds (ht.trans_lt hαβ)]
        with t' h4 h5 using ⟨h₀, h4, fun _ => rfl, fun h6 => (h6.not_gt h5).elim⟩
    rcases le_or_gt β t with ht' | ht'
    · refine ⟨r₁, ?_⟩
      filter_upwards [h1 r₁ t fun x hx => hT₁ (t, x) hx ht', eventually_gt_nhds ht]
        with t' h4 h5 using ⟨h₁, h4, fun h6 => (h6.not_gt h5).elim, fun _ => rfl⟩
    · obtain ⟨R, hR, hTR⟩ := hT.isBounded.exists_pos_norm_le
      refine ⟨(R + 1)⁻¹, ?_⟩
      filter_upwards [eventually_gt_nhds ht, eventually_lt_nhds ht'] with t' h4 h5
      refine ⟨by positivity, fun x hx => ?_, fun h6 => (h6.not_gt h4).elim, fun h6 =>
        (h6.not_gt h5).elim⟩
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith [(norm_snd_le (t', x)).trans (hTR _ hx)]
  obtain ⟨σ, hσ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, ℝ) h2 h3
  exact ⟨σ, σ.contMDiff.contDiff, fun t => (hσ t).1, fun t => (hσ t).2.2.1, fun t => (hσ t).2.2.2,
    fun q hq => (hσ q.1).2.1 q.2 hq⟩

/-- The balls at infinity avoid the points of small norm. -/
theorem notMem_image_closedBall {x : Space} {r : ℝ} (h : ‖x‖ * r < 1) :
    toSphere x ∉ fromInfinity '' closedBall 0 r := by
  rintro ⟨y, hy, e⟩
  have h1 := norm_mul_norm_eq_one e.symm
  have h2 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) (norm_nonneg x)
  linarith

/-- **Balls which avoid the ends of a foam** are joined by balls which avoid the foam. -/
theorem exists_isBallPath {K₀ K₁ : Web} (F : Foam K₀ K₁) {r₀ r₁ : ℝ} (h₀ : IsBallRadius K₀ r₀)
    (h₁ : IsBallRadius K₁ r₁) : ∃ ρ, IsBallPath F r₀ r₁ ρ ∧
      ∃ ε > 0, ∀ t, (t < ε → ρ t = r₀) ∧ (1 - ε < t → ρ t = r₁) := by
  obtain ⟨ε, hε, hc⟩ := F.exists_collar
  have h2 : min ε 1 / 4 < ε := by linarith [min_le_left ε 1]
  obtain ⟨ρ, h3, h4, h5, h6, h7⟩ := exists_radii F.isCompact_carrier
    (α := min ε 1 / 4) (β := 1 - min ε 1 / 4) (by linarith [min_le_right ε 1]) h₀.1 h₁.1
    (fun q hq h => norm_mul_lt_one h₀
      (((hc q.1 q.2).1 (F.subset_slab hq).1.1 (h.trans_lt h2)).1 hq))
    fun q hq h => norm_mul_lt_one h₁
      (((hc q.1 q.2).2 (by linarith) (F.subset_slab hq).1.2).1 hq)
  have h8 : 0 < min ε 1 / 4 := by positivity
  exact ⟨ρ, ⟨h3, h4, fun t ht => h5 t (ht.trans h8.le), fun t ht => h6 t (by linarith),
    fun t x hx => notMem_image_closedBall (h7 (t, x) hx)⟩, min ε 1 / 4, h8,
      fun t => ⟨fun ht => h5 t ht.le, fun ht => h6 t ht.le⟩⟩

end FurtherProofs.FoamMaps
