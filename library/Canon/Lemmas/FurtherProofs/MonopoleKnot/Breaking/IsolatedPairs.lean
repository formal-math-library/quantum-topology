/-
Nondegenerate stationary pairs are isolated in square mean.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ZeroLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Clusters

/-!
# Isolated stationary pairs

A stationary pair at which the functional is Morse is isolated: a stationary pair near one of its
gauge transforms is a gauge transform of it.  By the compactness of the set of stationary pairs up
to gauge transformations it is enough to measure the distance in square mean.

## Main results

* `FurtherProofs.MonopoleKnot.IsMorseAt.exists_forall_isNearPair`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x : MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hx : IsMorseAt he u q x)
include hu hu0 hq hx

/-- **Nondegenerate stationary pairs are isolated**, up to gauge transformations. -/
theorem IsMorseAt.exists_forall_isNearPair [PreconnectedSpace Y] (hx0 : IsSmoothField x) :
    ∃ ρ > 0, ∀ y, IsStationary he u q y → IsNearPair he u 0 ρ y x →
      ∃ g ∈ gaugeGroup Y, gaugeField he u g y = x := by
  have hn := contMDiff_direction he u hu hu0
  by_contra! H
  choose y hy hyx hne using fun n : ℕ => H _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  obtain ⟨φ, hφ, h, hh, w, hw, -, hlim⟩ := (isTameFamily_const he hu hu0
    hq).exists_subseq_gradient_eq_zero hu hu0 hq (fun x _ => by simp [fieldNorm_zero_right])
      (fun n => (hy n).smooth) fun n => (hy n).gradient_eq_zero
  -- the limit is gauge equivalent to the given pair
  obtain ⟨l, hl, rfl⟩ := exists_gaugeField_eq_of_forall_isNearPair hu hu0 hw hx0 fun ρ hρ => by
    obtain ⟨n, h1, h2⟩ := (((hlim 0).eventually_le_const (half_pos hρ)).and
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
        hφ.tendsto_atTop).eventually_le_const (half_pos hρ))).exists
    exact (IsNearPair.trans hu hu0 ⟨_, hh n, h1⟩ ((hyx (φ n)).mono le_rfl h2) (hy (φ n)).smooth hw
      hx0).mono le_rfl (add_halves ρ).le
  obtain ⟨ε, hε, C, h1⟩ := hx.exists_gaugeField_sub_le hu hu0 hq le_rfl
  obtain ⟨n, h2⟩ := ((tendsto_fieldNorm_gaugeField hu hu0 hl (fun n => isSmoothField_gaugeField hn
    (hh n) (hy (φ n)).smooth) hw 2 (hlim 2)).eventually_le_const hε).exists
  rw [gaugeField_gaugeField hu0 hl (hh n)] at h2
  have h3 := mul_mem_gaugeGroup (hh n) hl
  obtain ⟨g, hg, h4⟩ := h1 _ (isSmoothField_gaugeField hn h3 (hy (φ n)).smooth) h2
  refine hne (φ n) _ (mul_mem_gaugeGroup h3 hg) ?_
  rw [← gaugeField_gaugeField hu0 hg h3]
  refine eq_of_fieldNorm_sub_le_zero he (isSmoothField_gaugeField hn hg (isSmoothField_gaugeField hn
    h3 (hy (φ n)).smooth)) hx0 (h4.trans_eq ?_)
  rw [(((hy (φ n)).gaugeField hq hu0 hn h3).gaugeField hq hu0 hn hg).gradient_eq_zero,
    fieldNorm_zero_right, mul_zero]

end FurtherProofs.MonopoleKnot
