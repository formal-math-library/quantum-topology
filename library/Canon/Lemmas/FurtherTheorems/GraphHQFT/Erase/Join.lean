/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Blend

/-!
# Joining maps of columns

Two maps of space that agree on a slab over the base of the unit box are joined along this slab.

## Main definitions

* `FurtherTheorems.GraphHQFT.slab`, `FurtherTheorems.GraphHQFT.column`: points over the base of the box.

## Main results

* `FurtherTheorems.GraphHQFT.exists_join`: the joined map.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- The slab of the points at heights between `a` and `b`, over the base of the unit box. -/
def slab (a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc a b ×ˢ Icc (-1) 1

theorem slab_subset_closure_interior {a b : ℝ} (h : a < b) :
    slab a b ⊆ closure (interior (slab a b)) := by
  rw [slab, interior_prod_eq, interior_prod_eq, closure_prod_eq, closure_prod_eq, interior_Icc,
    interior_Icc, interior_Icc, closure_Ioo zero_ne_one, closure_Ioo h.ne,
    closure_Ioo (by norm_num)]

/-- The points over the base of the unit box. -/
def column : Set (ℝ × ℝ × ℝ) :=
  Icc 0 1 ×ˢ univ ×ˢ Icc (-1) 1

/-- **Joining.**  Two maps that agree on a slab are joined along it. -/
theorem exists_join {f g : ℝ × ℝ × ℝ → M} {a b : ℝ} (hab : a < b)
    (hf : ∀ p ∈ slab a b, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f p)
    (hg : ∀ p ∈ slab a b, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g p)
    (hfg : EqOn f g (slab a b)) (hi : InjOn g (slab a b)) : ∃ h : ℝ × ℝ × ℝ → M,
      EqOn h f (slab a b) ∧ (∀ p ∈ slab a b, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ h p) ∧
      (∀ p ∈ column, b ≤ p.2.1 → h =ᶠ[𝓝 p] f) ∧ ∀ p ∈ column, p.2.1 ≤ a → h =ᶠ[𝓝 p] g := by
  set c := a + (b - a) / 3
  set d := b - (b - a) / 3
  have hc : a < c := by simp only [c]; linarith
  have hcd : c < d := by simp only [c, d]; linarith
  have hd : d < b := by simp only [d]; linarith
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := exists_blend
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (slab_subset_closure_interior hab)
    hf hg hfg hi (χ := fun p => MonotoneInterpolation.switch c d p.2.1)
    ((MonotoneInterpolation.contDiff_switch c d).comp (by fun_prop))
  have ht : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
  have hu {p : ℝ × ℝ × ℝ} (hp : p ∈ slab a b) (hb : d < p.2.1) : h =ᶠ[𝓝 p] f := by
    filter_upwards [h₃.filter_mono (nhds_le_nhdsSet hp), (isOpen_Ioi.preimage ht).mem_nhds hb]
      with q hq hq' using hq (MonotoneInterpolation.switch_of_ge hcd hq'.le)
  have hl {p : ℝ × ℝ × ℝ} (hp : p ∈ slab a b) (hb : p.2.1 < c) : h =ᶠ[𝓝 p] g := by
    filter_upwards [h₄.filter_mono (nhds_le_nhdsSet hp), (isOpen_Iio.preimage ht).mem_nhds hb]
      with q hq hq' using hq (MonotoneInterpolation.switch_of_le hcd hq'.le)
  classical
  set k : ℝ × ℝ × ℝ → M := fun p => if b ≤ p.2.1 then f p else if p.2.1 ≤ a then g p else h p
  have hk {p : ℝ × ℝ × ℝ} (hp : p ∈ slab a b) : k =ᶠ[𝓝 p] h := by
    filter_upwards [h₃.filter_mono (nhds_le_nhdsSet hp), h₄.filter_mono (nhds_le_nhdsSet hp)]
      with q hq hq'
    simp only [k]
    split_ifs with hb ha
    · exact (hq (MonotoneInterpolation.switch_of_ge hcd (hd.le.trans hb))).symm
    · exact (hq' (MonotoneInterpolation.switch_of_le hcd (ha.trans hc.le))).symm
    · rfl
  refine ⟨k, fun p hp => (hk hp).self_of_nhds.trans (h₁ hp), fun p hp =>
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h₂ p hp) (hk hp).symm, fun p hp hb => ?_,
    fun p hp ha => ?_⟩
  · rcases hb.eq_or_lt with hb | hb
    · have hp' : p ∈ slab a b := ⟨hp.1, ⟨hab.le.trans hb.le, hb.ge⟩, hp.2.2⟩
      exact (hk hp').trans (hu hp' (hd.trans_eq hb))
    · filter_upwards [(isOpen_Ioi.preimage ht).mem_nhds hb] with q hq using if_pos (le_of_lt hq)
  · rcases ha.eq_or_lt with ha | ha
    · have hp' : p ∈ slab a b := ⟨hp.1, ⟨ha.ge, ha.le.trans hab.le⟩, hp.2.2⟩
      exact (hk hp').trans (hl hp' (ha.trans_lt hc))
    · filter_upwards [(isOpen_Iio.preimage ht).mem_nhds ha] with q hq
      exact (if_neg (not_le.2 (lt_trans hq hab))).trans (if_pos (le_of_lt hq))

end FurtherTheorems.GraphHQFT

end
