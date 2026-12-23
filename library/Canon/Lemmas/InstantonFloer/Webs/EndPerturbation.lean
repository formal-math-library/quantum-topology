/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InstantonFloer.Webs.Cobordism

/-!
# The perturbations of a cylindrical end

On the end `[0, ∞) × Y` of a cobordism the perturbation of `Y` is multiplied by a cut-off function
which vanishes near `0` and is one from `1` on, and an auxiliary perturbation by a bump function
with support in `[0, 1]`. Such functions and an auxiliary perturbation are the same as an
`InstantonWeb.EndPerturbation`, whose cut-off function goes on by zero to the compact part.

## Main results

* `InstantonWeb.existsUnique_endPerturbation_iff`
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M}

/-- **The perturbations of an end.**  Smooth functions `φ` on the half-line and `ψ` on the line are
the factors of a perturbation of the end, of exactly one with a given auxiliary term, if and only if
`φ` vanishes near `0` and is one on `[1, ∞)` and `ψ` has its support in `[0, 1]`. -/
theorem existsUnique_endPerturbation_iff {A : BifoldAtlas 3 I M S} {φ ψ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Ici 0)) (hψ : ContDiff ℝ ∞ ψ) (π : Perturbation A U w) :
    (∃! η : EndPerturbation A U w, EqOn η.cutoff φ (Ici 0) ∧ η.bump = ψ ∧ η.auxiliary = π) ↔
      (∀ᶠ s in 𝓝[≥] 0, φ s = 0) ∧ (∀ s, 1 ≤ s → φ s = 1) ∧ tsupport ψ ⊆ Icc 0 1 := by
  constructor
  · rintro ⟨η, ⟨h, rfl, -⟩, -⟩
    obtain ⟨δ, hδ, h0⟩ := η.cutoff_near
    refine ⟨?_, fun s hs => (h (zero_le_one.trans hs)).symm.trans (η.far s hs).1, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hδ)]
        with s hs hs' using (h hs).symm.trans (h0 s hs')
    · refine closure_minimal (fun s hs => ⟨?_, ?_⟩) isClosed_Icc
      · exact le_of_not_ge fun h => hs (η.bump_near s h)
      · exact le_of_not_ge fun h => hs (η.far s h).2
  · rintro ⟨h0, h1, hs⟩
    obtain ⟨ε, hε, h0⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h0)
    have hnear (s : ℝ) (h : s < ε) : (Ici 0).indicator φ s = 0 := by
      refine indicator_apply_eq_zero.2 fun h' => h0 ?_ h'
      rwa [dist_zero_right, Real.norm_of_nonneg h']
    have hψ0 : Function.support ψ ⊆ Ioo 0 1 := interior_Icc (a := (0 : ℝ)) (b := 1) ▸
      interior_maximal ((subset_tsupport ψ).trans hs) hψ.continuous.isOpen_support
    have hsmooth : ContDiff ℝ ∞ ((Ici 0).indicator φ) := contDiff_iff_contDiffAt.2 fun s => by
      rcases lt_or_ge s ε with h | h
      · exact contDiffAt_const.congr_of_eventuallyEq ((eventually_lt_nhds h).mono hnear)
      · have hs0 : Ici 0 ∈ 𝓝 s := Ici_mem_nhds (hε.trans_le h)
        exact (hφ.contDiffAt hs0).congr_of_eventuallyEq
          (mem_of_superset hs0 fun t ht => indicator_of_mem ht φ)
    refine ⟨⟨(Ici 0).indicator φ, ψ, π, ⟨hsmooth, hψ⟩,
      ⟨ε / 2, half_pos hε, fun s h => hnear s (h.trans_lt (half_lt_self hε))⟩,
      fun s h => Function.notMem_support.1 fun h' => h.not_gt (hψ0 h').1,
      fun s h => ⟨(indicator_of_mem (zero_le_one.trans h) φ).trans (h1 s h),
        Function.notMem_support.1 fun h' => h.not_gt (hψ0 h').2⟩⟩,
      ⟨fun s h => indicator_of_mem h φ, rfl, rfl⟩, ?_⟩
    rintro ⟨c, b, π', hs, ⟨δ, hδ, hc⟩, hb, hfar⟩ ⟨h, rfl, rfl⟩
    obtain rfl : c = (Ici 0).indicator φ := funext fun s => by
      by_cases hs : s ∈ Ici 0
      · rw [indicator_of_mem hs, ← h hs]
      · rw [indicator_of_notMem hs, hc s ((not_le.1 hs).trans hδ).le]
    rfl

end InstantonWeb
