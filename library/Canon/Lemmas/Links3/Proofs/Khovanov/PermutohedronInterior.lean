/-
Interior points of permutohedra by their half-spaces and by their topology.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Interior
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronSpan
import Mathlib.Analysis.Convex.Intrinsic

/-!
# The interior of a permutohedron

The proofs call the coordinates in `S` of a point those of an interior point of the permutohedron
when they satisfy the inequalities of all facets strictly.  With all other coordinates set to zero,
these are the points of the interior of the official permutohedron within its affine span.

## Main results

* `Published3.Links.PermutohedronInterior.isInterior_iff`
-/

open Finset Filter
open scoped Topology

namespace Published3.Links.PermutohedronInterior

open StatementNotions StatementNotions.KhovanovFlow

variable {ι : Type*} {S : Finset ι}

/-- A point of the affine span lies in the permutohedron when it satisfies the strict inequalities
of the facets. -/
theorem mem_permutohedron_of_mem_affineSpan {x y : ι → ℝ} (hx : x ∈ permutohedron S)
    (hy : y ∈ affineSpan ℝ (permutohedron S)) (h : ∀ T ⊂ S, T.Nonempty → 0 ≤ slack y T) :
    y ∈ permutohedron S := by
  have hd : y - x ∈ tangent S := vectorSpan_permutohedron S ▸ (direction_affineSpan ℝ
    (permutohedron S)) ▸ AffineSubspace.vsub_mem_direction hy (subset_affineSpan ℝ _ hx)
  have hS : slack y S = 0 := by
    have := slack_add x (y - x) S
    rwa [add_sub_cancel, slack_self hx, hd.2, add_zero] at this
  refine mem_permutohedron_iff.2 ⟨fun i hi => ?_, hS, fun T hT => ?_⟩
  · exact (sub_eq_zero.1 (hd.1 i hi)).trans (hx.1 i hi)
  · rcases eq_or_ne T S with rfl | hTS
    · exact hS.ge
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact (slack_empty y).ge
    · exact h T (hT.ssubset_of_ne hTS) hne

/-- The coordinates in `S` of a point, and zeros elsewhere. -/
theorem indicator_mem_permutohedron {p : ι → ℝ} (h : IsPermutohedral p S) :
    (S : Set ι).indicator p ∈ permutohedron S :=
  mem_permutohedron_iff.2 ⟨fun i hi => Set.indicator_of_notMem (by simpa using hi) p,
    h.congr fun i hi => (Set.indicator_of_mem (mem_coe.2 hi) p).symm⟩

/-- **The interior of a permutohedron.**  The coordinates of `p` in `S` satisfy the strict
inequalities of the facets exactly when the point with these coordinates, and zeros elsewhere, is in
the interior of the official permutohedron within its affine span. -/
theorem isInterior_iff (p : ι → ℝ) :
    IsInterior p S ↔ (S : Set ι).indicator p ∈ intrinsicInterior ℝ (permutohedron S) := by
  have hs : ∀ q : ι → ℝ, ∀ T ⊆ S, slack ((S : Set ι).indicator q) T = slack q T := fun q T hT =>
    slack_congr fun i hi => Set.indicator_of_mem (mem_coe.2 (hT hi)) q
  constructor
  · intro h
    have hx := indicator_mem_permutohedron h.toIsPermutohedral
    refine mem_intrinsicInterior.2 ⟨⟨_, subset_affineSpan ℝ _ hx⟩, mem_interior_iff_mem_nhds.2 ?_,
      rfl⟩
    have hev : ∀ T ∈ S.powerset, ∀ᶠ y : affineSpan ℝ (permutohedron S) in
        𝓝 ⟨_, subset_affineSpan ℝ _ hx⟩, T ⊂ S → T.Nonempty → 0 < slack (y : ι → ℝ) T := by
      intro T hT
      by_cases hT' : T ⊂ S ∧ T.Nonempty
      · filter_upwards [(continuous_slack.comp continuous_subtype_val).continuousAt.eventually
          (lt_mem_nhds ((h.slack_pos T hT'.1 hT'.2).trans_eq (hs p T hT'.1.subset).symm))] with y hy
        exact fun _ _ => hy
      · exact Eventually.of_forall fun y h₁ h₂ => absurd ⟨h₁, h₂⟩ hT'
    filter_upwards [(eventually_all_finset _).2 hev] with y hy
    exact mem_permutohedron_of_mem_affineSpan hx y.2 fun T hT hne =>
      (hy T (mem_powerset.2 hT.subset) hT hne).le
  · intro h
    obtain ⟨x, hx, hxp⟩ := mem_intrinsicInterior.1 h
    have hxS : (x : ι → ℝ) ∈ permutohedron S := interior_subset (s := Subtype.val ⁻¹' _) hx
    have hp : ∀ T ⊆ S, slack (x : ι → ℝ) T = slack p T := fun T hT => hxp ▸ hs p T hT
    refine ⟨⟨(hp S subset_rfl).symm.trans (slack_self hxS), fun T hT =>
      (slack_nonneg hxS hT).trans_eq (hp T hT)⟩, fun T hT hne => ?_⟩
    -- the line from the barycentre through the point stays in the permutohedron for a while
    have hb := isInterior_barycentre S
    let c : ℝ → affineSpan ℝ (permutohedron S) := fun t =>
      ⟨_, AffineMap.lineMap_mem (1 + t) (subset_affineSpan ℝ _
        (indicator_mem_permutohedron hb.toIsPermutohedral)) x.2⟩
    have hc : Tendsto c (𝓝[>] 0) (𝓝 x) := by
      have h₀ : Continuous c := (AffineMap.lineMap_continuous.comp
        (continuous_const.add continuous_id)).subtype_mk _
      exact (h₀.tendsto' 0 x (Subtype.ext (by simp [c]))).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht₀⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1 hx)).and
      self_mem_nhdsWithin).exists
    have h₁ := slack_nonneg (S := S) ht hT.subset
    have h₂ := hb.slack_pos T hT hne
    rw [slack_lineMap, hs _ T hT.subset, hp T hT.subset, AffineMap.lineMap_apply_ring] at h₁
    have ht₀' : (0 : ℝ) < t := ht₀
    nlinarith

end Published3.Links.PermutohedronInterior
