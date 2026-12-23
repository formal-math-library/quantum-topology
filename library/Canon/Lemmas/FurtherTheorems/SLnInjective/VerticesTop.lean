/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.VerticesRelation

/-!
# The ends of nested cups

## Main results

* `FurtherTheorems.SLnInjective.bounds_of_mem_cupPicture`: the region of nested cups under a braid.
* `FurtherTheorems.SLnInjective.mem_image_cupPicture_iff`: near the top, nested cups under a braid are
  the edges of two neighbouring vertices.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {b : Bool} {σ : Equiv.Perm (Fin n)}

/-- The nested cups are inside the tube. -/
theorem bounds_of_mem_cupPicture {x : TangentPair (𝓡 3) Space} (hx : x ∈ cupPicture n b σ) :
    3 / 8 ≤ x.1 0 ∧ |x.1 1| ≤ 5 / 4 ∧ |x.1 2| ≤ 1 / 4 := by
  obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := abs_le_one_of_mem_braid hz
  set t : ℝ := z.1 0 + 4 * dirSign b
  have h3 : |dirSign b * z.1 1| ≤ 1 := by rwa [abs_mul, abs_dirSign, one_mul]
  have h4 := abs_tubeSide_le_one t
  refine ⟨?_, ?_, ?_⟩
  · show 3 / 8 ≤ 1 / 2 + (t * tubeSide t - (1 + dirSign b * z.1 1 / 4) * (1 - tubeSide t ^ 2)) / 16
    have h5 := mul_tubeSide_nonneg t
    have h6 := (sq_le_one_iff_abs_le_one _).2 h4
    nlinarith [sq_nonneg (tubeSide t), (abs_le.1 h3).2]
  · show |(dirSign b + z.1 1 / 4) * tubeSide t| ≤ 5 / 4
    rw [abs_mul]
    have h5 := abs_add_le (dirSign b) (z.1 1 / 4)
    rw [abs_dirSign, abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)] at h5
    nlinarith [abs_nonneg (tubeSide t), abs_nonneg (dirSign b + z.1 1 / 4)]
  · show |z.1 2 / 4| ≤ 1 / 4
    rw [abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)]
    linarith

/-- **Nested cups near the top.**  Above the height `17/16` the nested cups under any braid are the
edges of two neighbouring vertices. -/
theorem mem_image_cupPicture_iff (c : ℝ) {y : TangentPair (𝓡 3) Space} (hy : 17 / 16 < y.1 0) :
    y ∈ tangentPairMap (J' := 𝓡 3) (fun q => q + !₂[1 / 8, c, 0]) '' cupPicture n b σ ↔
      y ∈ oriented b (upFan n (c + 1)) ∪ oriented (!b) (upFan n (c - 1)) := by
  obtain ⟨g, hg, hg', -, hgb, hgτ⟩ := exists_translation (a := 3 / 64) (b := 1) (t₀ := 1 / 16)
    (t₁ := 1 / 8) (τ := 19 / 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  -- the change of coordinates is the identity near `y`
  have h1 : ∀ x : TangentPair (𝓡 3) Space, 1 < x.1 0 →
      tangentPairMap (J' := 𝓡 3) (stretch g) x = x := fun x hx => by
    have h2 : stretch g =ᶠ[𝓝 x.1] id := by
      have h3 := (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.continuousAt (x := x.1)
      filter_upwards [h3.eventually (lt_mem_nhds hx)] with q hq
      ext i
      fin_cases i
      exacts [hgb _ hq.le, rfl, rfl]
    have h3 : mfderiv (𝓡 3) (𝓡 3) (stretch g) x.1 = ContinuousLinearMap.id ℝ Space := by
      rw [mfderiv_eq_fderiv, h2.fderiv_eq, fderiv_id]
    exact tangentPair_ext h2.eq_of_nhds (congrArg (fun L : Space →L[ℝ] Space => L x.2.1) h3)
      (congrArg (fun L : Space →L[ℝ] Space => L x.2.2) h3)
  have h2 : y ∈ oriented b (upFan n (c + 1)) ∪ oriented (!b) (upFan n (c - 1)) ↔
      y ∈ tangentPairMap (J' := 𝓡 3) (stretch g) ''
        (oriented b (upFan n (c + 1)) ∪ oriented (!b) (upFan n (c - 1))) := by
    refine ⟨fun h => ⟨y, h, h1 y (by linarith)⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    rw [h1 x]
    · exact hx
    · by_contra! h
      have h3 : g (x.1 0) ≤ g 1 := (strictMono_of_deriv_pos hg').monotone h
      rw [hgb 1 le_rfl] at h3
      have h4 : 17 / 16 < g (x.1 0) := hy
      linarith
  have h3 : tangentPairMap (J' := 𝓡 3) (fun q => q + !₂[1 / 8, c, 0]) '' cupPicture n b σ =
      tangentPairMap (J' := 𝓡 3) (fun q => tubeMap b q + !₂[1 / 8, c, 0]) ''
        (tangentPairMap (J' := 𝓡 3) (stretch fun t => t + 4 * dirSign b) '' braid σ) := by
    rw [cupPicture, ← image_comp]
    exact image_congr fun x _ => (tangentPairMap_comp_apply
      ((contDiff_id.add contDiff_const).contMDiff.mdifferentiable one_ne_zero _)
      ((contDiff_tubeMap b).contMDiff.mdifferentiable (by simp) _)).symm
  rw [h2, ← tangentPairMap_tube_sinkSource hg hg' hgb hgτ, h3]
  -- points of the tube above the height `17 / 16`
  have key : ∀ {X Y : Set (TangentPair (𝓡 3) Space)}, (∀ z ∈ X, |z.1 1| ≤ 1) →
      (∀ z : TangentPair (𝓡 3) Space, 7 < |z.1 0| → z ∈ X → z ∈ Y) →
      y ∈ tangentPairMap (J' := 𝓡 3) (fun q => tubeMap b q + !₂[1 / 8, c, 0]) '' X →
        y ∈ tangentPairMap (J' := 𝓡 3) (fun q => tubeMap b q + !₂[1 / 8, c, 0]) '' Y := by
    rintro X Y hX hXY ⟨z, hz, rfl⟩
    refine mem_image_of_mem _ (hXY z ?_ hz)
    have h4 : 17 / 16 < 1 / 2 + (z.1 0 * tubeSide (z.1 0) - (1 + dirSign b * z.1 1 / 4) *
      (1 - tubeSide (z.1 0) ^ 2)) / 16 + 1 / 8 := hy
    have h5 := abs_tubeSide_le_one (z.1 0)
    have h6 : z.1 0 * tubeSide (z.1 0) ≤ |z.1 0| := (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h5)
    have h7 : |dirSign b * z.1 1| ≤ 1 := by
      rw [abs_mul, abs_dirSign, one_mul]
      exact hX z hz
    have h8 := mul_nonneg (show 0 ≤ 1 + dirSign b * z.1 1 / 4 by linarith [(abs_le.1 h7).1])
      (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 h5))
    linarith
  have h4 : ∀ z : TangentPair (𝓡 3) Space, 7 < |z.1 0| →
      (z ∈ tangentPairMap (J' := 𝓡 3) (stretch fun t => t + 4 * dirSign b) '' braid σ ↔
        z ∈ sinkSource n) := fun z hz => by
    rw [mem_image_translation_iff (fun x => mem_braid_iff), mem_sinkSource_iff (by linarith)]
    have h5 := abs_sub_abs_le_abs_sub (z.1 0) (4 * dirSign b)
    rw [abs_mul, abs_dirSign, abs_of_pos (four_pos : (0 : ℝ) < 4)] at h5
    linarith
  refine ⟨key ?_ fun z hz => (h4 z hz).1, key (fun z hz => (abs_le_one_of_mem_sinkSource hz).1)
    fun z hz => (h4 z hz).2⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (abs_le_one_of_mem_braid hz).1

end FurtherTheorems.SLnInjective
