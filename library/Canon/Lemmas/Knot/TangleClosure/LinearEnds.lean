/-
A family of arcs parametrised proportionally to the height near its ends.
-/
import Canon.Lemmas.Knot.TangleClosure.FromIsotopy
import Canon.Lemmas.Knot.TangleClosure.Interval

/-!
# Linear heights at the ends

## Main results

* `Knot.ArcFamily.HasLinearEnds`: the height of every arc at time `0` is linear near its ends.
* `Knot.ArcFamily.exists_hasLinearEnds`: every family has such parameters.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Knot

namespace ArcFamily

variable {n : ℕ} (α : ArcFamily n)

/-- At time `0` all arcs have the height `k s` for `s ≤ η` and `1 - k (1 - s)` for `1 - η ≤ s`. -/
structure HasLinearEnds (k η : ℝ) : Prop where
  slope_pos : 0 < k
  zone_pos : 0 < η
  zone_le : η ≤ 1 / 4
  bottom : ∀ i, ∀ s ∈ Icc (0 : ℝ) η, (α.arc 0 i s).2 = k * s
  top : ∀ i, ∀ s ∈ Icc (1 - η) 1, (α.arc 0 i s).2 = 1 - k * (1 - s)

/-- The height along an arc is smooth. -/
theorem contDiffOn_height (u : ℝ) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun s => (α.arc u i s).2) (Icc 0 1) :=
  contDiff_snd.comp_contDiffOn (α.isArcMotion.contDiffOn_arc u i)

/-- The slope of the height is positive at the bottom. -/
theorem height_deriv_zero_pos (u : ℝ) (i : Fin n) :
    0 < (derivWithin (α.arc u i) (Icc 0 1) 0).2 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rw [← α.derivWithin_height u i h0]
  refine lt_of_le_of_ne ?_ fun h => α.isArcMotion.zero_transverse u i
    ((α.derivWithin_height u i h0).symm.trans h.symm)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (α.arc u i s).2 := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact (α.height_zero u i).ge
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · exact (α.height_one u i).symm ▸ zero_le_one
    exact (α.isArcMotion.mem_openCylinder u i s ⟨hs0, hs1⟩).2.1.le
  have hd := ((α.contDiffOn_height u i).differentiableOn (by simp) 0 h0).hasDerivWithinAt
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' left_notMem_Ioo).1
    (hd.mono Ioo_subset_Icc_self)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field, α.height_zero, sub_zero, sub_zero]
  exact div_nonneg (hmem s (Ioo_subset_Icc_self hs)) hs.1.le

/-- The slope of the height is positive at the top. -/
theorem height_deriv_one_pos (u : ℝ) (i : Fin n) :
    0 < (derivWithin (α.arc u i) (Icc 0 1) 1).2 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [← α.derivWithin_height u i h1]
  refine lt_of_le_of_ne ?_ fun h => α.isArcMotion.one_transverse u i
    ((α.derivWithin_height u i h1).symm.trans h.symm)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (α.arc u i s).2 ≤ 1 := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact (α.height_zero u i).trans_le zero_le_one
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · exact (α.height_one u i).le
    exact (α.isArcMotion.mem_openCylinder u i s ⟨hs0, hs1⟩).2.2.le
  have hd := ((α.contDiffOn_height u i).differentiableOn (by simp) 1 h1).hasDerivWithinAt
  have : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ioo_neBot zero_lt_one
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' right_notMem_Ioo).1
    (hd.mono Ioo_subset_Icc_self)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field, α.height_one]
  exact div_nonneg_of_nonpos (by linarith [hmem s (Ioo_subset_Icc_self hs)]) (by linarith [hs.2])

/-- **Every family has parameters with linear heights at the ends at time `0`.** -/
theorem exists_hasLinearEnds :
    ∃ (β : ArcFamily n) (k η : ℝ), β.HasLinearEnds k η ∧ (∀ u, β.carrier u = α.carrier u) ∧
      ((∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (derivWithin (α.arc 1 i) (Icc 0 1) t).2) →
        ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (derivWithin (β.arc 1 i) (Icc 0 1) t).2) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  choose K₀ hK₀ hex using fun i => exists_height_reparam (α.contDiffOn_height 0 i)
    (α.height_zero 0 i) (α.height_one 0 i)
    (by rw [α.derivWithin_height 0 i h0]; exact α.height_deriv_zero_pos 0 i)
    (by rw [α.derivWithin_height 0 i h1]; exact α.height_deriv_one_pos 0 i)
  set K := (∑ i, K₀ i) + 1 with hK
  have hKge : ∀ i, K₀ i ≤ K := fun i =>
    (Finset.single_le_sum (fun j _ => (hK₀ j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  choose φ hφ hφm hφ0 hφ1 hφd hφs η hη hη4 hbot htop using fun i => hex i K (hKge i)
  obtain ⟨η₀, hη₀, hη₀le⟩ : ∃ e : ℝ, (0 < e ∧ e ≤ 1 / 4) ∧ ∀ i, e ≤ η i := by
    have hev : ∀ᶠ e : ℝ in 𝓝[>] 0, (0 < e ∧ e ≤ 1 / 4) ∧ ∀ i, e ≤ η i :=
      ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
        (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by norm_num)))).and
        (eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds
          (eventually_le_nhds (hη i)))
    exact hev.exists
  have hmono : ∀ i, StrictMonoOn (φ i) (Icc 0 1) := fun i =>
    strictMonoOn_of_derivWithin_pos_Icc ((hφ i).differentiableOn (by simp)) (hφd i)
  have hm := α.isArcMotion.reparam (π := id) Function.injective_id hφ hφm
    (fun i => (hmono i).injOn) (fun i t ht => (hφd i t ht).ne') fun i => Or.inl ⟨hφ0 i, hφ1 i⟩
  refine ⟨⟨_, hm, fun u i => by simp [hφ0, α.height_zero], fun u i => by simp [hφ1, α.height_one]⟩,
    K, η₀, ⟨add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hK₀ i).le) zero_lt_one, hη₀.1, hη₀.2, fun i s hs => hbot i s ⟨hs.1, hs.2.trans (hη₀le i)⟩,
      fun i s hs => htop i s ⟨le_trans (by linarith [hη₀le i]) hs.1, hs.2⟩⟩, fun u => ?_,
    fun hpos i t ht => ?_⟩
  · refine iUnion_congr fun i => ?_
    show (fun s => α.arc u i (φ i s)) '' Icc (0 : ℝ) 1 = _
    rw [← image_image (g := α.arc u i), (hφs i).image_eq_of_mapsTo (hφm i)]
  · show 0 < (derivWithin (fun s => α.arc 1 i (φ i s)) (Icc 0 1) t).2
    have hc := (((α.isArcMotion.contDiffOn_arc 1 i).differentiableOn (by simp) _
      (hφm i ht)).hasDerivWithinAt.scomp t
        ((hφ i).differentiableOn (by simp) t ht).hasDerivWithinAt (hφm i)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [Function.comp_def] at hc
    rw [hc, Prod.smul_snd]
    exact smul_pos (hφd i t ht) (hpos i _ (hφm i ht))

end ArcFamily

end Knot
