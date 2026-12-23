/-
The complement of a set of codimension at least two in a manifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Segment
import Canon.Lemmas.Topology.Grid.SideFunction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The complement of a slight set

Slight sets do not separate a manifold, and the complement is dense.  Whether a closed set is slight
can be seen near each of its points, in any coordinates.

## Main results

* `FurtherProofs.Orbifold.IsSlight.of_forall`: slight sets are recognised locally.
* `FurtherProofs.Orbifold.IsSlight.dense_compl`: the complement is dense.
* `FurtherProofs.Orbifold.IsSlight.isPreconnected_diff`: slight sets do not separate.
-/

open Set Module Metric
open scoped Manifold Topology

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- **Codimension two is recognised locally**: near each point the set lies in the image of a set of
codimension two. -/
theorem dimH_image_add_two_le [IsManifold I 1 M] (hE : 2 ≤ finrank ℝ E)
    (h : ∀ x ∈ S, ∃ W ∈ 𝓝 x, ∃ (O D : Set E) (g : E → M), IsOpen O ∧ D ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, E) I 1 g O ∧ W ∩ S ⊆ g '' D ∧ dimH D + 2 ≤ finrank ℝ E) (x : M) :
    dimH (extChartAt I x '' ((extChartAt I x).source ∩ S)) + 2 ≤ finrank ℝ E := by
  have h2 {d : ENNReal} : d + 2 ≤ finrank ℝ E ↔ d ≤ (finrank ℝ E - 2 : ℕ) := by
    rw [ENNReal.natCast_sub, Nat.cast_ofNat]
    exact (ENNReal.le_sub_iff_add_le_right (by simp) (by exact_mod_cast hE)).symm
  rw [h2]
  by_contra! hd
  obtain ⟨_, ⟨y, ⟨hyx, hyS⟩, rfl⟩, hy⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hd
  obtain ⟨W, hW, O, D, g, hO, hDO, hg, hWD, hD⟩ := h y hyS
  have hO' : IsOpen (O ∩ g ⁻¹' (extChartAt I x).source) :=
    hg.continuousOn.isOpen_inter_preimage hO (isOpen_extChartAt_source x)
  have hg' : ContDiffOn ℝ 1 (extChartAt I x ∘ g) (O ∩ g ⁻¹' (extChartAt I x).source) :=
    (contMDiffOn_extChartAt.comp (hg.mono inter_subset_left) fun z hz => by
      simpa only [extChartAt_source, mem_preimage] using hz.2).contDiffOn
  refine ((hy _ (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (extChartAt_preimage_mem_nhds' hyx hW)))).trans_le ((dimH_mono ?_).trans
      ((dimH_image_le_of_locally_lipschitzOn (f := extChartAt I x ∘ g)
        (s := D ∩ g ⁻¹' (extChartAt I x).source) fun z hz => ?_).trans
          ((dimH_mono inter_subset_left).trans (h2.1 hD))))).false
  · rintro _ ⟨⟨z, ⟨hzx, hzS⟩, rfl⟩, hz⟩
    obtain ⟨e, he, rfl⟩ := hWD ⟨by rwa [mem_preimage, (extChartAt I x).left_inv hzx] at hz, hzS⟩
    exact ⟨e, ⟨he, hzx⟩, rfl⟩
  · obtain ⟨C, t, ht, hC⟩ := (hg'.contDiffAt (hO'.mem_nhds ⟨hDO hz.1, hz.2⟩)).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩

/-- **Slight sets are recognised locally.** -/
theorem IsSlight.of_forall [IsManifold I 1 M] (hS : IsClosed S) (hE : 2 ≤ finrank ℝ E)
    (h : ∀ x ∈ S, ∃ W ∈ 𝓝 x, ∃ (O D : Set E) (g : E → M), IsOpen O ∧ D ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, E) I 1 g O ∧ W ∩ S ⊆ g '' D ∧ dimH D + 2 ≤ finrank ℝ E) :
    IsSlight I S :=
  ⟨hS, dimH_image_add_two_le hE h⟩

omit [FiniteDimensional ℝ E] in
/-- The image of a slight set in a chart. -/
private theorem IsSlight.mem_image_iff {x : M} {y : E} (hy : y ∈ (extChartAt I x).target) :
    y ∈ extChartAt I x '' ((extChartAt I x).source ∩ S) ↔ (extChartAt I x).symm y ∈ S := by
  refine ⟨?_, fun h => ⟨_, ⟨(extChartAt I x).map_target hy, h⟩, (extChartAt I x).right_inv hy⟩⟩
  rintro ⟨z, ⟨hzx, hz⟩, rfl⟩
  rwa [(extChartAt I x).left_inv hzx]

variable [I.Boundaryless]

/-- The complement of a slight set is dense. -/
theorem IsSlight.dense_compl (hS : IsSlight I S) : Dense Sᶜ := by
  refine fun x => mem_closure_iff_nhds.2 fun U hU => ?_
  have h1 := hS.dimH_add_two_le x
  have h2 : dimH (extChartAt I x '' ((extChartAt I x).source ∩ S)) < finrank ℝ E :=
    (ENNReal.lt_add_right (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (le_self_add.trans h1))
      two_ne_zero).trans_le h1
  obtain ⟨y, hyS, hy⟩ := (dense_compl_of_dimH_lt_finrank h2).inter_nhds_nonempty
    (Filter.inter_mem (extChartAt_target_mem_nhds (I := I) x)
      (extChartAt_preimage_mem_nhds (I := I) hU))
  exact ⟨_, hy.2, fun h => hyS ((mem_image_iff hy.1).2 h)⟩

/-- **Slight sets do not separate** connected open sets. -/
theorem IsSlight.isPreconnected_diff (hS : IsSlight I S) {O : Set M} (hO : IsOpen O)
    (hO' : IsPreconnected O) : IsPreconnected (O \ S) := by
  refine hO'.sdiff_of_forall_exists_nhds fun x hx U hU => ?_
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (extChartAt_target_mem_nhds (I := I) x)
      (extChartAt_preimage_mem_nhds (I := I) (Filter.inter_mem hU (hO.mem_nhds hx.1))))
  set B := ball (extChartAt I x x) r
  have hW : IsOpen ((extChartAt I x).symm '' B) := by
    rw [(extChartAt I x).symm_image_eq_source_inter_preimage fun y hy => (hB hy).1]
    exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball
  have hWO : (extChartAt I x).symm '' B ∩ O = (extChartAt I x).symm '' B :=
    inter_eq_left.2 (image_subset_iff.2 fun y hy => (hB hy).2.2)
  have hx' : (extChartAt I x).symm '' B ∈ 𝓝 x :=
    hW.mem_nhds ⟨_, mem_ball_self hr, extChartAt_to_inv x⟩
  refine ⟨_, hx', image_subset_iff.2 fun y hy => (hB hy).2.1, ?_, ?_⟩ <;> rw [hWO]
  · rw [← image_sdiff_preimage]
    refine IsPreconnected.image (isPreconnected_of_forall_pair fun p hp q hq => ?_) _
      ((continuousOn_extChartAt_symm x).mono fun y hy => (hB hy.1).1)
    have hm : midpoint ℝ p q ∈ B := (convex_ball _ _).midpoint_mem hp.1 hq.1
    obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 isOpen_ball _ hm
    have h1 {y : E} (hy : y ∈ B) := IsSlight.mem_image_iff (S := S) (hB hy).1
    obtain ⟨z, hz, hpz, hzq⟩ := exists_segment_subset_compl (hS.dimH_add_two_le x)
      (fun h => hp.2 ((h1 hp.1).1 h)) (fun h => hq.2 ((h1 hq.1).1 h)) hε
    have h2 {a b : E} (ha : a ∈ B) (hb : b ∈ B)
        (h : segment ℝ a b ⊆ (extChartAt I x '' ((extChartAt I x).source ∩ S))ᶜ) :
        segment ℝ a b ⊆ B \ (extChartAt I x).symm ⁻¹' S := fun y hy =>
      have hyB := (convex_ball _ _).segment_subset ha hb hy
      ⟨hyB, fun h' => h hy ((h1 hyB).2 h')⟩
    exact ⟨segment ℝ p z ∪ segment ℝ z q, union_subset (h2 hp.1 (hεB hz) hpz)
      (h2 (hεB hz) hq.1 hzq), .inl (left_mem_segment ℝ p z), .inr (right_mem_segment ℝ z q),
      (convex_segment p z).isPreconnected.union z (right_mem_segment ℝ p z)
        (left_mem_segment ℝ z q) (convex_segment z q).isPreconnected⟩
  · exact hS.dense_compl.inter_open_nonempty _ hW ⟨x, mem_of_mem_nhds hx'⟩

end FurtherProofs.Orbifold
