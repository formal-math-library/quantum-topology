/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.HomotopyInvariance.Scaling
import Canon.Lemmas.KTheory.SmoothMaps.Bundles
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Small neighbourhoods of the zero section

## Main results

* `KTheory.EquivariantVectorBundle.exists_norm`: an invariant norm on the vectors of a bundle.
* `KTheory.EquivariantVectorBundle.exists_shrinking`: every neighbourhood of the zero section
  contains a copy of the total space.
-/

noncomputable section

open Bundle Module Set Topology Filter

namespace KTheory

/-- **Shrinking.**  A space with a multiplication by real numbers and a norm is homeomorphic to the
open set of its elements of norm less than `δ`. -/
theorem isOpenEmbedding_shrink {T : Type*} [TopologicalSpace T] {σ : ℝ → T → T}
    (hσ : Continuous fun q : ℝ × T => σ q.1 q.2) (h1 : ∀ v, σ 1 v = v)
    (hm : ∀ s t v, σ s (σ t v) = σ (s * t) v) {ν : T → ℝ} (hν : Continuous ν) (h0 : ∀ v, 0 ≤ ν v)
    (hs : ∀ s v, ν (σ s v) = |s| * ν v) {δ : ℝ} (hδ : 0 < δ) :
    IsOpenEmbedding (fun v => σ (δ / (1 + ν v)) v) ∧ ∀ v, ν (σ (δ / (1 + ν v)) v) < δ := by
  have hp (v) : 0 < 1 + ν v := add_pos_of_pos_of_nonneg one_pos (h0 v)
  have hr (v) : ν (σ (δ / (1 + ν v)) v) = δ - δ / (1 + ν v) := by
    rw [hs, abs_of_pos (div_pos hδ (hp v))]
    field_simp [(hp v).ne']
    ring
  have hlt (v) : ν (σ (δ / (1 + ν v)) v) < δ := by
    rw [hr]
    exact sub_lt_self δ (div_pos hδ (hp v))
  have hi (v) (hv : ν v < δ) : ν (σ (1 / (δ - ν v)) v) = δ / (δ - ν v) - 1 := by
    have := (sub_pos.2 hv).ne'
    rw [hs, abs_of_pos (div_pos one_pos (sub_pos.2 hv))]
    field_simp
    ring
  have hd : Continuous fun v => δ - ν v := continuous_const.sub hν
  have hc : ContinuousOn (fun v => (1 / (δ - ν v), v)) {v | ν v < δ} :=
    ContinuousOn.prodMk (ContinuousOn.div continuousOn_const hd.continuousOn
      fun v hv => (sub_pos.2 hv).ne') continuousOn_id
  refine ⟨OpenPartialHomeomorph.isOpenEmbedding
    { toFun := fun v => σ (δ / (1 + ν v)) v
      invFun := fun v => σ (1 / (δ - ν v)) v
      source := univ
      target := {v | ν v < δ}
      map_source' := fun v _ => hlt v
      map_target' := fun _ _ => trivial
      left_inv' := fun v _ => ?_
      right_inv' := fun v hv => ?_
      open_source := isOpen_univ
      open_target := isOpen_lt hν continuous_const
      continuousOn_toFun := (hσ.comp (((continuous_const.div (continuous_const.add hν)
        fun v => (hp v).ne')).prodMk continuous_id)).continuousOn
      continuousOn_invFun := hσ.comp_continuousOn hc } rfl, hlt⟩
  · have := (hp v).ne'
    rw [hr, hm, sub_sub_cancel]
    convert h1 v
    field_simp
  · replace hv : ν v < δ := hv
    have := (sub_pos.2 hv).ne'
    rw [hi v hv, hm, add_sub_cancel]
    convert h1 v
    field_simp

namespace EquivariantVectorBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (E : EquivariantVectorBundle G X)

/-- Near each point there is a norm of the vectors. -/
theorem exists_norm_near [T2Space X] [CompactSpace X] (x : X) :
    ∃ (ν : E.Total → ℝ) (K : Set X), Continuous ν ∧ (∀ v, 0 ≤ ν v) ∧
      (∀ s v, ν (E.scale s v) = |s| * ν v) ∧ K ∈ 𝓝 x ∧ IsCompact {v : E.Total | v.1 ∈ K ∧ ν v ≤ 1} ∧
        ∀ v : E.Total, v.1 ∈ K → ν v = 0 → v = E.zeroAt v.1 := by
  obtain ⟨n, c, hx⟩ := E.exists_coordinates x
  obtain ⟨K, hK, hxK, hKc⟩ := exists_compact_subset c.isOpen_baseSet hx
  obtain ⟨χ, h1, h2, h3⟩ := exists_tsupport_one_of_isOpen_isClosed c.isOpen_baseSet
    isClosed_closure.isCompact hK.isClosed hKc
  refine ⟨fun v => χ v.1 * ‖c.coord v.1 v.2‖, K, ?_, fun v => mul_nonneg (h3 v.1).1 (norm_nonneg _),
    fun s v => ?_, mem_interior_iff_mem_nhds.1 hxK, ?_, fun v hv h => ?_⟩
  · refine continuous_iff_continuousAt.2 fun v => ?_
    by_cases hv : v.1 ∈ c.baseSet
    · exact (χ.continuous.comp E.continuous_proj).continuousAt.mul
        (c.continuousOn_coord.continuousAt
        ((c.isOpen_baseSet.preimage E.continuous_proj).mem_nhds hv)).norm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage E.continuous_proj).mem_nhds
        (x := v) fun h => hv (h1 h)] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  · change χ v.1 * ‖c.coord v.1 (s • v.2)‖ = _
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    ring
  · have h4 : {v : E.Total | v.1 ∈ K ∧ χ v.1 * ‖c.coord v.1 v.2‖ ≤ 1} =
        (fun q : X × (Fin n → ℝ) => (⟨q.1, c.vec q.1 q.2⟩ : E.Total)) ''
          (K ×ˢ Metric.closedBall 0 1) := by
      ext v
      constructor
      · rintro ⟨hv, h⟩
        rw [h2 hv, Pi.one_apply, one_mul] at h
        exact ⟨(v.1, c.coord v.1 v.2), ⟨hv, mem_closedBall_zero_iff.2 h⟩,
          congrArg (TotalSpace.mk v.1) (c.vec_coord v.1 (hKc hv) v.2)⟩
      · rintro ⟨q, hq, rfl⟩
        refine ⟨hq.1, ?_⟩
        change χ q.1 * ‖c.coord q.1 (c.vec q.1 q.2)‖ ≤ 1
        rw [h2 hq.1, Pi.one_apply, one_mul, c.coord_vec q.1 (hKc hq.1)]
        exact mem_closedBall_zero_iff.1 hq.2
    rw [h4]
    exact (hK.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (c.continuousOn_vec.mono (prod_mono hKc (subset_univ _)))
  · change χ v.1 * ‖c.coord v.1 v.2‖ = 0 at h
    rw [h2 hv, Pi.one_apply, one_mul, norm_eq_zero] at h
    have h4 := c.vec_coord v.1 (hKc hv) v.2
    rw [h, map_zero] at h4
    exact congrArg (TotalSpace.mk v.1) h4.symm

/-- **Norms of the vectors.**  A vector bundle over a compact space has an invariant norm, and the
vectors of norm at most one form a compact set. -/
theorem exists_norm [T2Space X] [CompactSpace X] [CompactSpace G] :
    ∃ ν : E.Total → ℝ, Continuous ν ∧ (∀ v, 0 ≤ ν v) ∧ (∀ s v, ν (E.scale s v) = |s| * ν v) ∧
      (∀ (g : G) v, ν (g • v) = ν v) ∧ IsCompact {v | ν v ≤ 1} ∧
        ∀ v, ν v = 0 → v = E.zeroAt v.1 := by
  choose ν K h1 h2 h3 h4 h5 h6 using E.exists_norm_near
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K fun x _ => h4 x
  let μ : C(E.Total, ℝ) := ⟨fun v => ∑ x ∈ t, ν x v, continuous_finsetSum _ fun x _ => h1 x⟩
  have hμ (x) (hx : x ∈ t) (v) : ν x v ≤ μ v :=
    Finset.single_le_sum (f := fun x => ν x v) (fun y _ => h2 y v) hx
  have hμ0 (v) : 0 ≤ μ v := Finset.sum_nonneg fun x _ => h2 x v
  let A : C(E.Total × G, ℝ) := μ.comp ⟨fun q => q.2 • q.1, continuous_snd.smul continuous_fst⟩
  have hA (v) : μ v ≤ ‖A.curry v‖ := by
    have := (A.curry v).norm_coe_le_norm 1
    change ‖μ ((1 : G) • v)‖ ≤ _ at this
    rwa [one_smul, Real.norm_of_nonneg (hμ0 v)] at this
  have hle (g : G) (v) : ‖A.curry (g • v)‖ ≤ ‖A.curry v‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun h => ?_
    have := (A.curry v).norm_coe_le_norm (h * g)
    change ‖μ (h • g • v)‖ ≤ _
    rwa [← mul_smul]
  have hx (v : E.Total) : ∃ x ∈ t, v.1 ∈ K x := by simpa using ht (mem_univ v.1)
  refine ⟨fun v => ‖A.curry v‖, A.curry.continuous.norm, fun v => norm_nonneg _, fun s v => ?_,
    fun g v => (hle g v).antisymm ?_, ?_, fun v hv => ?_⟩
  · have : A.curry (E.scale s v) = |s| • A.curry v := by
      ext g
      change ∑ x ∈ t, ν x (g • E.scale s v) = |s| * ∑ x ∈ t, ν x (g • v)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [E.smul_scale, h3]
    exact (congrArg norm this).trans ((norm_smul _ _).trans
      (congrArg (· * _) ((Real.norm_eq_abs _).trans (abs_abs s))))
  · have := hle g⁻¹ (g • v)
    rwa [inv_smul_smul] at this
  · refine (t.isCompact_biUnion fun x _ => h5 x).of_isClosed_subset
      (isClosed_le A.curry.continuous.norm continuous_const) fun v hv => ?_
    obtain ⟨x, hxt, hx⟩ := hx v
    exact mem_iUnion₂.2 ⟨x, hxt, hx, (hμ x hxt v).trans ((hA v).trans hv)⟩
  · obtain ⟨x, hxt, hx⟩ := hx v
    exact h6 x v hx (le_antisymm ((hμ x hxt v).trans ((hA v).trans hv.le)) (h2 x v))

/-- **The total space is a neighbourhood of the zero section**: every neighbourhood contains an open
one that is isomorphic to the total space. -/
theorem exists_shrinking [T2Space X] [CompactSpace X] [CompactSpace G] {a : ℕ}
    {O : Set (Suspended G E.Total a)} (hO : IsOpen O) (h0 : ∀ x, (E.zeroAt x, .mk 0) ∈ O) :
    ∃ r : EquivariantMap G (Suspended G E.Total a) (Suspended G E.Total a),
      IsOpenEmbedding r.1 ∧ (∀ v, r.1 v ∈ O) ∧
        ∀ x, r.1 (E.zeroAt x, .mk 0) = (E.zeroAt x, .mk 0) := by
  obtain ⟨ν, h1, h2, h3, h4, h5, h6⟩ := E.exists_norm
  let σ (s : ℝ) (v : Suspended G E.Total a) : Suspended G E.Total a :=
    (E.scale s v.1, .mk (s • v.2.out))
  let μ (v : Suspended G E.Total a) : ℝ := ν v.1 + ‖v.2.out‖
  have hn : Continuous fun v : Suspended G E.Total a => v.2.out := continuous_snd
  have hμ : Continuous μ := (h1.comp continuous_fst).add hn.norm
  have hμ0 (v) : 0 ≤ μ v := add_nonneg (h2 v.1) (norm_nonneg _)
  have hσ : Continuous fun q : ℝ × Suspended G E.Total a => σ q.1 q.2 := by
    have h7 : Continuous fun q : ℝ × Suspended G E.Total a => q.1 • q.2.2.out :=
      continuous_fst.smul (hn.comp continuous_snd)
    exact (E.continuous_scale.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk h7
  have hs (s) (v) : μ (σ s v) = |s| * μ v := by
    change ν (E.scale s v.1) + ‖s • v.2.out‖ = _
    rw [h3, norm_smul, Real.norm_eq_abs, ← mul_add]
  obtain ⟨δ, hδ, h⟩ : ∃ δ > 0, ∀ v, μ v < δ → v ∈ O := by
    have hK : IsCompact ({v | μ v ≤ 1} ∩ Oᶜ) := by
      refine (h5.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin a)) 1)).of_isClosed_subset
        ((isClosed_le hμ continuous_const).inter hO.isClosed_compl) fun v hv => ?_
      exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hv.1,
        mem_closedBall_zero_iff.2 ((le_add_of_nonneg_left (h2 v.1)).trans hv.1)⟩
    rcases ({v | μ v ≤ 1} ∩ Oᶜ).eq_empty_or_nonempty with he | he
    · exact ⟨1, one_pos, fun v hv => by_contra fun h => (he ▸ ⟨hv.le, h⟩ : v ∈ (∅ : Set _))⟩
    · obtain ⟨w, hw, hm⟩ := hK.exists_isMinOn he hμ.continuousOn
      refine ⟨μ w, (hμ0 w).lt_of_ne fun h => hw.2 ?_, fun v hv => by_contra fun h =>
        hv.not_ge (hm ⟨hv.le.trans hw.1, h⟩)⟩
      have h7 := (add_eq_zero_iff_of_nonneg (h2 w.1) (norm_nonneg _)).1 h.symm
      have h8 : w = (E.zeroAt w.1.1, .mk 0) := Prod.ext (h6 w.1 h7.1) (norm_eq_zero.1 h7.2)
      exact h8 ▸ h0 w.1.1
  obtain ⟨h7, h8⟩ := isOpenEmbedding_shrink hσ (fun v => Prod.ext (E.scale_one v.1) (one_smul ℝ _))
    (fun s t v => Prod.ext (congrArg (TotalSpace.mk _) (smul_smul s t _)) (smul_smul s t _)) hμ hμ0
    hs hδ
  refine ⟨⟨⟨_, h7.continuous⟩, fun g v => ?_⟩, h7, fun v => h _ (h8 v), fun x => ?_⟩
  · have h9 : μ (g • v) = μ v := congrArg (· + _) (h4 g v.1)
    change σ (δ / (1 + μ (g • v))) (g • v) = g • σ (δ / (1 + μ v)) v
    rw [h9]
    exact Prod.ext (E.smul_scale g _ v.1).symm rfl
  · exact Prod.ext (congrArg (TotalSpace.mk x) (smul_zero _)) (smul_zero (_ : ℝ))

end EquivariantVectorBundle

end KTheory
