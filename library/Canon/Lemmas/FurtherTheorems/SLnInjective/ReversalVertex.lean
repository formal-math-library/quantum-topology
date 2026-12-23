/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BallReplace
import Canon.Lemmas.FurtherTheorems.SLnInjective.PluggedReplace
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.SLnSkein.SinkSourceWebs

/-!
# A sink next to a source in the place of two parallel strands

## Main results

* `FurtherTheorems.SLnInjective.exists_sinkSource_two`: for `n = 2` two parallel strands in a ball may
  be replaced by a sink next to a source.
-/

open Set Filter Skein Skein.WebPicture Real
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The coordinates of the thickened plane are a chart. -/
theorem isOpenChart_joinEuclidean :
    IsOpenChart ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) joinEuclidean univ where
  isOpen := isOpen_univ
  contMDiffOn := contMDiff_joinEuclidean.contMDiffOn
  injOn := injective_joinEuclidean.injOn
  injective_mfderiv q _ := by
    have h1 : MDifferentiableAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (joinEuclidean q) :=
      contMDiff_splitEuclidean.mdifferentiable (by simp) _
    have h := mfderiv_comp q h1 (contMDiff_joinEuclidean.mdifferentiable (by simp) q)
    rw [show planeSplit ∘ joinEuclidean = id from funext split_joinEuclidean, mfderiv_id] at h
    intro v w hvw
    have := congrArg (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (joinEuclidean q)) hvw
    exact congr($h v).trans (this.trans congr($h w).symm)
  isOpen_image O _ hO := by
    have h : joinEuclidean '' O = planeSplit ⁻¹' O := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact (split_joinEuclidean q).symm ▸ hq
      · exact fun hp => ⟨_, hp, joinEuclidean_split p⟩
    rw [h]
    exact hO.preimage contMDiff_splitEuclidean.continuous

/-- The framed points of the thickened plane over the framed points of the space. -/
theorem tangentPairMap_join_split (x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    tangentPairMap (J := (𝓡 2).prod 𝓘(ℝ, ℝ)) (J' := 𝓡 3) joinEuclidean
      (tangentPairMap planeSplit x) = x := by
  have h1 : MDifferentiableAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit x.1 :=
    contMDiff_splitEuclidean.mdifferentiable (by simp) _
  refine (tangentPairMap_comp_apply
    (contMDiff_joinEuclidean.mdifferentiable (by simp) _) h1).symm.trans ?_
  rw [show joinEuclidean ∘ planeSplit = id from funext joinEuclidean_split]
  simp [tangentPairMap]

/-- The picture of a sink next to a source is a web in the open ball. -/
theorem isInnerWebAt_sinkSource_two {q : Space} (hq : ∀ i, |q i| < 3)
    (hqA : q ∈ Sigma.fst '' sinkSource 2) :
    IsInnerWebAt (sinkSource 2) 2 sinkSourceVertices q := by
  obtain ⟨h1, h2, h3, -⟩ := sinkSourceWeb_picture
  have hB : q ∈ standardBall := fun i => (hq i).le
  have hq' : planeSplit q ∈ sinkSourceWeb.carrier := by
    obtain ⟨x, hx, rfl⟩ := hqA
    exact ⟨_, (h1.superset ⟨x, ⟨hx, hB⟩, rfl⟩).1, rfl⟩
  have h4 : IsInnerWebAt sinkSourceWeb.frames 2 sinkSourceWeb.vertices (planeSplit q) := by
    rcases isWebAt_framedWeb sinkSourceWeb hq' with h | h
    · exact h.2.2
    · exact absurd h.1 (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  have h5 := h4.image isOpenChart_joinEuclidean (mem_univ _) (B := sinkSource 2)
    (V' := sinkSourceVertices) ?_ ?_
  · rwa [show joinEuclidean (planeSplit q) = q from joinEuclidean_split q] at h5
  · have h6 : IsOpen {p : Space | ∀ i, |p i| < 3} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    filter_upwards [h6.mem_nhds (show ∀ i, |joinEuclidean (planeSplit q) i| < 3 by
      rwa [show joinEuclidean (planeSplit q) = q from joinEuclidean_split q])] with p hp x hx
    subst hx
    constructor
    · intro hx
      exact ⟨_, ⟨(h1.superset ⟨x, ⟨hx, fun i => (hp i).le⟩, rfl⟩).1, mem_univ _⟩,
        tangentPairMap_join_split x⟩
    · rintro ⟨y, ⟨hy, -⟩, rfl⟩
      obtain ⟨z, hz, rfl⟩ := h1.subset ⟨hy, _, fun i => (hp i).le, split_joinEuclidean y.1⟩
      rw [tangentPairMap_join_split]
      exact hz.1
  · rw [show joinEuclidean (planeSplit q) = q from joinEuclidean_split q]
    constructor
    · intro h
      obtain ⟨p, hp, e⟩ := h2.subset ⟨h, mem_image_of_mem _ hB⟩
      exact injective_splitEuclidean e ▸ hp.1
    · exact fun h => (h2.superset ⟨q, ⟨h, hB⟩, rfl⟩).1

/-- The closed cube in which a sink next to a source differs from two parallel strands. -/
def innerCube : Set Space :=
  {p | ∀ i, |p i| ≤ 5 / 2}

/-- Outside the cube a sink next to a source is two parallel strands. -/
theorem mem_sinkSource_two_iff {x : TangentPair (𝓡 3) Space} (hx : x.1 ∉ innerCube) :
    x ∈ sinkSource 2 ↔ x ∈ braid (1 : Equiv.Perm (Fin 2)) := by
  have hpos : ∀ m : Fin 2, |strandPos 2 m| ≤ 1 := fun m => by
    fin_cases m <;> norm_num [strandPos, abs_le]
  set C : Set (TangentPair (𝓡 3) Space) := {x | ∃ i : Fin 2, ∃ t : ℝ, 5 / 2 < |t| ∧ ∃ a b c : ℝ,
    0 < a ∧ 0 < b ∧ x = graphPoint (fun _ => strandPos 2 i) (fun _ => 0) t a b c} with hC
  have key {g k : ℝ → ℝ} {t a b c : ℝ} (hg : |g t| ≤ 5 / 2) (hk : |k t| ≤ 5 / 2)
      (h : (graphPoint g k t a b c).1 ∉ innerCube) : 5 / 2 < |t| := by
    by_contra! ht
    refine h fun i => ?_
    fin_cases i
    exacts [ht, hg, hk]
  have hfan (i : Fin 2) {u : ℝ} (hu : 0 ≤ u) : |strandPos 2 i * fan u| ≤ 5 / 2 := by
    obtain ⟨h1, h2⟩ := fan_mem_Icc hu
    rw [abs_mul, abs_of_nonneg h1]
    exact (mul_le_one₀ (hpos i) h1 h2).trans (by norm_num)
  have h1 : x ∈ sinkSource 2 ↔ x ∈ C := by
    rw [mem_sinkSource_two]
    constructor
    · rintro (⟨i, t, ht, a, b, c, ha, hb, rfl⟩ | ⟨i, t, ht, a, b, c, ha, hb, rfl⟩)
      · have h3 := key (g := fun t => strandPos 2 i * fan (-1 / 2 - t)) (k := fun _ => 0)
          (hfan i (by linarith)) (by norm_num) hx
        refine ⟨i, t, h3, a, b, c, ha, hb, graphPoint_eq ?_ (EventuallyEq.refl _ _) a b c⟩
        have h4 : t < -3 / 2 := by
          rcases lt_abs.1 h3 with h | h <;> linarith
        filter_upwards [eventually_lt_nhds h4] with u hu
        rw [fan_eq_one (by linarith), mul_one]
      · have h3 := key (g := fun t => strandPos 2 i * fan (t - 1 / 2)) (k := fun _ => 0)
          (hfan i (by linarith)) (by norm_num) hx
        refine ⟨i, t, h3, a, b, c, ha, hb, graphPoint_eq ?_ (EventuallyEq.refl _ _) a b c⟩
        have h4 : 3 / 2 < t := by
          rcases lt_abs.1 h3 with h | h <;> linarith
        filter_upwards [eventually_gt_nhds h4] with u hu
        rw [fan_eq_one (by linarith), mul_one]
    · rintro ⟨i, t, ht, a, b, c, ha, hb, rfl⟩
      rcases lt_abs.1 ht with h3 | h3
      · refine Or.inr ⟨i, t, by linarith, a, b, c, ha, hb,
          graphPoint_eq ?_ (EventuallyEq.refl _ _) a b c⟩
        filter_upwards [eventually_gt_nhds h3] with u hu
        rw [fan_eq_one (by linarith), mul_one]
      · refine Or.inl ⟨i, t, by linarith, a, b, c, ha, hb,
          graphPoint_eq ?_ (EventuallyEq.refl _ _) a b c⟩
        filter_upwards [eventually_lt_nhds (show t < -(5 / 2) by linarith)] with u hu
        rw [fan_eq_one (by linarith), mul_one]
  have h2 : x ∈ braid (1 : Equiv.Perm (Fin 2)) ↔ x ∈ C := by
    have h5 (i : Fin 2) {t : ℝ} (ht : 5 / 2 < |t|) (a b c : ℝ) :
        graphPoint (fun t => strandPos 2 i + (strandPos 2 i - strandPos 2 i) *
          smoothTransition ((t + 1) / 2)) (fun t => ((i : ℝ) + 1) / 2 * hill t) t a b c =
        graphPoint (fun _ => strandPos 2 i) (fun _ => 0) t a b c := by
      refine graphPoint_eq (.of_forall fun u => by simp) ?_ a b c
      filter_upwards [continuous_abs.continuousAt.eventually_const_lt ht] with u hu
      exact braidZ_eq_zero i (by linarith)
    refine mem_iUnion.trans (exists_congr fun i => ?_)
    constructor
    · rintro ⟨t, -, a, b, c, ha, hb, rfl⟩
      have h3 := key (g := fun t => strandPos 2 i + (strandPos 2 i - strandPos 2 i) *
          smoothTransition ((t + 1) / 2)) (k := fun t => ((i : ℝ) + 1) / 2 * hill t) (a := a)
          (b := b) (c := c) ?_ ?_ hx
      · exact ⟨t, h3, a, b, c, ha, hb, h5 i h3 a b c⟩
      · rw [sub_self, zero_mul, add_zero]
        exact (hpos i).trans (by norm_num)
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ hill t from smoothTransition.nonneg _)]
        refine (mul_le_one₀ ?_ (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
          (by norm_num)
        fin_cases i <;> norm_num
    · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
      exact ⟨t, mem_univ _, a, b, c, ha, hb, (h5 i ht a b c).symm⟩
  rw [h1, h2]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {φ : Space → S × ℝ}

/-- An oriented ball is a chart inside the standard ball. -/
theorem isOrientedChart_of_isOrientedBall (hφ : IsOrientedBall (thickenedOrientation o) φ) :
    IsOrientedChart o φ {p | ∀ i, |p i| < 3} where
  isOpen := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  contMDiffOn := hφ.1.contMDiffOn
  preservesAt p _ := hφ.2.1 p
  injOn := hφ.2.2.mono fun _ hp i => (hp i).le

/-- **Two parallel strands may be replaced by a sink next to a source.** -/
theorem exists_sinkSource_two [T2Space S] (hφ : IsOrientedBall (thickenedOrientation o) φ)
    {W : FramedWeb (𝓡∂ 2) S 2}
    (hW : W.HasPicture φ standardBall (braid (1 : Equiv.Perm (Fin 2))) ∅ fun _ => ∅) :
    ∃ W' : FramedWeb (𝓡∂ 2) S 2, W'.HasPicture φ standardBall (sinkSource 2) sinkSourceVertices
        (fun _ => ∅) ∧ W'.states = W.states ∧
      FramedWeb.AgreeOutside (φ '' standardBall) W W' := by
  obtain ⟨hc, hint⟩ := (isOrientedChart_of_isOrientedBall hφ).isOpenChart
  have hcube : innerCube ⊆ standardBall := fun p hp i => (hp i).trans (by norm_num)
  have hcl : IsCompact innerCube := by
    refine isCompact_standardBall.of_isClosed_subset ?_ hcube
    simp only [innerCube, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hv : sinkSourceVertices ⊆ innerCube := by
    rintro p (rfl | rfl) i <;> fin_cases i <;> norm_num [abs_le]
  have hfan : fan 0 = 0 := by simp [fan]
  have hvA : sinkSourceVertices ⊆ Sigma.fst '' sinkSource 2 := by
    rintro p (rfl | rfl)
    · refine ⟨_, mem_sinkSource_two.2 (Or.inl ⟨0, -1 / 2, le_rfl, 1, 1, 0, one_pos, one_pos, rfl⟩),
        ?_⟩
      show !₂[-1 / 2, strandPos 2 0 * fan (-1 / 2 - -1 / 2), 0] = _
      rw [sub_self, hfan, mul_zero]
    · refine ⟨_, mem_sinkSource_two.2 (Or.inr ⟨0, 1 / 2, le_rfl, 1, 1, 0, one_pos, one_pos, rfl⟩),
        ?_⟩
      show !₂[1 / 2, strandPos 2 0 * fan (1 / 2 - 1 / 2), 0] = _
      rw [sub_self, hfan, mul_zero]
  have h4 : IsCompact (Sigma.fst '' sinkSource 2 ∩ standardBall) := by
    have h4 : Sigma.fst '' sinkSource 2 ∩ standardBall =
        joinEuclidean '' (sinkSourceWeb.carrier ∩ planeSplit '' standardBall) := by
      obtain ⟨h1, -⟩ := sinkSourceWeb_picture
      ext p
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hB⟩
        exact ⟨_, ⟨⟨_, (h1.superset ⟨x, ⟨hx, hB⟩, rfl⟩).1, rfl⟩, mem_image_of_mem _ hB⟩,
          joinEuclidean_split _⟩
      · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hB⟩, rfl⟩
        obtain ⟨x, hx, rfl⟩ := h1.subset ⟨hy, hB⟩
        exact (joinEuclidean_split x.1).symm ▸ ⟨⟨x, hx.1, rfl⟩, hx.2⟩
    rw [h4]
    exact ((isCompact_carrier sinkSourceWeb).inter (isCompact_standardBall.image
      contMDiff_splitEuclidean.continuous)).image contMDiff_joinEuclidean.continuous
  obtain ⟨W', h1, h2, h3⟩ := exists_picture_replaced hc hint (fun p hp i => (hp i).le) hφ.2.2
    hφ.1.continuous.continuousOn hcl (fun p hp i => (hp i).trans_lt (by norm_num)) hW
    (A' := sinkSource 2) (V' := sinkSourceVertices) (fun x _ hx => mem_sinkSource_two_iff hx)
    (fun q _ hq => iff_of_false (fun h => hq (hv h)) (notMem_empty q)) h4 (fun q hq hqA =>
      isInnerWebAt_sinkSource_two (fun i => (hq i).trans_lt (by norm_num)) hqA)
    (((finite_singleton _).insert _).inter_of_left _) (inter_subset_left.trans hvA)
  exact ⟨W', h1, h2, agreeOutside_mono h3 (image_mono hcube)⟩

end FurtherTheorems.SLnInjective
