/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallPictures
import Canon.Lemmas.SLnSkein.HalfEdges

/-!
# A vertex in front of a wall

A vertex in front of a wall may take the place of strands that end on the wall.

## Main results

* `FurtherTheorems.SLnInjective.isWallPicture_vertexNearWall`: the pictures may be exchanged.
-/

open Set Filter Skein Skein.WebPicture Real
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ}

/-- The edge `i` of the vertex in front of a wall. -/
def vertexArm (n : ℕ) (i : Fin n) :
    ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  halfCurve (fun t => t) (fun t => strandPos n i * fan (t - 1)) fun _ => 0

/-- The second coordinate of such an edge is smooth. -/
theorem contDiff_vertexArm (i : Fin n) : ContDiff ℝ ∞ fun t => strandPos n i * fan (t - 1) :=
  contDiff_const.mul (contDiff_fan.comp (contDiff_id.sub contDiff_const))

/-- The velocity of such an edge. -/
theorem curveVelocity_vertexArm (i : Fin n) {t : ℝ} (ht : t ∈ Ici (1 : ℝ)) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity (vertexArm n i) (Ici 1) t)
      (graphVelocity (fun t => strandPos n i * fan (t - 1)) (fun _ => 0) t) :=
  curveVelocity_halfGraph (contDiff_vertexArm i) contDiff_const (uniqueDiffOn_Ici 1 t ht) ht
    fun _ hu => zero_le_one.trans hu

/-- Such an edge is regular. -/
theorem isRegularCurve_vertexArm (i : Fin n) : IsRegularCurve (vertexArm n i) (Ici 1) := by
  refine ⟨contMDiffOn_halfCurve contDiffOn_id (contDiff_vertexArm i).contDiffOn contDiffOn_const
    fun _ hu => zero_le_one.trans hu, continuousOn_halfCurve continuousOn_id
    (contDiff_vertexArm i).continuous.continuousOn continuousOn_const, fun t ht => ?_⟩
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 : a • graphVelocity (fun t => strandPos n i * fan (t - 1)) (fun _ => 0) t +
      b • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = 0 :=
    (congrArg (fun v : EuclideanSpace ℝ (Fin 2) × ℝ => a • v + b • ((0 : EuclideanSpace ℝ (Fin 2)),
      (1 : ℝ))) (curveVelocity_vertexArm i ht)).symm.trans hab
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 0) h1
  have h3 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2) h1
  simp [graphVelocity] at h2 h3
  exact ⟨h2, h3⟩

/-- The coordinates of the points of such an edge. -/
theorem exists_of_mem_vertexArm {i : Fin n}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hx : x ∈ framedPoints (vertexArm n i) (Ici 1)) :
    x.1.1.1 0 ∈ Ici (1 : ℝ) ∧ x ∈ framedPointsAt (vertexArm n i) (Ici 1) (x.1.1.1 0) ∧
      x.1.1.1 1 = strandPos n i * fan (x.1.1.1 0 - 1) := by
  obtain ⟨t, ht, a, b, c, ha, hb, rfl⟩ := hx
  have h1 : (vertexArm n i t).proj.1.1 = !₂[t, strandPos n i * fan (t - 1)] :=
    WebPicture.coe_halfPoint (zero_le_one.trans ht) _
  have h2 : (vertexArm n i t).proj.1.1 0 = t := by rw [h1]; rfl
  have h3 : (vertexArm n i t).proj.1.1 1 = strandPos n i * fan (t - 1) := by rw [h1]; rfl
  rw [h2, h3]
  exact ⟨ht, ⟨a, b, c, ha, hb, rfl⟩, rfl⟩

/-- Near a point of an edge other than the vertex there is no other edge. -/
theorem agreeNear_vertexArm (i : Fin n) {t ρ : ℝ} (ht : 1 < t) (hρ : 0 < ρ) (hρt : 1 ≤ t - ρ) :
    AgreeNear (⋃ i, framedPoints (vertexArm n i) (Ici 1))
      {x | ∃ u ∈ Icc (t - ρ) (t + ρ), x ∈ framedPointsAt (vertexArm n i) (Ici 1) u}
      (vertexArm n i t).proj := by
  have h0 : (vertexArm n i t).proj.1.1 = !₂[t, strandPos n i * fan (t - 1)] :=
    WebPicture.coe_halfPoint (zero_le_one.trans ht.le) _
  have h1 : (vertexArm n i t).proj.1.1 0 = t := by rw [h0]; rfl
  have h1' : (vertexArm n i t).proj.1.1 1 = strandPos n i * fan (t - 1) := by rw [h0]; rfl
  have h2 : ∀ l, Continuous fun q : EuclideanHalfSpace 2 × ℝ => q.1.1 l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp (continuous_subtype_val.comp continuous_fst)
  have h3 : ∀ᶠ q : EuclideanHalfSpace 2 × ℝ in 𝓝 (vertexArm n i t).proj,
      q.1.1 0 ∈ Icc (t - ρ) (t + ρ) :=
    (h2 0).continuousAt.eventually_mem (by
      rw [h1]
      exact Icc_mem_nhds (by linarith) (by linarith))
  have h4 : ∀ j ≠ i, ∀ᶠ q : EuclideanHalfSpace 2 × ℝ in 𝓝 (vertexArm n i t).proj,
      q.1.1 1 ≠ strandPos n j * fan (q.1.1 0 - 1) := fun j hj => by
    refine ((h2 1).continuousAt.ne_iff_eventually_ne
      (g := fun q : EuclideanHalfSpace 2 × ℝ => strandPos n j * fan (q.1.1 0 - 1))
      (continuous_const.mul (contDiff_fan.continuous.comp
        ((h2 0).sub continuous_const))).continuousAt).1 ?_
    show (vertexArm n i t).proj.1.1 1 ≠ strandPos n j * fan ((vertexArm n i t).proj.1.1 0 - 1)
    rw [h1, h1']
    intro h
    exact hj (strandPos_injective n (mul_right_cancel₀ (fan_pos (sub_pos.2 ht)).ne' h)).symm
  filter_upwards [h3, eventually_all.2 fun j => eventually_imp_distrib_left.2 (h4 j)]
    with q hq hq' x hx
  subst hx
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain ⟨h5, h6, h7⟩ := exists_of_mem_vertexArm hj
    obtain rfl : j = i := by
      by_contra hne
      exact hq' j hne h7
    exact ⟨_, hq, h6⟩
  · rintro ⟨u, hu, h⟩
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [framedPoints_eq_iUnion]
    exact mem_iUnion₂.2 ⟨u, hρt.trans hu.1, h⟩

/-- The vertex in front of the wall is a web near the other points of its edges. -/
theorem isInnerWebAt_vertexArm (i : Fin n) {t : ℝ} (ht : 1 < t) :
    IsInnerWebAt (⋃ i, framedPoints (vertexArm n i) (Ici 1)) n {(halfPoint 1 0, 0)}
      (vertexArm n i t).proj := by
  have h1 : ∀ u ∈ Ici (1 : ℝ), (vertexArm n i u).proj.1.1 0 = u := fun u hu =>
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0)
      (WebPicture.coe_halfPoint (zero_le_one.trans hu) _)
  have h2 : Icc (t - (t - 1)) (t + (t - 1)) ⊆ Ici 1 := fun u hu => by
    rw [mem_Ici]
    linarith [hu.1]
  refine isInnerWebAt_of_strand (sub_pos.2 ht) (isRegularCurve_vertexArm i) h2
    (fun u hu u' hu' h => ?_) (agreeNear_vertexArm i ht (sub_pos.2 ht) (by linarith)) fun h => ?_
  · rw [← h1 u (h2 hu), ← h1 u' (h2 hu')]
    exact congrArg (fun q : EuclideanHalfSpace 2 × ℝ => q.1.1 0) h
  · have h3 := congrArg (fun q : EuclideanHalfSpace 2 × ℝ => q.1.1 0) (mem_singleton_iff.1 h)
    simp only [h1 t ht.le, WebPicture.coe_halfPoint zero_le_one] at h3
    exact ht.ne' h3

/-- The edges start at the vertex. -/
theorem vertexArm_one (i : Fin n) : vertexArm n i 1 =
    (⟨(halfPoint 1 0, 0), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) := by
  have h : strandPos n i * fan (1 - 1) = 0 := by rw [sub_self, fan_zero, mul_zero]
  exact congrArg (fun y => (⟨(halfPoint 1 y, 0), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))) h

/-- The vertex in front of the wall as a star. -/
def vertexStar (n : ℕ) : Star (⋃ i, framedPoints (vertexArm n i) (Ici 1))
    ((halfPoint 1 0, 0) : EuclideanHalfSpace 2 × ℝ) where
  num := n
  side _ := false
  arm i := subArc (vertexArm n i) 1 2
  regular i := isRegularCurve_subArc (isRegularCurve_vertexArm i) one_lt_two Icc_subset_Ici_self
  proj_end i := by
    have h1 : affineTime 1 2 (endTime false) = 1 := by simp [affineTime, endTime]
    rw [subArc, h1, vertexArm_one]
  arm_end i j := by
    have h1 : affineTime 1 2 (endTime false) = 1 := by simp [affineTime, endTime]
    rw [subArc, subArc, h1, vertexArm_one, vertexArm_one]
  embedded i j t ht u hu h := by
    have h1 : ∀ (i : Fin n) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (subArc (vertexArm n i) 1 2 t).proj.1.1 =
        !₂[1 + t, strandPos n i * fan t] := fun i t ht => by
      refine (WebPicture.coe_halfPoint
        (zero_le_one.trans (affineTime_mem one_lt_two ht).1) _).trans ?_
      rw [show affineTime 1 2 t = 1 + t by simp only [affineTime]; ring]
      show !₂[1 + t, strandPos n i * fan (1 + t - 1)] = _
      rw [add_sub_cancel_left]
    have h2 := congrArg (fun q : EuclideanHalfSpace 2 × ℝ => q.1.1) h
    simp only [h1 i t ht, h1 j u hu] at h2
    obtain rfl : t = u := add_left_cancel (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h2)
    rcases eq_or_lt_of_le ht.1 with rfl | h3
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨strandPos_injective n (mul_right_cancel₀ (fan_pos h3).ne'
        (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h2)), rfl⟩
  near := by
    have h1 : ∀ᶠ q : EuclideanHalfSpace 2 × ℝ in 𝓝 (halfPoint 1 0, 0), q.1.1 0 < 2 := by
      refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_fst)).continuousAt).eventually_lt
          continuousAt_const ?_
      show (halfPoint 1 0).1 0 < 2
      rw [WebPicture.coe_halfPoint zero_le_one]
      norm_num
    filter_upwards [h1] with q hq x hx
    subst hx
    simp only [mem_iUnion]
    refine exists_congr fun i => ?_
    rw [mem_framedPoints_subArc (isRegularCurve_vertexArm i) one_lt_two Icc_subset_Ici_self]
    constructor
    · intro h
      obtain ⟨h2, h3, -⟩ := exists_of_mem_vertexArm h
      exact ⟨_, ⟨h2, hq.le⟩, h3⟩
    · rintro ⟨u, hu, h⟩
      rw [framedPoints_eq_iUnion]
      exact mem_iUnion₂.2 ⟨u, hu.1, h⟩

/-- It is a vertex. -/
theorem isVertex_vertexStar (n : ℕ) : (vertexStar n).IsVertex n := by
  refine ⟨rfl, fun _ _ => rfl, fun i j hij a r _ h => hij ?_⟩
  have h1 : ∀ i : Fin n, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) ((vertexStar n).velocity i)
      ((!₂[1, strandPos n i] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) := fun i => by
    have h2 := curveVelocity_comp_affine (F := vertexArm n i) (s := Ici 1) one_lt_two
      (left_mem_Icc.2 zero_le_one) Icc_subset_Ici_self
      (((isRegularCurve_vertexArm i).1 _ (affineTime_mem one_lt_two
        (left_mem_Icc.2 zero_le_one)).1).mdifferentiableWithinAt (by simp))
    have h3 : affineTime 1 2 0 = 1 := by simp [affineTime]
    have h4 : deriv (fun t => strandPos n i * fan (t - 1)) 1 = strandPos n i := by
      have h5 : HasDerivAt (fun t => fan (t - 1)) 1 1 :=
        HasDerivAt.comp_sub_const 1 1 (by simpa using hasDerivAt_fan_zero)
      rw [(h5.const_mul _).deriv, mul_one]
    rw [h3] at h2
    refine h2.trans ?_
    rw [show (2 - 1 : ℝ) = 1 by norm_num]
    refine (one_smul ℝ _).trans ((curveVelocity_vertexArm i self_mem_Ici).trans ?_)
    rw [graphVelocity, h4, deriv_const]
  have h2 : ∀ i : Fin n, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) ((vertexStar n).framing i)
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := fun i => rfl
  have h3 : ((!₂[1, strandPos n i] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) =
      a • ((!₂[1, strandPos n j] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) +
        r • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) :=
    (h1 i).symm.trans (h.trans (congrArg₂ (fun v f : EuclideanSpace ℝ (Fin 2) × ℝ => a • v + r • f)
      (h1 j) (h2 j)))
  have h4 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 0) h3
  have h5 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 1) h3
  simp at h4 h5
  rw [← h4, one_mul] at h5
  exact strandPos_injective n h5

/-- The part of the edges of the vertex in the half-ball. -/
theorem points_vertexNearWall (n : ℕ) :
    Sigma.fst '' vertexNearWall n true ∩ standardHalfBall =
      ⋃ i, (fun t => (vertexArm n i t).proj) '' Icc 1 3 := by
  ext p
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hB⟩
    obtain ⟨i, t, ht, a, b, c, -, -, rfl⟩ := mem_iUnion.1 hx
    exact ⟨i, t, ⟨ht, ((mem_standardHalfBall_iff (zero_le_one.trans ht)).1 hB).1⟩, rfl⟩
  · rintro ⟨i, t, ht, rfl⟩
    have h1 := fan_mem (sub_nonneg.2 ht.1)
    refine ⟨⟨_, mem_iUnion.2 ⟨i, t, ht.1, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩,
      (mem_standardHalfBall_iff (zero_le_one.trans ht.1)).2 ⟨ht.2, ?_, by norm_num⟩⟩
    rw [abs_mul, abs_of_nonneg h1.1]
    exact (mul_le_one₀ (abs_strandPos_lt_one i).le h1.1 h1.2).trans (by norm_num)

/-- Outside the core the edges of the vertex are the strands that end on the wall. -/
theorem mem_vertexNearWall_iff {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hx : x.1 ∉ wallCore) : x ∈ vertexNearWall n true ↔ x ∈ wallStrands n true := by
  have h1 : ∀ i : Fin n, ContDiff ℝ ∞ fun t : ℝ =>
      strandPos n i + (strandPos n i - strandPos n i) * smoothTransition (t - 1) := fun i =>
    contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const)))
  have h2 : ∀ i : Fin n, ContDiff ℝ ∞ fun t : ℝ => strandPos n i * smoothTransition (5 / 2 - t) :=
    fun i => contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have h3 : ∀ (i : Fin n) (t : ℝ), 5 / 2 < t → ∀ a b c,
      graphPair (fun t => strandPos n i * fan (t - 1)) (fun _ => 0) t a b c =
        graphPair (fun t => strandPos n i + (strandPos n i - strandPos n i) *
          smoothTransition (t - 1)) (fun t => strandPos n i * smoothTransition (5 / 2 - t))
          t a b c := fun i t ht a b c => by
    have hn := eventually_gt_nhds ht
    refine graphPair_congr (hn.mono fun u hu => ?_) (hn.mono fun u hu => ?_) a b c
    · simp [fan_of_one_le (show 1 ≤ u - 1 by linarith)]
    · simp [smoothTransition.zero_of_nonpos (show 5 / 2 - u ≤ 0 by linarith)]
  refine (mem_iUnion.trans (exists_congr fun i => ?_)).trans mem_iUnion.symm
  have h4 := (abs_strandPos_lt_one i).le
  rw [mem_framedPoints_halfGraph (contDiff_vertexArm i) contDiff_const (uniqueDiffOn_Ici 1)
    fun _ hu => zero_le_one.trans hu, WebPicture.wallStrand,
    mem_framedPoints_halfGraph (h1 i) (h2 i) (uniqueDiffOn_Ici 0) fun _ hu => hu]
  constructor
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    refine ⟨t, Ici_subset_Ici.2 zero_le_one ht, a, b, c, ha, hb,
      h3 i t (not_le.1 fun h => hx ?_) a b c⟩
    have h5 := fan_mem (sub_nonneg.2 ht)
    refine (mem_wallCore_iff (zero_le_one.trans ht)).2 ⟨h, ?_, by norm_num⟩
    rw [abs_mul, abs_of_nonneg h5.1]
    exact (mul_le_one₀ h4 h5.1 h5.2).trans (by norm_num)
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    have h5 : 5 / 2 < t := not_le.1 fun h => hx (by
      refine (mem_wallCore_iff ht).2 ⟨h, ?_, ?_⟩
      · show |strandPos n i + (strandPos n i - strandPos n i) * smoothTransition (t - 1)| ≤ 5 / 2
        rw [sub_self, zero_mul, add_zero]
        exact h4.trans (by norm_num)
      · rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
        exact (mul_le_one₀ h4 (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
          (by norm_num))
    exact ⟨t, show 1 ≤ t by linarith, a, b, c, ha, hb, (h3 i t h5 a b c).symm⟩

/-- **A vertex in front of a wall may take the place of strands that end there.** -/
theorem isWallPicture_vertexNearWall (hn : 2 ≤ n) (b : Bool) (s : Fin n → Fin n) :
    IsWallPicture wallCore (wallStrands n b) ∅ (wallStates s) (vertexNearWall n b)
      {(halfPoint 1 0, 0)} fun _ => ∅ := by
  have h1 : ((halfPoint 1 0, 0) : EuclideanHalfSpace 2 × ℝ) ∈ wallCore :=
    (mem_wallCore_iff zero_le_one).2 (by norm_num)
  have h2 : ((halfPoint 1 0, 0) : EuclideanHalfSpace 2 × ℝ) ∈
      Sigma.fst '' vertexNearWall n true :=
    ⟨_, mem_iUnion.2 ⟨⟨0, two_pos.trans_le hn⟩, 1, self_mem_Ici, 1, 1, 0, one_pos, one_pos, rfl⟩,
      congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) => z.proj)
        (vertexArm_one _)⟩
  have h3 : IsWallPicture wallCore (wallStrands n true) ∅ (wallStates s) (vertexNearWall n true)
      {(halfPoint 1 0, 0)} fun _ => ∅ := by
    refine ⟨isCompact_wallCore, wallCore_subset, fun x _ hx => mem_vertexNearWall_iff hx,
      fun q _ hq => iff_of_false (fun h => hq (h ▸ h1)) id,
      fun k q _ hq => iff_of_false id fun ⟨i, _, h⟩ => hq (h ▸ wallPoint_mem_wallCore i), ?_,
      fun p _ hp => ?_, ⟨(finite_singleton _).inter_of_left _, fun p hp => ?_⟩,
      fun k => ⟨finite_empty.inter_of_left _, fun p hp => hp.1.elim⟩⟩
    · rw [points_vertexNearWall]
      exact isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
        ((isRegularCurve_vertexArm i).1.continuousOn.mono Icc_subset_Ici_self)
    · obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨i, t, ht, a, b, c, -, -, rfl⟩ := mem_iUnion.1 hx
      refine Or.inl ⟨?_, fun k h => h, ?_⟩
      · rw [mem_interior_halfPlane]
        show 0 < (halfPoint t _).1 0
        rw [WebPicture.coe_halfPoint (zero_le_one.trans ht)]
        exact zero_lt_one.trans_le ht
      · rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht
        · show IsInnerWebAt _ n _ (vertexArm n i 1).proj
          rw [vertexArm_one]
          exact ⟨vertexStar n, Or.inr ⟨rfl, isVertex_vertexStar n⟩⟩
        · exact isInnerWebAt_vertexArm i ht
    · exact hp.1 ▸ h2
  cases b
  · exact h3.reversed
  · exact h3

end FurtherTheorems.SLnInjective
