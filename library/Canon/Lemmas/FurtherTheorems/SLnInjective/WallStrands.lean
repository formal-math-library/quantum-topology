/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallVertex
import Canon.Lemmas.Skein.SLnCut.WallRelations

/-!
# Strands that end at a wall in place of a vertex

The strands that end on a wall may take the place of a vertex in front of it, and the class of a web
with such a vertex is a combination of the classes of the webs with the strands.

## Main results

* `FurtherTheorems.SLnInjective.isWallPicture_wallStrands`: the pictures may be exchanged.
* `FurtherTheorems.SLnInjective.mk_eq_zero_of_vertexNearWall`: if the classes of all webs with the
  strands are zero, then so is the class of the web with the vertex.
-/

open Set Filter Skein Skein.WebPicture Skein.FramedWeb Real
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ}

/-- The `i`-th of the strands that end on a wall, directed away from it. -/
def strandArm (n : ℕ) (i : Fin n) :
    ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  halfCurve (fun t => t) (fun _ => strandPos n i)
    fun t => strandPos n i * smoothTransition (5 / 2 - t)

/-- The strands that end on a wall. -/
theorem wallStrands_true (n : ℕ) :
    WebPicture.wallStrands n true = ⋃ i, framedPoints (strandArm n i) (Ici 0) := by
  simp [WebPicture.wallStrands, oriented, WebPicture.wallStrand, strandArm]

/-- The height of a strand is smooth. -/
theorem contDiff_strandArm (i : Fin n) :
    ContDiff ℝ ∞ fun t : ℝ => strandPos n i * smoothTransition (5 / 2 - t) :=
  contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- A strand is regular. -/
theorem isRegularCurve_strandArm (i : Fin n) : IsRegularCurve (strandArm n i) (Ici 0) := by
  refine ⟨contMDiffOn_halfCurve contDiffOn_id contDiffOn_const (contDiff_strandArm i).contDiffOn
    fun _ hu => hu, continuousOn_halfCurve continuousOn_id continuousOn_const
    (contDiff_strandArm i).continuous.continuousOn, fun t ht => ?_⟩
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 : a • graphVelocity (fun _ => strandPos n i)
      (fun t => strandPos n i * smoothTransition (5 / 2 - t)) t +
      b • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = 0 :=
    (congrArg (fun v : EuclideanSpace ℝ (Fin 2) × ℝ => a • v + b • ((0 : EuclideanSpace ℝ (Fin 2)),
      (1 : ℝ))) (curveVelocity_halfGraph contDiff_const (contDiff_strandArm i)
        (uniqueDiffOn_Ici 0 t ht) ht fun _ hu => hu)).symm.trans hab
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 0) h1
  have h3 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2) h1
  simp [graphVelocity] at h2 h3
  exact ⟨h2, by simpa [h2] using h3⟩

/-- The coordinates of the points of a strand. -/
theorem coe_strandArm (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    (strandArm n i t).proj.1.1 = !₂[t, strandPos n i] :=
  WebPicture.coe_halfPoint ht _

/-- A strand starts on the wall. -/
theorem strandArm_zero (i : Fin n) : (strandArm n i 0).proj = wallPoint (strandPos n i) := by
  have h : strandPos n i * smoothTransition (5 / 2 - 0) = strandPos n i := by
    rw [smoothTransition.one_of_one_le (by norm_num), mul_one]
  exact congrArg (fun z => ((halfPoint 0 (strandPos n i), z) : EuclideanHalfSpace 2 × ℝ)) h

/-- Near a point of a strand there is no other strand. -/
theorem agreeNear_strandArm (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {s : Set ℝ} (hs : s ⊆ Ici 0)
    (hst : s ∈ 𝓝[Ici 0] t) :
    AgreeNear (⋃ i, framedPoints (strandArm n i) (Ici 0))
      {x | ∃ u ∈ s, x ∈ framedPointsAt (strandArm n i) (Ici 0) u} (strandArm n i t).proj := by
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hst
  have h1 : ∀ l, Continuous fun q : EuclideanHalfSpace 2 × ℝ => q.1.1 l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp (continuous_subtype_val.comp continuous_fst)
  have h2 : ∀ᶠ q : EuclideanHalfSpace 2 × ℝ in 𝓝 (strandArm n i t).proj, q.1.1 0 ∈ U :=
    (h1 0).continuousAt.eventually_mem (by
      rw [coe_strandArm i ht]
      exact hU)
  have h3 : ∀ j ≠ i, ∀ᶠ q : EuclideanHalfSpace 2 × ℝ in 𝓝 (strandArm n i t).proj,
      q.1.1 1 ≠ strandPos n j := fun j hj => (h1 1).continuousAt.eventually_ne (by
    rw [coe_strandArm i ht]
    exact fun h => hj (strandPos_injective n h).symm)
  filter_upwards [h2, eventually_all.2 fun j => eventually_imp_distrib_left.2 (h3 j)]
    with q hq hq' x hx
  subst hx
  simp only [mem_iUnion, framedPoints_eq_iUnion, exists_prop]
  constructor
  · rintro ⟨j, u, hu, h⟩
    have h4 : x.1.1.1 = !₂[u, strandPos n j] := by
      obtain ⟨a, b, c, -, -, rfl⟩ := h
      exact coe_strandArm j hu
    obtain rfl : j = i := by
      by_contra hne
      exact hq' j hne (by rw [h4]; rfl)
    rw [h4] at hq
    exact ⟨u, hUs ⟨hq, hu⟩, h⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨i, u, hs hu, h⟩

/-- The end of a strand on the wall as a star. -/
def strandEnd (i : Fin n) : Star (⋃ i, framedPoints (strandArm n i) (Ici 0))
    (strandArm n i 0).proj where
  num := 1
  side _ := false
  arm _ := subArc (strandArm n i) 0 1
  regular _ := isRegularCurve_subArc (isRegularCurve_strandArm i) one_pos Icc_subset_Ici_self
  proj_end _ := by simp [subArc, affineTime, endTime]
  arm_end _ _ := rfl
  embedded k l t ht u hu h := by
    refine Or.inl ⟨Subsingleton.elim k l, ?_⟩
    have h1 := fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
      coe_strandArm i (affineTime_mem one_pos ht).1
    have h2 := congrArg (fun q : EuclideanHalfSpace 2 × ℝ => q.1.1 0) h
    simp only [subArc, h1 t ht, h1 u hu] at h2
    exact affineTime_injective one_pos h2
  near := by
    refine (agreeNear_strandArm i le_rfl Icc_subset_Ici_self (Icc_mem_nhdsGE one_pos)).trans
      (Eventually.of_forall fun q x _ => ?_)
    rw [iUnion_const, mem_framedPoints_subArc (isRegularCurve_strandArm i) one_pos
      Icc_subset_Ici_self]
    rfl

/-- The part of the strands in the half-ball. -/
theorem points_wallStrands (n : ℕ) :
    Sigma.fst '' WebPicture.wallStrands n true ∩ standardHalfBall =
      ⋃ i, (fun t => (strandArm n i t).proj) '' Icc 0 3 := by
  rw [wallStrands_true]
  ext p
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hB⟩
    obtain ⟨i, t, ht, a, b, c, -, -, rfl⟩ := mem_iUnion.1 hx
    exact ⟨i, t, ⟨ht, ((mem_standardHalfBall_iff ht).1 hB).1⟩, rfl⟩
  · rintro ⟨i, t, ht, rfl⟩
    have h1 := (abs_strandPos_lt_one i).le
    have h2 := smoothTransition.nonneg (5 / 2 - t)
    refine ⟨⟨_, mem_iUnion.2 ⟨i, t, ht.1, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩,
      (mem_standardHalfBall_iff ht.1).2 ⟨ht.2, h1.trans (by norm_num), ?_⟩⟩
    rw [abs_mul, abs_of_nonneg h2]
    exact (mul_le_one₀ h1 h2 (smoothTransition.le_one _)).trans (by norm_num)

/-- The strands are a web near each of their points, with any states at their ends. -/
theorem isWebAt_wallStrands (s : Fin n → Fin n) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    IsWebAt (⋃ i, framedPoints (strandArm n i) (Ici 0)) ∅ (wallStates s)
      (strandArm n i t).proj := by
  have h0 : ∀ u ∈ Ici (0 : ℝ), (strandArm n i u).proj.1.1 0 = u := fun u hu => by
    rw [coe_strandArm i hu]
    rfl
  rcases eq_or_lt_of_le ht with rfl | ht'
  · refine Or.inr ⟨(Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (h0 0 self_mem_Ici), id,
      ⟨s i, ⟨i, rfl, strandArm_zero i⟩, fun k hk => ?_⟩, strandEnd i, rfl,
      fun _ => ⟨1, one_pos, rfl⟩⟩
    obtain ⟨j, rfl, hj⟩ := hk
    rw [strandArm_zero] at hj
    rw [strandPos_injective n (congrArg Prod.snd hj)]
  · have h1 : Icc (t - t) (t + t) ⊆ Ici 0 := fun u hu => (sub_self t).symm.le.trans hu.1
    refine Or.inl ⟨?_, fun k hk => ?_, isInnerWebAt_of_strand ht' (isRegularCurve_strandArm i) h1
      (fun u hu u' hu' h => ?_) (agreeNear_strandArm i ht h1 (mem_nhdsWithin_of_mem_nhds
        (Icc_mem_nhds (by linarith) (by linarith)))) id⟩
    · rw [mem_interior_halfPlane, h0 t ht]
      exact ht'
    · obtain ⟨j, -, hj⟩ := hk
      refine ht'.ne ?_
      rw [← h0 t ht, hj, wallPoint, WebPicture.coe_halfPoint le_rfl]
      rfl
    · rw [← h0 u (h1 hu), ← h0 u' (h1 hu')]
      exact congrArg (fun q : EuclideanHalfSpace 2 × ℝ => q.1.1 0) h

/-- **Strands that end at a wall may take the place of a vertex in front of it.** -/
theorem isWallPicture_wallStrands (b : Bool) (s : Fin n → Fin n) :
    IsWallPicture wallCore (vertexNearWall n b) {(halfPoint 1 0, 0)} (fun _ => ∅)
      (WebPicture.wallStrands n b) ∅ (wallStates s) := by
  have h1 : ((halfPoint 1 0, 0) : EuclideanHalfSpace 2 × ℝ) ∈ wallCore :=
    (mem_wallCore_iff zero_le_one).2 (by norm_num)
  have h2 : ∀ i, wallPoint (strandPos n i) ∈ Sigma.fst '' WebPicture.wallStrands n true := fun i =>
    ⟨_, (wallStrands_true n).superset (mem_iUnion.2 ⟨i, 0, self_mem_Ici, 1, 1, 0, one_pos, one_pos,
      rfl⟩), strandArm_zero i⟩
  have h3 : IsWallPicture wallCore (vertexNearWall n true) {(halfPoint 1 0, 0)} (fun _ => ∅)
      (WebPicture.wallStrands n true) ∅ (wallStates s) := by
    refine ⟨isCompact_wallCore, wallCore_subset, fun x _ hx => (mem_vertexNearWall_iff hx).symm,
      fun q _ hq => iff_of_false id fun h => hq (h ▸ h1),
      fun k q _ hq => iff_of_false (fun ⟨i, _, h⟩ => hq (h ▸ wallPoint_mem_wallCore i)) id, ?_,
      fun p _ hp => ?_, ⟨finite_empty.inter_of_left _, fun p hp => hp.1.elim⟩,
      fun k => ⟨((finite_range fun i => wallPoint (strandPos n i)).subset ?_).inter_of_left _, ?_⟩⟩
    · rw [points_wallStrands]
      exact isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
        ((isRegularCurve_strandArm i).1.continuousOn.mono Icc_subset_Ici_self)
    · rw [wallStrands_true] at hp ⊢
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨i, t, ht, a, b, c, -, -, rfl⟩ := mem_iUnion.1 hx
      exact isWebAt_wallStrands s i ht
    · rintro _ ⟨i, -, rfl⟩
      exact mem_range_self i
    · rintro _ ⟨⟨i, -, rfl⟩, -⟩
      exact h2 i
  cases b
  · exact h3.reversed
  · exact h3

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R]
  {q : Rˣ} {ψ : EuclideanHalfSpace 2 → S} {φ : ℝ → ℝ}

/-- **A vertex in front of a wall** is a combination of strands that end on the wall: if the classes
of all these webs are zero, then the class of the web with the vertex is zero. -/
theorem mk_eq_zero_of_vertexNearWall [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hφ : IsHeightChange φ) {W : FramedWeb (𝓡∂ 2) S n} {b : Bool}
    (hpic : W.HasPicture (Prod.map ψ φ) standardHalfBall (vertexNearWall n b)
      {(halfPoint 1 0, 0)} fun _ => ∅)
    (hcons : ∀ p ∈ W.carrier \ Prod.map ψ φ '' standardHalfBall, p.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) → p.2 ∉ φ '' Icc (-1) 1)
    (h : ∀ (s : Equiv.Perm (Fin n)) (W' : FramedWeb (𝓡∂ 2) S n),
      W'.HasPicture (Prod.map ψ φ) standardHalfBall (WebPicture.wallStrands n b) ∅ (wallStates s) →
      AgreeOutside (Prod.map ψ φ '' standardHalfBall) W W' → StatedSLnSkein.mk o R q W' = 0) :
    StatedSLnSkein.mk o R q W = 0 := by
  have h1 : ∀ σ : Equiv.Perm (Fin n), ∃ W' : FramedWeb (𝓡∂ 2) S n,
      W'.HasPicture (Prod.map ψ φ) standardHalfBall (WebPicture.wallStrands n b) ∅
        (wallStates fun k => σ (Fin.rev k)) ∧
      AgreeOutside (Prod.map ψ φ '' standardHalfBall) W W' := fun σ => by
    refine exists_replace hψ hφ hpic (isWallPicture_wallStrands b _) ?_ ?_
    · rintro _ ⟨hp, -⟩ _ ⟨hp', -⟩ he
      obtain ⟨k, i, -, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨l, j, -, rfl⟩ := mem_iUnion.1 hp'
      exact congrArg wallPoint he
    · rintro _ ⟨hp, -⟩ z hz hzB hc he
      obtain ⟨k, i, -, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨l, hl⟩ := mem_iUnion.1 hz
      have h2 := W.states_subset hl
      have h3 := abs_lt.1 (abs_strandPos_lt_one i)
      exact hcons z ⟨h2.1, hzB⟩ h2.2
        (hc.trans (connectedComponentIn_wallChart hψ (x := (!₂[0, strandPos n i], 0)) rfl))
        ⟨strandPos n i, ⟨h3.1.le, h3.2.le⟩, he.symm⟩
  choose W' hP hW' using h1
  have h4 : ∀ i : Option (Equiv.Perm (Fin n)),
      AgreeOutside (Prod.map ψ φ '' standardHalfBall) W (i.elim W W') := by
    rintro (- | σ)
    exacts [⟨rfl, rfl, fun _ => rfl⟩, hW' σ]
  rw [StatedSLnSkein.mk_vertexNearWall (W := W') (b := b) ⟨ψ, φ, hψ, hφ, ?_, fun i j => ?_,
    fun i p hp hb hc => ?_⟩]
  · exact Finset.sum_eq_zero fun σ _ => by
      rw [h (Fin.revPerm.trans σ) (W' σ) (hP σ) (hW' σ), smul_zero]
  · rintro (- | σ)
    exacts [hpic, hP σ]
  · exact ⟨(h4 i).1.symm.trans (h4 j).1, (h4 i).2.1.symm.trans (h4 j).2.1,
      fun k => ((h4 i).2.2 k).symm.trans ((h4 j).2.2 k)⟩
  · rintro _ rfl _ rfl hI
    obtain ⟨⟨x, hx, rfl⟩, hB⟩ := hp
    refine hcons x.1 ⟨⟨x, ((h4 i).1.superset ⟨hx, hB⟩).1, rfl⟩, hB⟩ hb hc ?_
    exact intermediate_value_Icc (by norm_num) hφ.1.continuous.continuousOn hI

end FurtherTheorems.SLnInjective
