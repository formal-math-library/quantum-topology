/-
Pictures in the plane of the resolutions of a diagram.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Cube
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Pictures
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.InnerArcs

/-!
# Pictures of the resolutions in the plane

The pictures of the resolutions of a diagram are as `PlaneGroups.exists_equiv` asks: the arcs of the
diagram can be marked, and at a crossing a function increases or decreases.

## Main definition

* `FurtherProofs.SingularCube.AreCircles`: the circles of the resolutions in space.

## Main result

* `FurtherProofs.SingularCube.IsPlaneBase.exists_isPlaneResolution`
-/

open Set Filter Topology Diagram Metric SingularInstanton Jordan
open scoped ContDiff Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : PD} {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The closed curves `A v k` are the circles of the smoothings of the link `K`, with the corners of
the charts `φ i` and the points `x e` on the arcs `e` of the diagram `P`. -/
structure AreCircles (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (turn : P.Crossing → ZMod 4) (x : P.mirror.Edge → EuclideanSpace ℝ (Fin 3))
    (A : ∀ v : P.Crossing → Fin 2, P.mirror.Circle (mirrorState v) →
      Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  isJordanCurve (v k) : IsJordanCurve (A v k)
  iUnion_eq (v) : ⋃ k, A v k = smoothing K φ (vertexIndex v)
  disjoint (v) : Pairwise (Function.onFun Disjoint (A v))
  corner_mem (v) (d : P.Dart) : cornerPoint φ turn d ∈ A v (circleAt v d)
  point_mem (v e) : x e ∈ A v (P.mirror.circleOf (mirrorState v) e)
  point_notMem (e i) : x e ∉ range (φ i)

variable {turn : P.Crossing → ZMod 4} {x : P.mirror.Edge → EuclideanSpace ℝ (Fin 3)}
  {A : ∀ v : P.Crossing → Fin 2, P.mirror.Circle (mirrorState v) → Set (EuclideanSpace ℝ (Fin 3))}

/-- A circle that meets the chart at a crossing has one of the corners `0` and `2`. -/
theorem AreCircles.exists_cornerPoint_mem (hA : AreCircles K φ turn x A) (hφ : IsChartSystem K φ)
    {v : P.Crossing → Fin 2} {k : P.mirror.Circle (mirrorState v)} {i : P.Crossing}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : φ i q ∈ A v k) :
    ∃ d : ZMod 4, (d = 0 ∨ d = 2) ∧ k = circleAt v (i, d) := by
  have h1 : φ i q ∈ smoothing K φ (vertexIndex v) := hA.iUnion_eq v ▸ mem_iUnion_of_mem k hq
  obtain ⟨e, he, h2⟩ := exists_eq_pictureArc ((hφ.mem_smoothing_iff _ i q).1 h1)
  obtain ⟨b, rfl⟩ : ∃ b, e = arcSign b := by
    rcases sq_eq_one_iff.1 he with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  have h3 : ∀ (j : Fin 2) (b : Bool) (t : ZMod 4), ∃ d : ZMod 4, (d = 0 ∨ d = 2) ∧
      arcSide j (d - t) = b := by decide
  obtain ⟨d, hd, h3⟩ := h3 (v i) b (turn i)
  refine ⟨d, hd, ?_⟩
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u => φ i (Knot.saddleTurn (vertexIndex v i) (pictureArc (arcSign b) u))
  have hγ : Continuous γ :=
    (contMDiff_iff_contDiff.1 (hφ.isCrossingChart i).isOrientedBall.1).continuous.comp
      ((Knot.saddleTurn _).continuous.comp (contDiff_pictureArc _).continuous)
  have h4 : range γ ⊆ ⋃ k, A v k := by
    rintro _ ⟨u, rfl⟩
    rw [hA.iUnion_eq, hφ.mem_smoothing_iff, LinearIsometryEquiv.symm_apply_apply]
    exact (pictureArc_mem (sq_arcSign b) u).1
  have h5 : φ i q ∈ range γ := ⟨_, congrArg (φ i) ((LinearIsometryEquiv.symm_apply_eq _).1 h2).symm⟩
  have h6 : cornerPoint φ turn (i, d) ∈ range γ := by
    obtain ⟨u, -, hu⟩ := cornerPoint_mem_innerArc (φ := φ) turn v (i, d)
    rw [h3] at hu
    exact ⟨u, hu⟩
  have hc (k) : IsClosed (A v k) := (isCompact_of_isJordanCurve (hA.isJordanCurve v k)).1.isClosed
  by_contra hk
  exact (hA.disjoint v hk).le_bot ⟨subset_of_isPreconnected (isPreconnected_range hγ) h4 (hc k)
    (isClosed_iUnion_sdiff hc (hA.disjoint v) k) ⟨_, h5, hq⟩ h6, hA.corner_mem v (i, d)⟩

namespace IsPlaneBase

variable {D : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2) → Bool} {σ : P.Crossing → ℝ}
  {U H : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- The part that changes with the time of a crossing has one sign. -/
private theorem exists_planeBend_eq {i : P.Crossing} (hφ : IsCrossingChart K (φ i)) (e : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ∃ b : ℝ, 0 ≤ b ∧ planeBend (φ i) e y = e * b := by
  by_cases hy : ∃ p, planeChart (φ i) p = y
  · obtain ⟨p, rfl⟩ := hy
    exact ⟨_, bend_nonneg _, hφ.injective_planeChart.extend_apply _ _ p⟩
  · exact ⟨0, le_rfl, (Function.extend_apply' _ _ _ hy).trans (mul_zero e).symm⟩

/-- The pictures of two resolutions that differ at one crossing. -/
private theorem picture_update (u : P.Crossing → Fin 2) (i : P.Crossing) (hu : u i = 0) (z : ℂ) :
    (planeCurve φ σ U H).picture (edgeTime (vertexIndex (Function.update u i 1))
      (vertexIndex (Function.update u i 1)) 0) z =
        (planeCurve φ σ U H).picture (edgeTime (vertexIndex u) (vertexIndex u) 0) z -
          2 * planeBend (φ i) (σ i) (Complex.orthonormalBasisOneI.repr z) := by
  have h1 (w : P.Crossing → Fin 2) (j) : saddleTime (edgeTime (vertexIndex w) (vertexIndex w) 0 j) =
      if w j = 0 then 1 else -1 := by
    have h2 : ∀ k : Fin 2, ((k : ℕ) : ZMod 3) = 1 ↔ k ≠ 0 := by decide
    rw [edgeTime, if_pos rfl]
    by_cases hj : w j = 0
    · rw [if_neg fun h3 => (h2 (w j)).1 h3 hj, if_pos hj, saddleTime_of_ge (by norm_num)]
    · rw [if_pos ((h2 (w j)).2 hj), if_neg hj, saddleTime_of_le (by norm_num)]
  set y := Complex.orthonormalBasisOneI.repr z
  change U y + ∑ j, _ = U y + ∑ j, _ - _
  simp only [h1]
  rw [add_sub_assoc, add_right_inj, eq_sub_iff_add_eq, eq_comm, ← sub_eq_iff_eq_add',
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Function.update_self, if_pos hu, if_neg one_ne_zero]
    ring
  · intro j _ hj
    rw [Function.update_of_ne hj, sub_self]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The pictures `0` and `1` of a crossing are no crossings. -/
private theorem vertexIndex_ne_two (v : P.Crossing → Fin 2) (i : P.Crossing) :
    vertexIndex v i ≠ 2 := by
  have h1 : ∀ j : Fin 2, ((j : ℕ) : ZMod 3) ≠ 2 := by decide
  exact h1 (v i)

/-- The middle of a chart in which the curves change. -/
private theorem isConnected_disc : IsCompact {p : ℝ × ℝ | 3 * (p.1 ^ 2 + p.2 ^ 2) ≤ 7 / 4} ∧
    IsPreconnected {p : ℝ × ℝ | 3 * (p.1 ^ 2 + p.2 ^ 2) ≤ 7 / 4} := by
  refine ⟨(isCompact_closedBall (0 : ℝ × ℝ) 2).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun _ hp =>
      ball_subset_closedBall (mem_ball_of_le hp), ?_⟩
  have h1 : StarConvex ℝ 0 {p : ℝ × ℝ | 3 * (p.1 ^ 2 + p.2 ^ 2) ≤ 7 / 4} :=
    starConvex_zero_iff.2 fun p hp a ha ha' => by
      have h1 : a ^ 2 * (3 * (p.1 ^ 2 + p.2 ^ 2)) ≤ 3 * (p.1 ^ 2 + p.2 ^ 2) :=
        mul_le_of_le_one_left (by positivity) (pow_le_one₀ ha ha')
      refine le_trans (le_of_eq ?_) (h1.trans hp)
      simp
      ring
  exact (h1.isPathConnected (by norm_num)).isConnected.isPreconnected

/-- **The pictures of the resolutions** of a diagram.  An arc `e` can be marked in an open set where
all pictures are the same and only show a part of this arc, for instance near the given point. -/
theorem exists_isPlaneResolution (h : IsColouredSystem D K c φ σ)
    (hU : IsPlaneBase D K c φ σ U H) {R o : ℝ} (hR : ∀ x, R ≤ ‖x‖ → U x = o)
    (hA : AreCircles K φ turn x A) :
    ∃ (N : P.mirror.Edge → Set ℂ) (W : P.Crossing → Set ℂ), (∀ e, N e ∈ 𝓝 (shadow (x e))) ∧
      (∀ e, U (vertProj (x e)) = 0) ∧
      (∀ e z, z ∈ N e ↔ ∀ v : P.Crossing → Fin 2, (planeCurve φ σ U H).picture
        (edgeTime (vertexIndex v) (vertexIndex v) 0) z = U (Complex.orthonormalBasisOneI.repr z) ∧
          (U (Complex.orthonormalBasisOneI.repr z) = 0 →
            z ∈ shadow '' A v (P.mirror.circleOf (mirrorState v) e))) ∧
      ∀ V : P.mirror.Edge → Set ℂ, (∀ e, IsOpen (V e)) → (∀ e, V e ⊆ N e) →
        (∀ e, {z ∈ V e | U (Complex.orthonormalBasisOneI.repr z) = 0}.Nonempty) →
          IsPlaneResolution (fun _ => o) P V
            (fun e => {z ∈ V e | U (Complex.orthonormalBasisOneI.repr z) = 0})
            (fun v => (planeCurve φ σ U H).picture (edgeTime (vertexIndex v) (vertexIndex v) 0))
            W := by
  set f := fun v : P.Crossing → Fin 2 =>
    (planeCurve φ σ U H).picture (edgeTime (vertexIndex v) (vertexIndex v) 0)
  set ρ := Complex.orthonormalBasisOneI.repr
  have hi := h.isChartSystem.isCrossingChart
  -- the circles of the pictures
  have hinj (v) : InjOn shadow (⋃ k, A v k) :=
    hA.iUnion_eq v ▸ hU.injOn_shadow h (vertexIndex_ne_two v)
  have hZ (v) : f v ⁻¹' {0} = shadow '' ⋃ k, A v k :=
    hA.iUnion_eq v ▸ hU.picture_preimage_zero h (vertexIndex_ne_two v)
  have hd (v) := pairwise_disjoint_shadow (hA.disjoint v) (hinj v)
  have hC (v) {C} : IsCircleOf (f v ⁻¹' {0}) C ↔ ∃ k, shadow '' A v k = C := by
    rw [hZ]
    exact isCircleOf_shadow_iff (hA.isJordanCurve v) (hA.disjoint v) (hinj v)
  have hx (v e) : shadow (x e) ∈ shadow '' A v (P.mirror.circleOf (mirrorState v) e) :=
    mem_image_of_mem _ (hA.point_mem v e)
  -- near the given points
  have hN (e) : ∀ᶠ z in 𝓝 (shadow (x e)), ∀ v, f v z = U (ρ z) ∧
      (U (ρ z) = 0 → z ∈ shadow '' A v (P.mirror.circleOf (mirrorState v) e)) := by
    refine eventually_all.2 fun v => ?_
    have h1 : ∀ i, vertProj (x e) ∉ tsupport (planeBend (φ i) (σ i)) := fun i hxi => by
      obtain ⟨p, -, hp⟩ := (hi i).exists_of_mem_tsupport _ hxi
      obtain ⟨r, hr⟩ := (hi i).exists_eq_apply hp.symm
      exact hA.point_notMem e i ⟨_, hr.symm⟩
    have h2 : Tendsto ρ (𝓝 (shadow (x e))) (𝓝 (vertProj (x e))) := by
      have h3 := ρ.continuous.tendsto (shadow (x e))
      rwa [shadow, LinearIsometryEquiv.apply_symm_apply] at h3
    have h3 := (hC v).2 ⟨P.mirror.circleOf (mirrorState v) e, rfl⟩
    filter_upwards [h2.eventually (planeCurve_eventuallyEq h1 _),
      h3.isClosed.isOpen_compl.mem_nhds fun h4 => h4.2 (hx v e)] with z hz hz'
    exact ⟨hz, fun h4 => by_contra fun h5 => hz' ⟨hz.trans h4, h5⟩⟩
  refine ⟨fun e => {z | ∀ v, f v z = U (ρ z) ∧
    (U (ρ z) = 0 → z ∈ shadow '' A v (P.mirror.circleOf (mirrorState v) e))}, fun i =>
      (fun p => ρ.symm (planeChart (φ i) p)) '' {p : ℝ × ℝ | 3 * (p.1 ^ 2 + p.2 ^ 2) ≤ 7 / 4}, hN,
    fun e => ?_, fun e z => .rfl, fun V hVo hVN hV => ?_⟩
  · have h1 : shadow (x e) ∈ f 0 ⁻¹' {0} :=
      hZ 0 ▸ image_mono (subset_iUnion (A 0) _) (hx 0 e)
    have h2 := ((hN e).self_of_nhds 0).1.symm.trans h1
    rwa [shadow, LinearIsometryEquiv.apply_symm_apply] at h2
  set S := fun e => {z ∈ V e | U (ρ z) = 0}
  have hS0 (v e) : S e ⊆ shadow '' A v (P.mirror.circleOf (mirrorState v) e) := fun z hz =>
    (hVN e hz.1 v).2 hz.2
  have hSk {v e k} (h1 : S e ⊆ shadow '' A v k) : k = P.mirror.circleOf (mirrorState v) e := by
    by_contra h2
    obtain ⟨z, hz⟩ := hV e
    exact (hd v h2).le_bot ⟨h1 hz, hS0 v e hz⟩
  have hW (i) : Continuous fun p => ρ.symm (planeChart (φ i) p) :=
    ρ.symm.continuous.comp (hi i).contDiff_planeChart.continuous
  refine
    { isPicture := fun v => hU.isPicture h (vertexIndex_ne_two v) (hA.isJordanCurve v)
        (hA.disjoint v) (hA.iUnion_eq v) hR
      areMarked := fun v => ?_
      circleOf_eq_iff := fun v e e' => ?_
      isClosed := fun i => (isConnected_disc.1.image (hW i)).isClosed
      isPreconnected := fun i => isConnected_disc.2.image _ (hW i).continuousOn
      le_or_le := fun u i hu => ?_
      eqOn := fun u i hu z hz => ?_
      subset_or_subset := fun v i C hC' => ?_ }
  · refine ⟨hVo, hV, fun e => ?_, fun e => ⟨_, (hC v).2 ⟨_, rfl⟩, hS0 v e⟩,
      fun h1 => ?_⟩
    · ext z
      exact ⟨fun hz => ⟨hz.2, (hVN e hz.2 v).1.symm.trans hz.1⟩,
        fun hz => ⟨(hVN e hz.1 v).1.trans hz.2, hz.1⟩⟩
    · obtain ⟨k, rfl⟩ := (hC v).1 h1
      obtain ⟨e, rfl⟩ := P.mirror.circleOf_surjective (mirrorState v) k
      exact ⟨e, hS0 v e⟩
  · constructor
    · intro h1
      exact ⟨_, (hC v).2 ⟨_, rfl⟩, union_subset (hS0 v e) (h1 ▸ hS0 v e')⟩
    · rintro ⟨C, hC', h1⟩
      obtain ⟨k, rfl⟩ := (hC v).1 hC'
      rw [union_subset_iff] at h1
      exact (hSk h1.1).symm.trans (hSk h1.2)
  · have h1 (z) : ∃ b : ℝ, 0 ≤ b ∧ f (Function.update u i 1) z = f u z - 2 * (σ i * b) := by
      obtain ⟨b, hb, h1⟩ := exists_planeBend_eq (hi i) (σ i) (ρ z)
      exact ⟨b, hb, h1 ▸ picture_update u i hu z⟩
    rcases sq_eq_one_iff.1 (h.sq_eq_one i) with h2 | h2
    · refine .inl fun z => ?_
      obtain ⟨b, hb, h3⟩ := h1 z
      rw [h3, h2]
      linarith
    · refine .inr fun z => ?_
      obtain ⟨b, hb, h3⟩ := h1 z
      rw [h3, h2]
      linarith
  · have h1 : planeBend (φ i) (σ i) (ρ z) = 0 := image_eq_zero_of_notMem_tsupport fun h1 => by
      obtain ⟨p, hp, h2⟩ := (hi i).exists_of_mem_tsupport _ h1
      exact hz ⟨p, hp, ρ.symm_apply_eq.2 h2⟩
    exact (picture_update u i hu z).trans (sub_eq_self.2 (by rw [h1, mul_zero]))
  · obtain ⟨k, rfl⟩ := (hC v).1 hC'
    refine or_iff_not_imp_left.2 fun h1 => ?_
    obtain ⟨_, ⟨p, hp, rfl⟩, q, -, hq⟩ := not_disjoint_iff.1 h1
    obtain ⟨r, hr⟩ := (hi i).exists_eq_apply (ρ.symm.injective hq).symm
    rw [hr] at hp
    obtain ⟨d, hd', rfl⟩ := hA.exists_cornerPoint_mem h.isChartSystem hp
    rcases hd' with rfl | rfl
    exacts [.inl (hS0 v _), .inr (hS0 v _)]

end IsPlaneBase

end FurtherProofs.SingularCube
