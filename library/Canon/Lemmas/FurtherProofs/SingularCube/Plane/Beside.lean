/-
A diagram beside a circle, over the plane.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Resolution
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.PlanarProjection
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SmallLoop

/-!
# A diagram beside a circle, over the plane

In the planar cube of a diagram with one more circle the circle stands still.  Without it the links
are those of the diagram, and the surface over the plane on which they lie can be pushed under the
circle and under a disk across it.

## Main results

* `FurtherProofs.SingularCube.AreCircles.exists_of_addLoop`
* `FurtherProofs.SingularCube.IsPlaneBase.exists_forall_lt`
* `FurtherProofs.SingularCube.PlanarCube.exists_isColouredSystem_of_addLoop`
-/

open Set Filter Topology Diagram Metric SingularInstanton Jordan
open scoped ContDiff Manifold

noncomputable section

/-- The sublink off a union of components. -/
theorem Knot.Link.exists_carrier_sublink_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ} (L : Knot.Link I M n) {A : Set M} (hA : IsClosed A)
    (hA' : IsClosed (L.carrier \ A)) :
    ∃ (m : ℕ) (f : Fin m ↪ Fin n), (L.sublink f).carrier = L.carrier \ A := by
  classical
  let e := Fintype.equivFin {k // ¬(range (L k) ∩ A).Nonempty}
  refine ⟨_, e.symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h
    exact ⟨mem_iUnion.2 ⟨_, mem_range_self t⟩, fun h => (e.symm j).2 ⟨_, mem_range_self t, h⟩⟩
  · rintro ⟨h, h'⟩
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 h
    have hk : ¬(range (L k) ∩ A).Nonempty := fun h1 => h'
      (FurtherProofs.SingularCube.subset_of_isPreconnected
        (isPreconnected_range (L.contMDiff k).continuous) (subset_iUnion (fun k => range (L k)) k)
          hA hA' h1 (mem_range_self t))
    refine mem_iUnion.2 ⟨e ⟨k, hk⟩, t, ?_⟩
    change L (e.symm (e ⟨k, hk⟩)) t = _
    rw [Equiv.symm_apply_apply]

namespace FurtherProofs.SingularCube

/-- The links of a planar cube. -/
theorem PlanarCube.areCircles {P : PD} {p : P.mirror.Edge} (C : PlanarCube P p) :
    AreCircles (C.link fun _ => 2) C.chart C.corners.turn C.corners.point
      fun v k => range (C.link (vertexIndex v) (C.corners.component v k)) where
  isJordanCurve v k := ⟨_, (Knot.Link.contMDiff_toCircle _ _).continuous,
    Knot.Link.injective_toCircle _ _, Knot.Link.range_toCircle _ _⟩
  iUnion_eq v := ((C.corners.component v).surjective.iUnion_comp
    fun k => range (C.link (vertexIndex v) k)).trans (C.carrier_eq _)
  disjoint v k l hkl := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hkl ((C.corners.component v).injective ((C.link _).injective ht).1.symm)
  corner_mem := C.corners.corner_mem
  point_mem := C.corners.point_mem
  point_notMem := C.point_notMem

/-- **A diagram beside a circle.**  The circle stands still while the crossings are resolved. -/
theorem AreCircles.exists_of_addLoop {P : PD} {n : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {turn : P.Crossing → ZMod 4} {x : P.addLoop.mirror.Edge → EuclideanSpace ℝ (Fin 3)}
    {A : ∀ v : P.Crossing → Fin 2, P.addLoop.mirror.Circle (mirrorState v) →
      Set (EuclideanSpace ℝ (Fin 3))}
    (hA : AreCircles (P := P.addLoop) K φ turn x A) (hφ : IsChartSystem K φ) :
    ∃ (L₀ : Set (EuclideanSpace ℝ (Fin 3))) (m : ℕ)
      (K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (A' : ∀ v : P.Crossing → Fin 2, P.mirror.Circle (mirrorState v) →
        Set (EuclideanSpace ℝ (Fin 3))),
      (∀ v, A v (P.addLoop.mirror.circleOf (mirrorState v) (Sum.inr (Fin.last _))) = L₀) ∧
      (∀ i, Disjoint L₀ (range (φ i))) ∧ K'.carrier = K.carrier \ L₀ ∧ IsChartSystem K' φ ∧
      (∀ v, smoothing K' φ v = smoothing K φ v \ L₀) ∧
      AreCircles K' φ turn (fun e => x (Sum.map id Fin.castSucc e)) A' ∧
      ∀ v e, A' v (P.mirror.circleOf (mirrorState v) e) =
        A v (P.addLoop.mirror.circleOf (mirrorState v) (Sum.map id Fin.castSucc e)) := by
  choose E hE0 hE using fun v : P.Crossing → Fin 2 => exists_circleEquiv P.mirror (mirrorState v)
  have hd (v) (i : P.Crossing) : Disjoint
      (A v (P.addLoop.mirror.circleOf (mirrorState v) (Sum.inr (Fin.last _)))) (range (φ i)) := by
    refine disjoint_left.2 ?_
    rintro _ h ⟨q, rfl⟩
    obtain ⟨d, -, hd⟩ := hA.exists_cornerPoint_mem hφ h
    exact Option.some_ne_none _ ((hE v (P.mirror.edgeOf (i, d))).symm.trans
      ((congrArg (E v).symm hd).symm.trans (hE0 v)))
  -- the circle is the same in all resolutions
  have hoff {v : P.Crossing → ZMod 3} {y} (hy : ∀ i, y ∉ range (φ i)) :
      y ∈ smoothing K φ v ↔ y ∈ K.carrier :=
    mem_smoothing_iff_of_forall_ne (fun i q h => hy i ⟨q, h⟩) v
  have hcl (v k) : IsClosed (A v k) :=
    (isCompact_of_isJordanCurve (hA.isJordanCurve v k)).1.isClosed
  have hle (v w) : A v (P.addLoop.mirror.circleOf (mirrorState v) (Sum.inr (Fin.last _))) ⊆
      A w (P.addLoop.mirror.circleOf (mirrorState w) (Sum.inr (Fin.last _))) := by
    refine subset_of_isPreconnected (Z := ⋃ k, A w k)
      (isCompact_of_isJordanCurve (hA.isJordanCurve v _)).2 (fun y hy => ?_) (hcl w _)
      (isClosed_iUnion_sdiff (hcl w) (hA.disjoint w) _) ⟨_, hA.point_mem v _, hA.point_mem w _⟩
    have h1 (i : P.Crossing) : y ∉ range (φ i) := disjoint_left.1 (hd v i) hy
    have h2 : y ∈ smoothing K φ (vertexIndex v) := hA.iUnion_eq v ▸ mem_iUnion_of_mem _ hy
    exact (Set.ext_iff.1 (hA.iUnion_eq w) y).2 ((hoff h1).2 ((hoff h1).1 h2))
  set L₀ := A 0 (P.addLoop.mirror.circleOf (mirrorState 0) (Sum.inr (Fin.last _)))
  have hL₀ (v) : A v (P.addLoop.mirror.circleOf (mirrorState v) (Sum.inr (Fin.last _))) = L₀ :=
    (hle v 0).antisymm (hle 0 v)
  have hU (v : P.Crossing → Fin 2) : ⋃ k, A v k = smoothing K φ (vertexIndex v) := hA.iUnion_eq v
  have hcl' : IsClosed (K.carrier \ L₀) := by
    have h1 : K.carrier \ L₀ = ((⋃ k, A 0 k) \ L₀) \ (⋃ i, φ i '' ball 0 2) ∪
        K.carrier ∩ ⋃ i, φ i '' closedBall 0 2 := by
      ext y
      have h1 : y ∈ (⋃ i, φ i '' closedBall 0 2) → y ∉ L₀ := fun h hy => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hd 0 i) hy (image_subset_range _ _ hi)
      by_cases hy : y ∈ ⋃ i, φ i '' ball 0 2
      · have h2 := iUnion_mono (fun i => image_mono (f := φ i) ball_subset_closedBall) hy
        exact ⟨fun h => .inr ⟨h.1, h2⟩, fun h => ⟨(h.resolve_left fun h => h.2 hy).1, h1 h2⟩⟩
      · have h2 : y ∈ ⋃ k, A 0 k ↔ y ∈ K.carrier := by
          rw [hU]
          exact mem_smoothing_iff_of_notMem _ fun h => hy (iUnion_mono (fun i =>
            image_mono (closedBall_subset_ball one_lt_two)) h)
        exact ⟨fun h => .inl ⟨⟨h2.2 h.1, h.2⟩, hy⟩, fun h => h.elim (fun h => ⟨h2.1 h.1.1, h.1.2⟩)
          fun h => ⟨h.1, h1 h.2⟩⟩
    rw [h1]
    exact ((isClosed_iUnion_sdiff (hcl 0) (hA.disjoint 0) _).sdiff (isOpen_iUnion fun i =>
      (hφ.isCrossingChart i).isOpenMap _ isOpen_ball)).union (K.isCompact_carrier.isClosed.inter
        (isClosed_iUnion_of_finite fun i => ((isCompact_closedBall _ _).image
          (hφ.isCrossingChart i).isOrientedBall.1.continuous).isClosed))
  obtain ⟨m, f, hf⟩ := K.exists_carrier_sublink_eq (hcl 0 _) hcl'
  have hK' (v) : smoothing (K.sublink f) φ v = smoothing K φ v \ L₀ := by
    have h1 : Disjoint L₀
        (⋃ i, φ i '' (Knot.saddleTurn (v i) '' InstantonFloer.CubeExample.innerArcs)) :=
      disjoint_iUnion_right.2 fun i => (hd 0 i).mono_right (image_subset_range _ _)
    rw [smoothing, smoothing, hf, union_sdiff_distrib, h1.symm.sdiff_eq_left, sdiff_sdiff_comm]
  refine ⟨L₀, m, K.sublink f, fun v k => A v (E v (some k)), hL₀, hd 0, hf, ⟨fun i =>
    ⟨(hφ.isCrossingChart i).toIsColumnChart, fun q => ?_⟩, hφ.eq_of_vertProj⟩, hK',
    ⟨fun v k => hA.isJordanCurve v _, fun v => ?_, fun v k l hkl => hA.disjoint v ?_,
    fun v d => ?_, fun v e => ?_, fun e i => hA.point_notMem _ i⟩,
    fun v e => congrArg (A v) ((Equiv.symm_apply_eq _).1 (hE v e)).symm⟩
  · rw [hf, ← (hφ.isCrossingChart i).mem_iff]
    exact ⟨And.left, fun h => ⟨h, disjoint_right.1 (hd 0 i) (mem_range_self q)⟩⟩
  · rw [hK', ← hU]
    ext y
    constructor
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      refine ⟨mem_iUnion_of_mem _ hk, fun h => ?_⟩
      rw [← hL₀ v] at h
      refine disjoint_left.1 (hA.disjoint v fun h1 => ?_) hk h
      exact Option.some_ne_none _ (((E v).symm_apply_eq.2 h1.symm).symm.trans (hE0 v))
    · rintro ⟨h, h'⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      obtain ⟨k, rfl⟩ := (E v).surjective k
      rcases k with _ | k
      · rw [← hL₀ v] at h'
        exact (h' ((Equiv.symm_apply_eq _).1 (hE0 v) ▸ hk)).elim
      · exact mem_iUnion_of_mem k hk
  · exact fun h => hkl (Option.some_injective _ ((E v).injective h))
  · exact (Equiv.symm_apply_eq _).1 (hE v (P.mirror.edgeOf d)) ▸ hA.corner_mem v d
  · exact (Equiv.symm_apply_eq _).1 (hE v e) ▸ hA.point_mem v _

section Height

variable {n : ℕ} {ι : Type*} [Finite ι] {D : PlaneDiagram n}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {c : EuclideanSpace ℝ (Fin 2) → Bool}
  {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {σ : ι → ℝ}
  {U H : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- **The height can be lowered** under a compact set that lies over other points of the plane than
the diagram and the charts. -/
theorem IsPlaneBase.exists_forall_lt (h : IsColouredSystem D K c φ σ)
    (hU : IsPlaneBase D K c φ σ U H) {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : IsCompact Q)
    (hD : ∀ q ∈ Q, ∀ j s, D j s ≠ vertProj q)
    (hφ : ∀ q ∈ Q, vertProj q ∉ ⋃ i, planeChart (φ i) '' closedBall 0 2) :
    ∃ H', IsPlaneBase D K c φ σ U H' ∧ ∀ q ∈ Q, H' (vertProj q) < q 2 := by
  obtain ⟨R, e, he, hR⟩ := hU.exists_far
  have hQ' : IsCompact (vertProjL '' Q) := hQ.image vertProjL.continuous
  obtain ⟨R', -, hR'⟩ := hQ'.isBounded.subset_ball_lt 0 0
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | (∃ j t, D j t = x) ∨ x ∈ ⋃ i, planeChart (φ i) '' closedBall 0 2 ∨ R' ≤ ‖x‖}
  have hS : IsClosed S := (isClosed_diagram D).union (h.isClosed_iUnion_planeChart.union
    (isClosed_le continuous_const continuous_norm))
  have hd : Disjoint S (vertProjL '' Q) := by
    refine disjoint_right.2 ?_
    rintro _ ⟨q, hq, rfl⟩ (⟨j, t, h1⟩ | h1 | h1)
    · exact hD q hq j t h1
    · exact hφ q hq h1
    · exact (mem_ball_zero_iff.1 (hR' (mem_image_of_mem _ hq))).not_ge h1
  obtain ⟨g, hg0, hg1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (n := ⊤) hS hQ'.isClosed hd
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (f := fun q => H (vertProjL q) - q 2)
    ((hU.contDiff_height.continuous.comp vertProjL.continuous).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).continuousOn
  have h0 {x} (hx : x ∈ S) : H x - (M + 1) * g x = H x := by
    rw [hg0 hx]
    simp
  refine ⟨fun x => H x - (M + 1) * g x, { hU with
    contDiff_height := hU.contDiff_height.sub (contDiff_const.mul g.contMDiff.contDiff)
    height_planeChart := fun i p hp => (h0 (.inr (.inl (mem_iUnion.2 ⟨i, p, hp, rfl⟩)))).trans
      (hU.height_planeChart i p hp)
    height_apply := fun j s hs => (h0 (.inl ⟨j, s, rfl⟩)).trans (hU.height_apply j s hs)
    exists_far := ⟨max R R', e, he, fun x hx => ⟨(hR x ((le_max_left _ _).trans hx)).1,
      (h0 (.inr (.inr ((le_max_right _ _).trans hx)))).trans
        (hR x ((le_max_left _ _).trans hx)).2⟩⟩ }, fun q hq => ?_⟩
  have h1 := (le_abs_self _).trans (hM q hq)
  have h2 : g (vertProj q) = 1 := hg1 (mem_image_of_mem vertProjL hq)
  rw [vertProjL_apply] at h1
  dsimp only
  rw [h2, mul_one]
  linarith

end Height

/-- **A diagram beside a circle, over the plane.**  The circle and the disk across it lie over other
points of the plane than the diagram. -/
theorem PlanarCube.exists_isColouredSystem_of_addLoop {P : PD}
    (C : PlanarCube P.addLoop (Sum.inr (Fin.last _))) :
    ∃ (L₀ : Set (EuclideanSpace ℝ (Fin 3))) (m : ℕ)
      (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (A : ∀ v : P.Crossing → Fin 2, P.mirror.Circle (mirrorState v) →
        Set (EuclideanSpace ℝ (Fin 3))) (D : PlaneDiagram m) (c : EuclideanSpace ℝ (Fin 2) → Bool)
      (σ : P.Crossing → ℝ), IsColouredSystem D K c C.chart σ ∧
      AreCircles (P := P) K C.chart C.corners.turn
        (fun e : P.mirror.Edge => C.corners.point (Sum.map id Fin.castSucc e)) A ∧
      (∀ v e, A v (P.mirror.circleOf (mirrorState v) e) =
        C.circle v (Sum.map id Fin.castSucc e)) ∧
      (∀ v, C.circle v (Sum.inr (Fin.last _)) = L₀) ∧
      (∀ v : P.Crossing → ZMod 3, (C.link v).carrier = smoothing K C.chart v ∪ L₀) ∧
      (∀ q, C.strand q ∈ L₀ ↔ q 0 = 0 ∧ q 2 = 0) ∧
      ∀ q ∈ L₀ ∪ crossDisk C.strand '' closedBall 0 1, (∀ j s, D j s ≠ vertProj q) ∧
        ∀ i, vertProj q ∉ range (planeChart (C.chart i)) := by
  have hφ := C.isChartSystem
  obtain ⟨L₀, m, K, A, hL₀, hd, hK, hφ', hsm, hA, hAC⟩ :=
    C.areCircles.exists_of_addLoop (P := P) hφ
  have h0 := hL₀ 0
  have hcl : IsCompact L₀ := h0 ▸ Knot.Link.isCompact_range_component _ _
  have hsub (v) : L₀ ⊆ (C.link v).carrier := by
    intro y hy
    rw [C.carrier_eq v]
    have h1 (i : P.Crossing) (q) : C.chart i q ≠ y := fun h => disjoint_left.1 (hd i) hy ⟨q, h⟩
    have h2 : y ∈ (C.link (vertexIndex 0)).carrier := by
      rw [← h0] at hy
      exact mem_iUnion_of_mem _ hy
    rw [C.carrier_eq] at h2
    exact (mem_smoothing_iff_of_forall_ne h1 _).2 ((mem_smoothing_iff_of_forall_ne h1 _).1 h2)
  have hsm (v : P.Crossing → ZMod 3) : smoothing K C.chart v = (C.link v).carrier \ L₀ :=
    (hsm v).trans (congrArg (· \ L₀) (C.carrier_eq v).symm)
  have hcar (v : P.Crossing → ZMod 3) : (C.link v).carrier = smoothing K C.chart v ∪ L₀ := by
    rw [hsm, sdiff_union_of_subset (hsub v)]
  have h01 (v : P.Crossing → Fin 2) (i) : vertexIndex v i ≠ 2 := by
    have h1 : ∀ j : Fin 2, ((j : ℕ) : ZMod 3) ≠ 2 := by decide
    exact h1 (v i)
  -- the diagram without the circle
  obtain ⟨D, c, σ, h⟩ : ∃ D c σ, IsColouredSystem D K c C.chart σ := by
    set L := C.link (vertexIndex (0 : P.Crossing → Fin 2))
    have h1 : IsClosed (L.carrier \ L₀) := ((hA.iUnion_eq 0).trans (hsm (vertexIndex 0))) ▸
      isClosed_iUnion_of_finite fun k =>
        (isCompact_of_isJordanCurve (hA.isJordanCurve 0 k)).1.isClosed
    obtain ⟨k, f, hf⟩ := L.exists_carrier_sublink_eq hcl.isClosed h1
    obtain ⟨D, hD, h⟩ := hφ'.exists_isProjectionOf (hf.trans (hsm (vertexIndex 0)).symm)
      ((C.injOn_vertProj _ (h01 0)).mono (hf ▸ sdiff_subset)) fun j s =>
        C.vertProj_deriv_ne_zero _ (h01 0) (f j) s
    exact ⟨D, hφ'.exists_isColouredSystem hD h⟩
  have hst (q) : C.strand q ∈ L₀ ↔ q 0 = 0 ∧ q 2 = 0 := by
    refine ⟨fun hq => (C.isStrandChart_link 0).mem_iff q |>.1 (hsub 0 hq), fun hq => ?_⟩
    have h3 : range (fun u : ℝ => C.strand !₂[0, u, 0]) ⊆ L₀ := by
      refine subset_of_isPreconnected (Z := (C.link fun _ => 2).carrier) (isPreconnected_range ?_)
        ?_ hcl.isClosed (hK ▸ K.isCompact_carrier.isClosed) ⟨C.strand 0, ⟨0, ?_⟩, ?_⟩
      · exact C.isStrandChart.isOrientedBall.1.continuous.comp (by fun_prop)
      · rintro _ ⟨u, rfl⟩
        exact (C.isStrandChart.mem_iff _).2 ⟨rfl, rfl⟩
      · exact congrArg C.strand (by ext k; fin_cases k <;> rfl)
      · exact h0 ▸ C.strand_mem 0
    refine h3 ⟨q 1, congrArg C.strand ?_⟩
    ext k
    fin_cases k
    exacts [hq.1.symm, rfl, hq.2.symm]
  refine ⟨L₀, m, K, A, D, c, σ, h, hA, hAC, hL₀, hcar, hst, fun q hq =>
    ⟨fun j s hjs => ?_, fun i hi => ?_⟩⟩
  · have hy : K j s ∈ (C.link fun _ => 2).carrier \ L₀ :=
      hK ▸ mem_iUnion_of_mem j (mem_range_self s)
    rw [h.isProjectionOf.1] at hjs
    rcases hq with hq | ⟨w, -, rfl⟩
    · by_cases hi : ∃ i, K j s ∈ range (C.chart i)
      · obtain ⟨i, p, hp⟩ := hi
        rw [← hp] at hjs
        obtain ⟨t, ht⟩ := (hφ.isCrossingChart i).toIsColumnChart.exists_apply_eq hjs
        exact disjoint_left.1 (hd i) hq ⟨_, ht⟩
      · push Not at hi
        have h1 : K j s ∈ (C.link (vertexIndex (0 : P.Crossing → Fin 2))).carrier := by
          rw [C.carrier_eq]
          exact (mem_smoothing_iff_of_forall_ne (fun i q h => hi i ⟨q, h⟩) _).2 hy.1
        exact hy.2 (C.injOn_vertProj _ (h01 0) h1 (hsub _ hq) hjs ▸ hq)
    · obtain ⟨t, ht⟩ := C.isStrandChart.toIsColumnChart.exists_apply_eq hjs.symm
      exact hy.2 (ht ▸ (hst _).2 ((C.isStrandChart.mem_iff _).1 (ht ▸ hy.1)))
  · obtain ⟨p, hp⟩ := hi
    obtain ⟨r, hr⟩ := (hφ.isCrossingChart i).exists_eq_apply hp.symm
    rcases hq with hq | ⟨w, -, rfl⟩
    · exact disjoint_left.1 (hd i) hq ⟨_, hr.symm⟩
    · exact disjoint_left.1 (C.disjoint_range i) (mem_range_self _) ⟨_, hr.symm⟩

end FurtherProofs.SingularCube
