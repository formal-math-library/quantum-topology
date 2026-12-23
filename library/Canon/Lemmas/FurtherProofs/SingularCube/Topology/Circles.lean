/-
The components of a smoothed link and the circles of the smoothed diagram.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.ArcSystem
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.InnerArcs
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Pieces

/-!
# The components of a smoothed link

When all crossings of a link are smoothed, the components of the link that is left are the circles
of the smoothed diagram.

## Main results

* `FurtherProofs.SingularCube.IsArcSystem.exists_component`: the components are the circles.
* `FurtherProofs.SingularCube.IsArcSystem.exists_corners`: the darts, arcs and circles of the
  diagram in the smoothed links.
-/

open Set Topology Metric Diagram SingularInstanton
open scoped Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

variable {n : ℕ} {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {P : PD} {o : P.Orientation} {D : PlaneDiagram n} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ} {φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {turn : P.Crossing → ZMod 4} {R : P.Dart → Set (EuclideanSpace ℝ (Fin 3))}

/-- A point of the link on the sphere of a crossing is the point of a dart. -/
theorem exists_eq_cornerPoint_of_mem_carrier (hφ : IsChartSystem K φ) (turn : P.Crossing → ZMod 4)
    {c : P.Crossing} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ K.carrier)
    (hc : x ∈ φ c '' closedBall 0 1) (hx' : x ∉ φ c '' ball 0 1) :
    ∃ k, x = cornerPoint φ turn (c, k) := by
  obtain ⟨q, hq, rfl⟩ := hc
  have h1 : 1 ≤ ‖q‖ := not_lt.1 fun h1 => hx' (mem_image_of_mem _ (mem_ball_zero_iff.2 h1))
  have h2 : q ∈ longArcs := ((hφ.isCrossingChart c).mem_iff q).1 hx
  obtain ⟨b, hb⟩ := (mem_image_innerArcs_iff (φ := φ) (fun _ => 0) c (φ c q)).1
    ⟨q, ⟨(Knot.saddleTurn _).symm q, ⟨by simpa using hq,
      (saddleTurn_symm_mem_longArcs _ h1).2 h2⟩, LinearIsometryEquiv.apply_symm_apply _ q⟩, rfl⟩
  obtain ⟨k, -, hk⟩ := exists_eq_cornerPoint turn hb hx'
  exact ⟨k, hk⟩

namespace IsArcSystem

variable (hR : IsArcSystem D K comp φ turn R) (h : IsMarkedSystem o D K comp par φ)
include hR h

/-- A component without crossings meets no closed ball. -/
theorem notMem_closedBall {i : Fin n} (hi : ∀ t, D i t ∉ D.crossings) (t : ℝ) (c : P.Crossing) :
    K i t ∉ φ c '' closedBall 0 1 := fun hc => by
  obtain ⟨k, hk⟩ := exists_eq_cornerPoint_of_mem_carrier h.isChartSystem turn
    (mem_iUnion.2 ⟨i, mem_range_self t⟩) hc fun ht => by
      obtain ⟨a, b, e, ε, ht', hp⟩ := (h.isChartSystem.isCrossingChart c).exists_isPassage ht
      obtain ⟨u, -, hu⟩ := h.exists_mem_crossings hp (ht'.1.trans ht'.2).le
      exact hi u hu
  obtain ⟨s, hs⟩ := hR.subset_range _ (hR.cornerPoint_mem (c, k))
  obtain ⟨he, -⟩ := K.injective (hs.trans hk.symm)
  exact hi _ (he ▸ h.isMarking.mem_crossings (c, k))

/-- The pieces of a smoothed link: an arc between two balls with an arc in a ball at one of its
ends, and the components without crossings. -/
private def piece (φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (turn : P.Crossing → ZMod 4) (R : P.Dart → Set (EuclideanSpace ℝ (Fin 3)))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (ℓ : Fin P.loops → Fin n) (v : Fin P.numCrossings → Fin 2) :
    P.Dart ⊕ Fin P.loops → Set (EuclideanSpace ℝ (Fin 3)) :=
  Sum.elim (fun d => R d ∪ innerArc φ v d.1 (arcSide (v d.1) (d.2 - turn d.1)))
    fun l => range (K (ℓ l))

variable (hturn : IsTurn o K comp par φ turn)
include hturn

omit hturn in
/-- A point of a component without crossings lies on no arc of a crossing. -/
private theorem notMem_piece {i : Fin n} (hi : ∀ t, D i t ∉ D.crossings)
    {v : Fin P.numCrossings → Fin 2} {d : P.Dart} {t : ℝ} :
    K i t ∉ R d ∪ innerArc φ v d.1 (arcSide (v d.1) (d.2 - turn d.1)) := by
  have h1 : ∀ d, K i t ∉ R d := fun d ht => by
    obtain ⟨s, hs⟩ := hR.subset_range d ht
    exact hi _ ((K.injective hs).1 ▸ h.isMarking.mem_crossings d)
  rintro (ht | ht)
  · exact h1 d ht
  · obtain ⟨k, -, hk⟩ := exists_eq_cornerPoint turn ht fun hc =>
      hR.notMem_closedBall h hi t d.1 (image_mono ball_subset_closedBall hc)
    exact h1 (d.1, k) (hk ▸ hR.cornerPoint_mem _)

omit h in
/-- The circle of a dart whose arc between the balls meets an arc in a ball. -/
private theorem circleAt_eq {v : Fin P.numCrossings → Fin 2} {d d' : P.Dart}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ R d)
    (hx' : x ∈ innerArc φ v d'.1 (arcSide (v d'.1) (d'.2 - turn d'.1))) :
    circleAt v d = circleAt v d' := by
  obtain ⟨k, hk, rfl⟩ := exists_eq_cornerPoint turn hx' (hR.notMem_ball d x hx d'.1)
  have h1 := hR.eq_or_eq_edge d (d'.1, k) ⟨_, hx, hR.cornerPoint_mem _⟩
  have h2 := (hturn.arcSide_eq_iff v d'.1 d'.2 k).1 hk.symm
  have h3 : circleAt v (d'.1, k) = circleAt v d :=
    h1.elim (congrArg (circleAt v)) fun h1 =>
      (congrArg (circleAt v) h1).trans (P.mirror.dartCircle_edge _ d)
  exact h3.symm.trans (h2.elim (congrArg (circleAt v)) fun h2 =>
    (congrArg (circleAt v) h2).trans (P.mirror.dartCircle_smooth _ d'))

/-- **The components of a smoothed link are the circles of the smoothed diagram.** -/
theorem exists_component (ℓ : Fin P.loops ≃ {i : Fin n // ∀ t, D i t ∉ D.crossings})
    {v : Fin P.numCrossings → Fin 2} {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : L.carrier = smoothing K φ (vertexIndex v)) :
    ∃ F : P.mirror.Circle (mirrorState v) ≃ Fin m, (∀ d, R d ⊆ range (L (F (circleAt v d)))) ∧
      ∀ l, range (K (ℓ l)) ⊆ range (L (F (P.mirror.loopCircle (mirrorState v) l))) := by
  have hφ := h.isChartSystem
  let S := piece φ turn R K (fun l => ℓ l) v
  let lab : P.Dart ⊕ Fin P.loops → P.mirror.Circle (mirrorState v) :=
    Sum.elim (circleAt v) (P.mirror.loopCircle (mirrorState v))
  have hmem : ∀ d : P.Dart, cornerPoint φ turn d ∈ R d ∩
      innerArc φ v d.1 (arcSide (v d.1) (d.2 - turn d.1)) := fun d =>
    ⟨hR.cornerPoint_mem d, cornerPoint_mem_innerArc turn v d⟩
  have hinner : ∀ {d d' : P.Dart} {x}, x ∈ innerArc φ v d.1 (arcSide (v d.1) (d.2 - turn d.1)) →
      x ∈ innerArc φ v d'.1 (arcSide (v d'.1) (d'.2 - turn d'.1)) →
        circleAt v d = circleAt v d' := by
    rintro ⟨c, k⟩ ⟨c', k'⟩ x hx hx'
    obtain ⟨rfl, h1⟩ := hφ.eq_of_mem_innerArc hx hx'
    exact hR.circleAt_eq hturn (hR.cornerPoint_mem (c, k)) (h1 ▸ (hmem (c, k)).2)
  refine (exists_equiv_of_pieces L (S := S) (lab := lab) ?_ ?_ ?_ ?_ ?_ ?_).imp fun F hF =>
    ⟨fun d => subset_union_left.trans (hF (Sum.inl d)), fun l => hF (Sum.inr l)⟩
  · rintro (d | l)
    · exact ((hR.isCompact d).union (hφ.isCompact_innerArc v _ _).1).isClosed
    · exact (K.isCompact_range _).isClosed
  · rintro (d | l)
    · exact (hR.isConnected d).union ⟨_, hmem d⟩ (hφ.isCompact_innerArc v _ _).2
    · exact K.isConnected_range _
  · rw [hL]
    ext x
    rw [mem_iUnion]
    constructor
    · rintro (⟨hx, hx'⟩ | hx)
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
        by_cases hi : ∀ t, D i t ∉ D.crossings
        · exact ⟨Sum.inr (ℓ.symm ⟨i, hi⟩), t, by simp⟩
        · push Not at hi
          obtain ⟨t', ht'⟩ := hi
          obtain ⟨d, hd⟩ := hR.exists_mem i t t' (fun c hc => hx' (mem_iUnion.2 ⟨c, hc⟩)) ht'
          exact ⟨Sum.inl d, Or.inl hd⟩
      · obtain ⟨c, hc⟩ := mem_iUnion.1 hx
        obtain ⟨b, hb⟩ := (mem_image_innerArcs_iff v c x).1 hc
        obtain ⟨y, hy, -⟩ := exists_eq_cornerVertex (v c) b (one_pow 2)
        refine ⟨Sum.inl (c, y + turn c), Or.inr ?_⟩
        rwa [add_sub_cancel_right, hy]
    · rintro ⟨d | l, hx⟩
      · rcases hx with hx | hx
        · refine Or.inl ⟨?_, fun hx' => ?_⟩
          · obtain ⟨t, rfl⟩ := hR.subset_range d hx
            exact mem_iUnion.2 ⟨_, mem_range_self t⟩
          · obtain ⟨c, hc⟩ := mem_iUnion.1 hx'
            exact hR.notMem_ball d x hx c hc
        · exact Or.inr (mem_iUnion.2 ⟨d.1, (mem_image_innerArcs_iff v d.1 x).2 ⟨_, hx⟩⟩)
      · obtain ⟨t, rfl⟩ := hx
        refine Or.inl ⟨mem_iUnion.2 ⟨_, mem_range_self t⟩, fun hx' => ?_⟩
        obtain ⟨c, hc⟩ := mem_iUnion.1 hx'
        exact hR.notMem_closedBall h (ℓ l).2 t c (image_mono ball_subset_closedBall hc)
  · intro C
    rcases P.mirror.exists_eq_dartCircle_or_eq_loopCircle (mirrorState v) C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    exacts [⟨Sum.inl d, rfl⟩, ⟨Sum.inr l, rfl⟩]
  · rintro (d | l) (d' | l') ⟨x, hx, hx'⟩
    · rcases hx with hx | hx <;> rcases hx' with hx' | hx'
      · rcases hR.eq_or_eq_edge d d' ⟨x, hx, hx'⟩ with rfl | rfl
        · rfl
        · exact (P.mirror.dartCircle_edge _ d).symm
      · exact hR.circleAt_eq hturn hx hx'
      · exact (hR.circleAt_eq hturn hx' hx).symm
      · exact hinner hx hx'
    · obtain ⟨t, rfl⟩ := hx'
      exact absurd hx (hR.notMem_piece h (ℓ l').2)
    · obtain ⟨t, rfl⟩ := hx
      exact absurd hx' (hR.notMem_piece h (ℓ l).2)
    · obtain ⟨t, rfl⟩ := hx
      obtain ⟨s, hs⟩ := hx'
      rw [ℓ.injective (Subtype.ext (K.injective hs).1)]
  · intro f hf
    have hsmooth : ∀ d : P.Dart, f (Sum.inl d) =
        f (Sum.inl (P.mirror.smooth (mirrorState v) d)) := by
      rintro ⟨c, k⟩
      obtain ⟨k', hk'⟩ : ∃ k', (c, k') = P.mirror.smooth (mirrorState v) (c, k) := by
        unfold PD.smooth
        split <;> exact ⟨_, rfl⟩
      have h1 := (hturn.arcSide_eq_iff v c k k').2 (Or.inr hk')
      exact (hf (Sum.inl (c, k)) (Sum.inl (c, k'))
        ⟨_, Or.inr (hmem (c, k)).2, Or.inr (h1 ▸ (hmem (c, k)).2)⟩).trans
          (congrArg (fun d => f (Sum.inl d)) hk')
    have hd : ∀ d d' : P.Dart, StateCircles.circleSetoid P.mirror.edge
        (P.mirror.smooth (mirrorState v)) d d' → f (Sum.inl d) = f (Sum.inl d') := fun d d' hd =>
      StateCircles.circleSetoid_le (r := Setoid.ker fun d : P.Dart => f (Sum.inl d))
        (fun d => hf _ _ ⟨_, Or.inl (hR.cornerPoint_mem d),
          Or.inl (hR.apply_edge d ▸ hR.cornerPoint_mem d)⟩) hsmooth hd
    rintro (d | l) (d' | l') hl
    · exact hd d d' ((P.mirror.dartCircle_eq_iff_circleSetoid _ _ _).1 hl)
    · exact absurd hl (P.mirror.dartCircle_ne_loopCircle _ _ _)
    · exact absurd hl.symm (P.mirror.dartCircle_ne_loopCircle _ _ _)
    · rw [P.mirror.loopCircle_injective _ hl]

/-- **The darts, arcs and circles of the diagram in the smoothed links**, with given points on the
arcs. -/
theorem exists_corners (ℓ : Fin P.loops ≃ {i : Fin n // ∀ t, D i t ∉ D.crossings})
    {m : (P.Crossing → ZMod 3) → ℕ}
    {link : ∀ v, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m v)}
    (hlink : ∀ v, (link v).carrier = smoothing K φ v)
    {y : P.mirror.Edge → EuclideanSpace ℝ (Fin 3)} (hy : ∀ e c, y e ∉ φ c '' closedBall 0 1)
    (hyR : ∀ d, y (P.mirror.edgeOf d) ∈ R d) (hyl : ∀ l, y (Sum.inr l) ∈ range (K (ℓ l))) :
    ∃ C : Corners P link φ, C.point = y := by
  choose F hF hF' using fun v : Fin P.numCrossings → Fin 2 =>
    hR.exists_component h hturn ℓ (link (vertexIndex v)) (hlink (vertexIndex v))
  refine ⟨⟨turn, y, hy, F, fun v d => hF v d (hR.cornerPoint_mem d), ?_⟩, rfl⟩
  rintro v (q | l)
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    exact hF v d (hyR d)
  · exact hF' v l (hyl l)

end IsArcSystem

end FurtherProofs.SingularCube
