/-
Component-preserving mutation, stated with the arcs of the two tangles.
-/
import Canon.Khovanov.Mutation.ComponentPreserving
import Canon.Lemmas.Covering.EquivariantPush
import Canon.Lemmas.FurtherTheory.Mutation.Arcs

/-!
# The arcs of a component-preserving mutation

The sphere of a mutation cuts a link into arcs inside the ball and arcs outside.  The definition
`KhovanovB.Wehrli.TurnKeepsComponents` speaks of the four points at which the link is cut.  It says
that an inner arc and an outer arc make up a component of the link exactly when the turned inner arc
and the outer arc make up a component of the turned link.

An inner and an outer arc make up a component exactly when they have the same ends
(`KhovanovB.Wehrli.IsCut.exists_range_eq_iff`), so that both conditions are read off the way in
which the arcs join the four points.

## Main definitions and results

* `KhovanovB.Wehrli.innerArc L φ p`, `KhovanovB.Wehrli.outerArc L φ p`: the arcs at the point `p`.
* `KhovanovB.Wehrli.turned φ a S`: the image of an arc `S` under the half turn.
* `KhovanovB.Wehrli.turnKeepsComponents_iff_arcs`
* `KhovanovB.Wehrli.isComponentPreservingMutant_iff_arcs`
-/

open FurtherTheory Knot Metric Set
open scoped Manifold

noncomputable section

namespace KhovanovB.Wehrli

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The arc of the link inside the closed ball that starts at the point `p` of the sphere. -/
def innerArc (L : Link (𝓡 3) M n) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (p : EuclideanSpace ℝ (Fin 3)) : Set M :=
  connectedComponentIn (L.carrier ∩ φ '' closedBall 0 1) (φ p)

/-- The arc of the link outside the open ball that starts at the point `p` of the sphere. -/
def outerArc (L : Link (𝓡 3) M n) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (p : EuclideanSpace ℝ (Fin 3)) : Set M :=
  connectedComponentIn (L.carrier \ φ '' ball 0 1) (φ p)

/-- The image of a set `S` under the half turn about the `a`-th axis in the coordinates `φ`. -/
def turned (φ : EuclideanSpace ℝ (Fin 3) → M) (a : Fin 3) (S : Set M) : Set M :=
  (fun x => φ (halfTurn a x)) '' (φ ⁻¹' S)

/-! ### The half turn and the four points -/

/-- A half turn is its own inverse. -/
theorem halfTurn_halfTurn (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    halfTurn a (halfTurn a x) = x := by
  rw [Link.halfTurn_eq_axisTurn, Link.halfTurn_eq_axisTurn, axisTurn_axisTurn]

/-- A half turn keeps the closed ball. -/
theorem halfTurn_mem_closedBall {a : Fin 3} {x : EuclideanSpace ℝ (Fin 3)} :
    halfTurn a x ∈ closedBall 0 1 ↔ x ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, Link.halfTurn_eq_axisTurn, Link.norm_axisTurn]

/-- A half turn permutes the four points. -/
theorem halfTurn_mem_points {a : Fin 3} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints) :
    halfTurn a p ∈ mutationPoints := by
  rw [← Link.range_wallPoint] at hp ⊢
  obtain ⟨k, rfl⟩ := hp
  exact ⟨axisPerm a k, by rw [Link.halfTurn_eq_axisTurn, axisTurn_wallPoint]⟩

/-- A half turn moves each of the four points, and the four points are two of them that it does not
exchange together with their images. -/
theorem halfTurn_cases {a : Fin 3} {p q r : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints)
    (hq : q ∈ mutationPoints) (hr : r ∈ mutationPoints) (h : r ≠ p) (h' : r ≠ halfTurn a p) :
    halfTurn a p ≠ p ∧ (q = p ∨ q = halfTurn a p ∨ q = r ∨ q = halfTurn a r) := by
  rw [← Link.range_wallPoint] at hp hq hr
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨l, rfl⟩ := hq
  obtain ⟨m, rfl⟩ := hr
  simp only [Link.halfTurn_eq_axisTurn, axisTurn_wallPoint, Link.wallPoint_injective.ne_iff,
    Link.wallPoint_injective.eq_iff] at h h' ⊢
  revert a k l m
  decide

/-! ### Arcs and components -/

variable {L L' : Link (𝓡 3) M n} {φ : EuclideanSpace ℝ (Fin 3) → M} {a : Fin 3}
  {p q : EuclideanSpace ℝ (Fin 3)}

/-- A connected part of a link that meets a component lies on it. -/
theorem subset_range_of_mem {S : Set M} (hS : IsPreconnected S) (hsub : S ⊆ L.carrier) {w : M}
    (hw : w ∈ S) {i : Fin n} (hi : w ∈ range (L i)) : S ⊆ range (L i) := by
  have := L.t2Space
  obtain ⟨j, hj⟩ := L.exists_subset_range_of_subset_carrier hS ⟨w, hw⟩ hsub
  obtain ⟨s, hs⟩ := hi
  obtain ⟨t, ht⟩ := hj hw
  obtain rfl := (L.injective (ht.trans hs.symm)).1
  exact hj

/-- An inner arc that meets a component lies on it. -/
theorem innerArc_subset_range {w : M} (hw : w ∈ innerArc L φ p) {i : Fin n}
    (hi : w ∈ range (L i)) : innerArc L φ p ⊆ range (L i) :=
  subset_range_of_mem isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans inter_subset_left) hw hi

/-- An outer arc that meets a component lies on it. -/
theorem outerArc_subset_range {w : M} (hw : w ∈ outerArc L φ p) {i : Fin n}
    (hi : w ∈ range (L i)) : outerArc L φ p ⊆ range (L i) :=
  subset_range_of_mem isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans sdiff_subset) hw hi

/-- Two inner arcs with a common point are equal. -/
theorem innerArc_eq {w : M} (hp : w ∈ innerArc L φ p) (hq : w ∈ innerArc L φ q) :
    innerArc L φ p = innerArc L φ q :=
  (connectedComponentIn_eq hp).trans (connectedComponentIn_eq hq).symm

/-- Two outer arcs with a common point are equal. -/
theorem outerArc_eq {w : M} (hp : w ∈ outerArc L φ p) (hq : w ∈ outerArc L φ q) :
    outerArc L φ p = outerArc L φ q :=
  (connectedComponentIn_eq hp).trans (connectedComponentIn_eq hq).symm

/-- The connected components of a closed set are closed. -/
theorem isClosed_connectedComponentIn {X : Type*} [TopologicalSpace X] {F : Set X}
    (hF : IsClosed F) (x : X) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · exact isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset F x) hF))
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- The sphere cuts the link in none but the four points, and at each of them an arc of the link
enters the open ball and an arc leaves the closed one. -/
structure IsCut (L : Link (𝓡 3) M n) (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  /-- The coordinates are continuous. -/
  continuous : Continuous φ
  /-- The coordinates are open. -/
  isOpenMap : IsOpenMap φ
  /-- The link meets the sphere in the four points only. -/
  mem_points : ∀ w ∈ L.carrier, w ∈ φ '' closedBall 0 1 → w ∉ φ '' ball 0 1 →
    w ∈ φ '' mutationPoints
  /-- The inner arc at one of the four points enters the open ball. -/
  inner : ∀ m ∈ mutationPoints, φ m ∈ innerArc L φ m ∧ ∃ w ∈ innerArc L φ m, w ∈ φ '' ball 0 1
  /-- The outer arc at one of the four points leaves the closed ball. -/
  outer : ∀ m ∈ mutationPoints, φ m ∈ outerArc L φ m ∧
    ∃ w ∈ outerArc L φ m, w ∉ φ '' closedBall 0 1

/-- **Components of two arcs**: an inner and an outer arc make up a component of the link exactly
when they have the same ends. -/
theorem IsCut.exists_range_eq_iff (h : IsCut L φ) (hp : p ∈ mutationPoints) :
    (∃ i, range (L i) = innerArc L φ p ∪ outerArc L φ q) ↔
      ∀ m ∈ mutationPoints, φ m ∈ innerArc L φ p ↔ φ m ∈ outerArc L φ q := by
  have hin : ∀ {m w}, w ∈ innerArc L φ m → w ∈ L.carrier ∩ φ '' closedBall 0 1 := fun hw =>
    connectedComponentIn_subset _ _ hw
  have hout : ∀ {m w}, w ∈ outerArc L φ m → w ∈ L.carrier \ φ '' ball 0 1 := fun hw =>
    connectedComponentIn_subset _ _ hw
  constructor
  · rintro ⟨i, hi⟩ m hm
    obtain ⟨hmi, w, hw, hwb⟩ := h.inner m hm
    obtain ⟨hmo, v, hv, hvb⟩ := h.outer m hm
    refine ⟨fun hmp => ?_, fun hmq => ?_⟩
    · have hvq := (hi.le (outerArc_subset_range hmo (hi.ge (Or.inl hmp)) hv)).resolve_left
        fun h' => hvb (hin h').2
      exact outerArc_eq hv hvq ▸ hmo
    · have hwp := (hi.le (innerArc_subset_range hmi (hi.ge (Or.inr hmq)) hw)).resolve_right
        fun h' => (hout h').2 hwb
      exact innerArc_eq hw hwp ▸ hmi
  intro he
  have := L.t2Space
  obtain ⟨hpi, w₁, hw₁, hb₁⟩ := h.inner p hp
  obtain ⟨hpo, w₂, hw₂, hb₂⟩ := h.outer p hp
  have hpq := (he p hp).1 hpi
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hin hpi).1
  have hcar : range (L i) ⊆ L.carrier := subset_iUnion (fun i => range (L i)) i
  have hB : IsClosed (φ '' closedBall 0 1) := ((isCompact_closedBall _ _).image h.continuous).isClosed
  have hO : IsOpen (φ '' ball 0 1) := h.isOpenMap _ isOpen_ball
  have hC : IsClosed L.carrier := isClosed_iUnion_of_finite fun j =>
    (L.isCompact_range_component j).isClosed
  refine ⟨i, Subset.antisymm ?_ (union_subset (innerArc_subset_range hpi hi)
    (outerArc_subset_range hpq hi))⟩
  -- the arcs that do not end with the two given ones
  set W : Set M := ⋃ m ∈ {m | m ∈ mutationPoints ∧ φ m ∉ innerArc L φ p},
    (innerArc L φ m ∪ outerArc L φ m) with hW
  have hW' : ∀ {m w}, m ∈ mutationPoints → φ m ∉ innerArc L φ p →
      w ∈ innerArc L φ m ∪ outerArc L φ m → w ∈ W := fun hm hmp hw =>
    mem_biUnion (show _ ∈ {m | m ∈ mutationPoints ∧ φ m ∉ innerArc L φ p} from ⟨hm, hmp⟩) hw
  have hdisj : ∀ w ∈ innerArc L φ p ∪ outerArc L φ q, w ∉ W := by
    intro w hw hwW
    obtain ⟨m, ⟨hm, hmp⟩, hwm⟩ := mem_iUnion₂.1 hwW
    have hmq := fun h' => hmp ((he m hm).2 h')
    rcases hw with hw | hw <;> rcases hwm with hwm | hwm
    · exact hmp (innerArc_eq hwm hw ▸ (h.inner m hm).1)
    · obtain ⟨l, hl, rfl⟩ := h.mem_points w (hin hw).1 (hin hw).2 (hout hwm).2
      exact hmq (outerArc_eq hwm ((he l hl).1 hw) ▸ (h.outer m hm).1)
    · obtain ⟨l, hl, rfl⟩ := h.mem_points w (hin hwm).1 (hin hwm).2 (hout hw).2
      exact hmp (innerArc_eq hwm ((he l hl).2 hw) ▸ (h.inner m hm).1)
    · exact hmq (outerArc_eq hwm hw ▸ (h.outer m hm).1)
  -- every point of the component lies on an arc that ends at one of the four points
  have hcover : range (L i) ⊆ (innerArc L φ p ∪ outerArc L φ q) ∪ W := by
    intro x hx
    by_cases hxb : x ∈ φ '' ball 0 1
    · obtain ⟨D, hD, hDc, hxD, w, hw, hwb⟩ :=
        (isPreconnected_range (L.contMDiff i).continuous).exists_isPreconnected_subset_of_isCompact
          ((L.isCompact_range_component i).inter_right hB) inter_subset_left hO
          (inter_subset_inter_right _ (image_mono ball_subset_closedBall))
          (fun h' => hb₂ (h' (outerArc_subset_range hpo hi hw₂)).2)
          (z := x) ⟨hx, image_mono ball_subset_closedBall hxb⟩
      obtain ⟨m, hm, rfl⟩ := h.mem_points w (hcar (hD hw).1) (hD hw).2 hwb
      have hxm : x ∈ innerArc L φ m := hDc.subset_connectedComponentIn hw
        (hD.trans (inter_subset_inter_left _ hcar)) hxD
      by_cases hmp : φ m ∈ innerArc L φ p
      · exact Or.inl (Or.inl (innerArc_eq (h.inner m hm).1 hmp ▸ hxm))
      · exact Or.inr (hW' hm hmp (Or.inl hxm))
    · obtain ⟨D, hD, hDc, hxD, w, hw, hwb⟩ :=
        (isPreconnected_range (L.contMDiff i).continuous).exists_isPreconnected_subset_of_isCompact
          ((L.isCompact_range_component i).inter_right hO.isClosed_compl) inter_subset_left
          hB.isOpen_compl (inter_subset_inter_right _
            (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
          (fun h' => (h' (innerArc_subset_range hpi hi hw₁)).2 hb₁) (z := x) ⟨hx, hxb⟩
      obtain ⟨m, hm, rfl⟩ := h.mem_points w (hcar (hD hw).1) (not_not.1 hwb) (hD hw).2
      have hxm : x ∈ outerArc L φ m := hDc.subset_connectedComponentIn hw
        (hD.trans (inter_subset_inter_left _ hcar)) hxD
      by_cases hmp : φ m ∈ innerArc L φ p
      · exact Or.inl (Or.inr (outerArc_eq (h.outer m hm).1 ((he m hm).1 hmp) ▸ hxm))
      · exact Or.inr (hW' hm hmp (Or.inr hxm))
  have hclosed : ∀ m, IsClosed (innerArc L φ m) ∧ IsClosed (outerArc L φ m) := fun m =>
    ⟨isClosed_connectedComponentIn (hC.inter hB) _,
      isClosed_connectedComponentIn (hC.inter hO.isClosed_compl) _⟩
  refine (isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_range (L.contMDiff i).continuous) _ W ((hclosed p).1.union (hclosed q).2)
    ((MutationArcs.finite_points.subset fun _ hm => hm.1).isClosed_biUnion fun m _ =>
      (hclosed m).1.union (hclosed m).2) hcover ?_).resolve_right fun h' =>
      hdisj _ (Or.inl hpi) (h' hi)
  exact eq_empty_of_forall_notMem fun w hw => hdisj w hw.2.1 hw.2.2

/-! ### The arcs of the two links of a mutation -/

/-- The coordinates of a mutation are open. -/
theorem isOpenMap_coordinates (h : L.IsMutationAlong L' φ a) : IsOpenMap φ :=
  have := L.t2Space
  TopManifold.isOpenMap_of_injective_of_euclidean_charts (n := 3)
    (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩)
    (fun y => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) y, mem_chart_source _ y⟩)
    h.contMDiff.continuous h.injective

/-- An arc with two ends has points that are none of the four. -/
theorem exists_mem_of_isArc {S T : Set M} (hφ : Function.Injective φ) (hpq : q ≠ p)
    (hT : MutationArcs.IsArc L φ S p q T) :
    φ p ∈ T ∧ φ q ∈ T ∧ ∃ w ∈ T, w ∉ φ '' mutationPoints := by
  have := L.t2Space
  obtain ⟨hc, -, he⟩ := hT
  have hp : φ p ∈ T := (he.ge (mem_insert _ _)).1
  have hq : φ q ∈ T := (he.ge (mem_insert_of_mem _ rfl)).1
  exact ⟨hp, hq, (hc.infinite_of_nontrivial ⟨_, hp, _, hq, fun e => hpq (hφ e.symm)⟩
    |>.exists_notMem_finite (MutationArcs.finite_points.image φ))⟩

/-- The arcs of a link at one of the four points of a mutation have another end. -/
theorem exists_ends (h : L.IsMutationAlong L' φ a) (hp : p ∈ mutationPoints) :
    (∃ r ∈ mutationPoints, r ≠ p ∧ φ r ∈ innerArc L φ p) ∧
      ∃ r ∈ mutationPoints, r ≠ p ∧ φ r ∈ outerArc L φ p := by
  obtain ⟨r, hr, s, hs, hrp, hsp, ⟨T, hT⟩, S, hS⟩ := MutationArcs.exists_arcs h hp
  obtain ⟨hpT, hrT, -⟩ := exists_mem_of_isArc h.injective hrp hT
  obtain ⟨hpS, hsS, -⟩ := exists_mem_of_isArc h.injective hsp hS
  exact ⟨⟨s, hs, hsp, hS.1.subset_connectedComponentIn hpS hS.2.1 hsS⟩,
    r, hr, hrp, hT.1.subset_connectedComponentIn hpT hT.2.1 hrT⟩

/-- The sphere of a mutation cuts the link in the four points. -/
theorem isCut_of_isMutationAlong (h : L.IsMutationAlong L' φ a) : IsCut L φ where
  continuous := h.contMDiff.continuous
  isOpenMap := isOpenMap_coordinates h
  mem_points _ hw := MutationArcs.mem_points h hw
  inner m hm := by
    obtain ⟨-, -, s, -, -, hsm, -, S, hS⟩ := MutationArcs.exists_arcs h hm
    obtain ⟨hmS, -, w, hw, hwm⟩ := exists_mem_of_isArc h.injective hsm hS
    have hsub := hS.1.subset_connectedComponentIn hmS hS.2.1
    refine ⟨hsub hmS, w, hsub hw, ?_⟩
    by_contra hwb
    exact hwm (MutationArcs.mem_points h (hS.2.1 hw).1 (hS.2.1 hw).2 hwb)
  outer m hm := by
    obtain ⟨r, -, -, -, hrm, -, ⟨T, hT⟩, -⟩ := MutationArcs.exists_arcs h hm
    obtain ⟨hmT, -, w, hw, hwm⟩ := exists_mem_of_isArc h.injective hrm hT
    have hsub := hT.1.subset_connectedComponentIn hmT hT.2.1
    exact ⟨hsub hmT, w, hsub hw, fun hwb =>
      hwm (MutationArcs.mem_points h (hT.2.1 hw).1 hwb (hT.2.1 hw).2)⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- One of the four points lies on a turned arc exactly when the turned point lies on the arc. -/
theorem apply_mem_turned (hφ : Function.Injective φ) {S : Set M} {x : EuclideanSpace ℝ (Fin 3)} :
    φ x ∈ turned φ a S ↔ φ (halfTurn a x) ∈ S := by
  refine ⟨?_, fun h => ⟨halfTurn a x, h, congrArg φ (halfTurn_halfTurn a x)⟩⟩
  rintro ⟨y, hy, hyx⟩
  rwa [← hφ hyx, halfTurn_halfTurn]

/-- A turned inner arc lies on an inner arc of the turned link. -/
theorem turned_innerArc_subset (hc : Continuous φ) (ho : IsOpenMap φ) (hφ : Function.Injective φ)
    (hin : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, φ x ∈ L.carrier →
      φ (halfTurn a x) ∈ L'.carrier) (hp : φ p ∈ innerArc L φ p) :
    turned φ a (innerArc L φ p) ⊆ innerArc L' φ (halfTurn a p) := by
  have hsub : innerArc L φ p ⊆ L.carrier ∩ φ '' closedBall 0 1 := connectedComponentIn_subset _ _
  have hpre : IsPreconnected (φ ⁻¹' innerArc L φ p) :=
    isPreconnected_connectedComponentIn.preimage_of_isOpenMap hφ ho
      (hsub.trans (inter_subset_right.trans (image_subset_range _ _)))
  have ht : Continuous (halfTurn a) := by
    rw [funext (Link.halfTurn_eq_axisTurn a)]
    exact (axisTurn a).continuous
  refine (hpre.image _ (hc.comp ht).continuousOn).subset_connectedComponentIn ⟨p, hp, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxb : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    obtain ⟨y, hy, hyx⟩ := (hsub hx).2
    exact hφ hyx ▸ hy
  exact ⟨hin x hxb (hsub hx).1, _, halfTurn_mem_closedBall.2 hxb, rfl⟩

/-- The inner arcs of the turned link are the turned inner arcs. -/
theorem innerArc_halfTurn (h : L.IsMutationAlong L' φ a) (hp : p ∈ mutationPoints) :
    innerArc L' φ (halfTurn a p) = turned φ a (innerArc L φ p) := by
  have hc := isCut_of_isMutationAlong h
  have hs := turned_innerArc_subset (a := a) (L' := L') hc.continuous hc.isOpenMap h.injective
    (fun x hx hxL => (h.carrier_inside x hx).2 hxL) (hc.inner p hp).1
  have hp' : φ (halfTurn a p) ∈ innerArc L' φ (halfTurn a p) := hs ⟨p, (hc.inner p hp).1, rfl⟩
  refine Subset.antisymm (fun w hw => ?_) hs
  obtain ⟨y, hy, rfl⟩ := ((connectedComponentIn_subset _ _ : innerArc L' φ (halfTurn a p) ⊆ _) hw).2
  have hs' := turned_innerArc_subset (a := a) (L := L') (L' := L) hc.continuous hc.isOpenMap
    h.injective (fun x hx hxL => (h.carrier_inside _ (halfTurn_mem_closedBall.2 hx)).1
      (by rwa [halfTurn_halfTurn])) hp'
  rw [halfTurn_halfTurn] at hs'
  exact (apply_mem_turned h.injective).2 (hs' ⟨y, hw, rfl⟩)

/-- The two links of a mutation have the same outer arcs. -/
theorem outerArc_eq_of_isMutationAlong (h : L.IsMutationAlong L' φ a)
    (q : EuclideanSpace ℝ (Fin 3)) : outerArc L' φ q = outerArc L φ q := by
  have : L'.carrier \ φ '' ball 0 1 = L.carrier \ φ '' ball 0 1 :=
    ext fun w => and_congr_left fun hw => h.carrier_outside w hw
  rw [outerArc, this, outerArc]

/-- The sphere of a mutation cuts the turned link in the four points. -/
theorem isCut_turned (h : L.IsMutationAlong L' φ a) : IsCut L' φ := by
  have hc := isCut_of_isMutationAlong h
  refine ⟨hc.continuous, hc.isOpenMap, fun w hw hwB hwb =>
    hc.mem_points w ((h.carrier_outside w hwb).1 hw) hwB hwb, fun m hm => ?_, fun m hm => ?_⟩
  · have hm' := halfTurn_mem_points (a := a) hm
    obtain ⟨hi, w, hw, x, hx, rfl⟩ := hc.inner _ hm'
    have e := innerArc_halfTurn h hm'
    rw [halfTurn_halfTurn] at e
    rw [e]
    refine ⟨(apply_mem_turned h.injective).2 hi, φ (halfTurn a x), ⟨x, hw, rfl⟩, _, ?_, rfl⟩
    rwa [mem_ball_zero_iff, Link.halfTurn_eq_axisTurn, Link.norm_axisTurn, ← mem_ball_zero_iff]
  · rw [outerArc_eq_of_isMutationAlong h]
    exact hc.outer m hm

/-- A turned inner arc and an outer arc make up a component of the turned link exactly when the
turned ends of the inner arc are those of the outer arc. -/
theorem exists_range_eq_turned_iff (h : L.IsMutationAlong L' φ a) (hp : p ∈ mutationPoints) :
    (∃ j, range (L' j) = turned φ a (innerArc L φ p) ∪ outerArc L φ q) ↔
      ∀ m ∈ mutationPoints, φ (halfTurn a m) ∈ innerArc L φ p ↔ φ m ∈ outerArc L φ q := by
  rw [← innerArc_halfTurn h hp, ← outerArc_eq_of_isMutationAlong h,
    (isCut_turned h).exists_range_eq_iff (halfTurn_mem_points hp), innerArc_halfTurn h hp]
  simp only [apply_mem_turned h.injective]

/-! ### The condition on arcs -/

/-- If the half turn keeps the components, then the ends of an inner arc that is turned into an arc
with the ends of an outer arc are themselves the ends of the outer arc. -/
theorem mem_innerArc_of_turned (h : L.IsMutationAlong L' φ a) (hk : TurnKeepsComponents L φ a)
    (hpq : ∀ m ∈ mutationPoints, φ (halfTurn a m) ∈ innerArc L φ p ↔ φ m ∈ outerArc L φ q)
    {m : EuclideanSpace ℝ (Fin 3)} (hm : m ∈ mutationPoints) (hmp : φ m ∈ innerArc L φ p) :
    φ (halfTurn a m) ∈ innerArc L φ p := by
  by_contra hno
  have hc := isCut_of_isMutationAlong h
  have hm' := halfTurn_mem_points (a := a) hm
  obtain ⟨⟨r, hr, hrm, hri⟩, s, hs, hsm, hso⟩ := exists_ends h hm
  have hmi := (hc.inner m hm).1
  have hmo := (hc.outer m hm).1
  have hpm := innerArc_eq hmp hmi
  have hrm' : r ≠ halfTurn a m := fun e => hno (hpm ▸ e ▸ hri)
  -- the turned ends lie on the outer arc, the other two points do not
  have hq (x) (hx : x ∈ mutationPoints) (hxp : φ x ∈ innerArc L φ p) :
      φ (halfTurn a x) ∈ outerArc L φ q :=
    (hpq _ (halfTurn_mem_points hx)).1 (by rwa [halfTurn_halfTurn])
  have hmq : φ m ∉ outerArc L φ q := fun h' => hno ((hpq m hm).2 h')
  have hoq {x} (hx : φ x ∈ outerArc L φ m) : φ x ∉ outerArc L φ q := fun h' =>
    hmq (outerArc_eq hx h' ▸ hmo)
  have hro : φ r ∈ outerArc L φ m := by
    rcases (halfTurn_cases hm hs hr hrm hrm').2 with rfl | rfl | rfl | rfl
    · exact absurd rfl hsm
    · exact absurd (hq m hm hmp) (hoq hso)
    · exact hso
    · exact absurd (hq r hr (hpm ▸ hri)) (hoq hso)
  -- so the two arcs at `m` make up a component, which the turned point does not lie on
  obtain ⟨i, hi⟩ := (hc.exists_range_eq_iff (q := m) hm).2 fun x hx => by
    rcases (halfTurn_cases hm hx hr hrm hrm').2 with rfl | rfl | rfl | rfl
    · exact iff_of_true hmi hmo
    · exact iff_of_false (hpm ▸ hno) fun h' => hoq h' (hq m hm hmp)
    · exact iff_of_true hri hro
    · exact iff_of_false (fun h' => hoq hro ((hpq r hr).1 (hpm ▸ h')))
        fun h' => hoq h' (hq r hr (hpm ▸ hri))
  obtain ⟨j, hj, hj'⟩ := hk m hm
  rcases hi.le (subset_range_of_mem (S := range (L j))
    (isPreconnected_range (L.contMDiff j).continuous) (subset_iUnion (fun i => range (L i)) j) hj
      (hi.ge (Or.inl hmi)) hj') with h' | h'
  · exact hno (hpm ▸ h')
  · exact hoq h' (hq m hm hmp)

/-- **The condition on arcs.**  The half turn keeps the components exactly when, for every inner arc
`α` and every outer arc `α'`, the turned arc of `α` and `α'` make up a component of the turned link
if and only if `α` and `α'` make up a component of the link. -/
theorem turnKeepsComponents_iff_arcs (h : L.IsMutationAlong L' φ a) :
    TurnKeepsComponents L φ a ↔ ∀ p ∈ mutationPoints, ∀ q ∈ mutationPoints,
      ((∃ j, range (L' j) = turned φ a (innerArc L φ p) ∪ outerArc L φ q) ↔
        ∃ i, range (L i) = innerArc L φ p ∪ outerArc L φ q) := by
  have hc := isCut_of_isMutationAlong h
  constructor
  · intro hk p hp q _
    rw [exists_range_eq_turned_iff h hp, hc.exists_range_eq_iff hp]
    -- in both cases the half turn permutes the ends of the inner arc
    suffices hinv : ∀ {P : EuclideanSpace ℝ (Fin 3) → Prop}, (∀ m ∈ mutationPoints,
        φ m ∈ innerArc L φ p → φ (halfTurn a m) ∈ innerArc L φ p) → ((∀ m ∈ mutationPoints,
          φ (halfTurn a m) ∈ innerArc L φ p ↔ P m) ↔ ∀ m ∈ mutationPoints,
            φ m ∈ innerArc L φ p ↔ P m) by
      refine ⟨fun hpq => (hinv fun m hm => mem_innerArc_of_turned h hk hpq hm).1 hpq,
        fun hpq => (hinv fun m hm hmp => ?_).2 hpq⟩
      obtain ⟨i, hi⟩ := (hc.exists_range_eq_iff hp).2 hpq
      obtain ⟨j, hj, hj'⟩ := hk m hm
      rcases hi.le (subset_range_of_mem (S := range (L j))
        (isPreconnected_range (L.contMDiff j).continuous) (subset_iUnion (fun i => range (L i)) j)
          hj (hi.ge (Or.inl hmp)) hj') with h' | h'
      · exact h'
      · exact (hpq _ (halfTurn_mem_points hm)).2 h'
    refine fun {P} hinv => forall₂_congr fun m hm => iff_congr ⟨fun h' => ?_, hinv m hm⟩ Iff.rfl
    have := hinv _ (halfTurn_mem_points hm) h'
    rwa [halfTurn_halfTurn] at this
  · intro hC p hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ (hc.inner p hp).1).1
    by_contra hno
    have hp' := halfTurn_mem_points (a := a) hp
    have hnot : φ (halfTurn a p) ∉ range (L i) := fun h' => hno ⟨i, hi, h'⟩
    have hin := innerArc_subset_range (hc.inner p hp).1 hi
    have hout := outerArc_subset_range (hc.outer p hp).1 hi
    obtain ⟨⟨r, hr, hrp, hri⟩, u, hu, hup, huo⟩ := exists_ends h hp
    have hrp' : r ≠ halfTurn a p := fun e => hnot (e ▸ hin hri)
    -- the fourth point lies on the component of the turned point
    have hr' : φ (halfTurn a r) ∉ range (L i) := fun h' => by
      obtain ⟨⟨s, hs, hsp, hsi⟩, -⟩ := exists_ends h hp'
      have hsub (hsi' : φ s ∈ range (L i)) : False :=
        hnot (innerArc_subset_range hsi hsi' (hc.inner _ hp').1)
      rcases (halfTurn_cases hp hs hr hrp hrp').2 with rfl | rfl | rfl | rfl
      · exact hsub hi
      · exact hsp rfl
      · exact hsub (hin hri)
      · exact hsub h'
    have hro : φ r ∈ outerArc L φ p := by
      rcases (halfTurn_cases hp hu hr hrp hrp').2 with rfl | rfl | rfl | rfl
      · exact absurd rfl hup
      · exact absurd (hout huo) hnot
      · exact huo
      · exact absurd (hout huo) hr'
    -- so the two arcs at `p` make up this component
    have hends := (exists_range_eq_turned_iff h hp).1 ((hC p hp p hp).2
      ((hc.exists_range_eq_iff hp).2 fun x hx => by
        rcases (halfTurn_cases hp hx hr hrp hrp').2 with rfl | rfl | rfl | rfl
        · exact iff_of_true (hc.inner _ hp).1 (hc.outer _ hp).1
        · exact iff_of_false (fun h' => hnot (hin h')) fun h' => hnot (hout h')
        · exact iff_of_true hri hro
        · exact iff_of_false (fun h' => hr' (hin h')) fun h' => hr' (hout h')))
    exact hnot (hin ((hends p hp).2 (hc.outer p hp).1))

/-- **Component-preserving mutants by the condition on arcs**: some link isotopic to `L` becomes a
link isotopic to `L'` by a mutation for which a turned inner arc and an outer arc make up a
component of the turned link if and only if the inner and the outer arc make up one of the link. -/
theorem isComponentPreservingMutant_iff_arcs :
    IsComponentPreservingMutant L L' ↔
      ∃ (L₁ L₁' : Link (𝓡 3) M n) (φ : EuclideanSpace ℝ (Fin 3) → M) (a : Fin 3),
        L.IsotopicB L₁ ∧ L₁.IsMutationAlong L₁' φ a ∧
          (∀ p ∈ mutationPoints, ∀ q ∈ mutationPoints,
            ((∃ j, range (L₁' j) = turned φ a (innerArc L₁ φ p) ∪ outerArc L₁ φ q) ↔
              ∃ i, range (L₁ i) = innerArc L₁ φ p ∪ outerArc L₁ φ q)) ∧ L₁'.IsotopicB L' :=
  ⟨fun ⟨L₁, L₁', φ, a, h1, ⟨h2, h3⟩, h4⟩ =>
      ⟨L₁, L₁', φ, a, h1, h2, (turnKeepsComponents_iff_arcs h2).1 h3, h4⟩,
    fun ⟨L₁, L₁', φ, a, h1, h2, h3, h4⟩ =>
      ⟨L₁, L₁', φ, a, h1, ⟨h2, (turnKeepsComponents_iff_arcs h2).2 h3⟩, h4⟩⟩

end KhovanovB.Wehrli
