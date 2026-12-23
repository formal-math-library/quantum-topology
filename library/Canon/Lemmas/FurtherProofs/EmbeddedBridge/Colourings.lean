/-
A web with a bridge has no Tait colouring.
-/
import Mathlib.Data.ZMod.Basic
import Canon.Lemmas.GaugeAnalysis.WebGraph

/-!
# Webs with a bridge have no Tait colouring

Let a point of an edge separate a web.  Of the edges of two of the three colours an even number of
ends is at every vertex, and each open arc of a subdivision has two ends.  On one side of the point
the number of ends would therefore be both even and odd.

## Main results

* `FurtherProofs.EmbeddedBridge.taitCount_eq_zero`: the number of Tait colourings is zero.
-/

open Set InstantonWeb GaugeAnalysis.WebGraph

noncomputable section

namespace FurtherProofs.EmbeddedBridge

variable {K : Web}

/-- The points of an edge lie on the web and are no vertices. -/
theorem points_subset (e : K.Edge) : e.points ⊆ K.carrier \ K.vertices := by
  obtain ⟨_, y, -, rfl⟩ := e
  exact connectedComponentIn_subset _ _

variable (D : Subdivision K)

/-- The open arc of a subdivision through a point. -/
theorem exists_segment {x : Space} (hx : x ∈ K.carrier \ D.points) : ∃ J ∈ D.segments, x ∈ J :=
  ⟨_, D.finite_components.mem_toFinset.2 ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩

/-- An open arc is connected and lies on the web off the points of subdivision. -/
theorem segment_spec {J : Set Space} (hJ : J ∈ D.segments) :
    IsPreconnected J ∧ J.Nonempty ∧ J ⊆ K.carrier \ D.points := by
  obtain ⟨x, hx, rfl⟩ := D.finite_components.mem_toFinset.1 hJ
  exact ⟨isPreconnected_connectedComponentIn, ⟨x, mem_connectedComponentIn hx⟩,
    connectedComponentIn_subset _ _⟩

/-- Where a part of the web accumulates at a point off it, an open arc that meets this part ends. -/
theorem exists_segment_of_mem_closure {Z : Set Space} (hZ : Z ⊆ K.carrier) {p : Space}
    (hp : p ∈ closure Z) (hpZ : p ∉ Z) : ∃ J ∈ D.segments, p ∈ closure J ∧ (J ∩ Z).Nonempty := by
  have hsub : Z ⊆ (Z ∩ D.points) ∪ ⋃ J ∈ D.segments, J ∩ Z := fun z hz => by
    by_cases hzD : z ∈ D.points
    · exact Or.inl ⟨hz, hzD⟩
    · obtain ⟨J, hJ, hzJ⟩ := exists_segment D ⟨hZ hz, hzD⟩
      exact Or.inr (mem_biUnion hJ ⟨hzJ, hz⟩)
  have h := closure_mono hsub hp
  rw [closure_union, (D.finite_points.inter_of_right Z).isClosed.closure_eq,
    Finset.closure_biUnion] at h
  rcases h with h | h
  · exact absurd h.1 hpZ
  · obtain ⟨J, hJ, hpJ⟩ := mem_iUnion₂.1 h
    exact ⟨J, hJ, closure_mono inter_subset_left hpJ, closure_nonempty_iff.1 ⟨p, hpJ⟩⟩

/-- The colour of the edge through a point. -/
def colourAt (c : K.TaitColouring) (y : Space) : Fin 3 := open Classical in
  if hy : y ∈ K.carrier \ K.vertices then
    c.1 ⟨connectedComponentIn (K.carrier \ K.vertices) y, y, hy, rfl⟩ else 0

/-- The colour is constant on connected sets off the vertices. -/
theorem colourAt_eq (c : K.TaitColouring) {Z : Set Space} (hZ : IsPreconnected Z)
    (hZK : Z ⊆ K.carrier \ K.vertices) {y z : Space} (hy : y ∈ Z) (hz : z ∈ Z) :
    colourAt c y = colourAt c z := by
  rw [colourAt, colourAt, dif_pos (hZK hy), dif_pos (hZK hz)]
  exact congrArg c.1 (Subtype.ext
    (connectedComponentIn_eq (hZ.subset_connectedComponentIn hy hZK hz)))

/-- At a point of an edge the open arcs have the colour of the point. -/
theorem colourAt_of_mem_closure (c : K.TaitColouring) {J : Set Space} (hJ : J ∈ D.segments)
    {p : Space} (hp : p ∈ K.carrier \ K.vertices) (hpJ : p ∈ closure J) {y : Space} (hy : y ∈ J) :
    colourAt c y = colourAt c p := by
  obtain ⟨hJc, -, hJK⟩ := segment_spec D hJ
  have hJV : J ⊆ K.carrier \ K.vertices := fun z hz =>
    ⟨(hJK hz).1, fun h => (hJK hz).2 (D.vertices_subset h)⟩
  exact colourAt_eq c (hJc.subset_closure (subset_insert p J)
    (insert_subset hpJ subset_closure)) (insert_subset hp hJV) (Or.inr hy) (Or.inl rfl)

open Classical in
/-- The colour of an open arc. -/
def colour (c : K.TaitColouring) (J : Set Space) : Fin 3 :=
  if h : J.Nonempty then colourAt c h.some else 0

/-- The colour of an open arc is that of its points. -/
theorem colour_eq (c : K.TaitColouring) {J : Set Space} (hJ : J ∈ D.segments) {y : Space}
    (hy : y ∈ J) : colour c J = colourAt c y := by
  obtain ⟨hJc, hne, hJK⟩ := segment_spec D hJ
  rw [colour, dif_pos hne]
  exact colourAt_eq c hJc (fun z hz => ⟨(hJK hz).1, fun h => (hJK hz).2 (D.vertices_subset h)⟩)
    hne.some_mem hy

/-- The ends of open arcs at a point of subdivision, those of one colour left out, are even in
number. -/
theorem sum_ends_eq_zero (c : K.TaitColouring) (k : Fin 3) {p : Space} (hp : p ∈ D.points) :
    open Classical in
    ∑ J ∈ D.segments with p ∈ closure J, (if colour c J = k then 0 else 1 : ZMod 2) = 0 := by
  classical
  have hcard : ∀ {n}, HasStarModel K.carrier p n →
      (D.segments.filter fun J => p ∈ closure J).card = n := fun {n} hn => by
    rw [← D.card_at hp hn, ← ncard_coe_finset]
    congr 1
    ext J
    simp
  have hpK := D.points_subset hp
  by_cases hv : p ∈ K.vertices
  · have h3 := hcard (hasStarModel_of_mem_vertices K hv)
    have hsurj : SurjOn (colour c) (D.segments.filter fun J => p ∈ closure J)
        (Finset.univ : Finset (Fin 3)) := fun k' _ => by
      obtain ⟨e, ⟨-, hpe⟩, rfl⟩ := c.2 p hv k'
      obtain ⟨J, hJ, hpJ, y, hyJ, hye⟩ := exists_segment_of_mem_closure D
        (fun z hz => (points_subset e hz).1) hpe fun h => (points_subset e h).2 hv
      refine ⟨J, by simpa using ⟨hJ, hpJ⟩, ?_⟩
      rw [colour_eq D c hJ hyJ, colourAt, dif_pos (points_subset e hye)]
      obtain ⟨_, x, hx, rfl⟩ := e
      exact congrArg c.1 (Subtype.ext (connectedComponentIn_eq hye).symm)
    have hinj := Finset.injOn_of_surjOn_of_card_le (colour c) (fun _ _ => Finset.mem_univ _) hsurj
      (by rw [h3, Finset.card_univ, Fintype.card_fin])
    calc ∑ J ∈ D.segments with p ∈ closure J, (if colour c J = k then 0 else 1 : ZMod 2) =
        ∑ k' : Fin 3, (if k' = k then 0 else 1 : ZMod 2) :=
          Finset.sum_nbij (colour c) (fun _ _ => Finset.mem_univ _) hinj hsurj fun _ _ => rfl
      _ = 0 := by revert k; decide
  · rw [Finset.sum_congr rfl fun J hJ => ?_, Finset.sum_const,
      hcard (hasStarModel_of_notMem_vertices K hpK hv)]
    · exact (by decide : ∀ z : ZMod 2, 2 • z = 0) (if colourAt c p = k then 0 else 1)
    · obtain ⟨hJs, hpJ⟩ := Finset.mem_filter.1 hJ
      obtain ⟨-, ⟨y, hy⟩, -⟩ := segment_spec D hJs
      rw [colour_eq D c hJs hy, colourAt_of_mem_closure D c hJs ⟨hpK, hv⟩ hpJ hy]

/-- **A web that a point of an edge separates has no Tait colouring.** -/
theorem taitCount_eq_zero {p : Space} (hp : p ∈ K.carrier \ K.vertices) {O O' : Set Space}
    (hO : IsOpen O) (hO' : IsOpen O') (hd : Disjoint O O') (hpO : p ∉ O ∪ O')
    (hcover : K.carrier \ {p} ⊆ O ∪ O') (h : p ∈ closure (K.carrier ∩ O))
    (h' : p ∈ closure (K.carrier ∩ O')) : K.taitCount = 0 := by
  classical
  rcases isEmpty_or_nonempty K.TaitColouring with hc | ⟨⟨c⟩⟩
  · exact Nat.card_of_isEmpty
  exfalso
  obtain ⟨D, hpD⟩ := exists_subdivision K hp.1
  have hside : ∀ J ∈ D.segments, J ⊆ O ∨ J ⊆ O' := fun J hJ => by
    obtain ⟨hJc, -, hJK⟩ := segment_spec D hJ
    exact hJc.subset_or_subset hO hO' hd
      (fun z hz => hcover ⟨(hJK hz).1, fun hzp => (hJK hz).2 (hzp ▸ hpD)⟩)
  set w : Set Space → ZMod 2 := fun J => if colour c J = colourAt c p + 1 then 0 else 1
  set P := D.finite_points.toFinset
  -- every open arc has two ends
  have htotal : ∑ q ∈ P, ∑ J ∈ D.segments with J ⊆ O ∧ q ∈ closure J, w J = 0 := by
    rw [Finset.sum_comm' (s' := fun J => P.filter fun q => q ∈ closure J)
      (t' := D.segments.filter fun J => J ⊆ O) (by simp; tauto)]
    refine Finset.sum_eq_zero fun J hJ => ?_
    rw [Finset.sum_const, ← ncard_coe_finset,
      show (↑(P.filter fun q => q ∈ closure J) : Set Space) = {q ∈ D.points | q ∈ closure J} by
        ext; simp [P], D.card_ends (Finset.mem_filter.1 hJ).1]
    exact (by decide : ∀ z : ZMod 2, 2 • z = 0) _
  -- at the points other than the given one their number is even
  have hother : ∀ q ∈ P, q ≠ p → ∑ J ∈ D.segments with J ⊆ O ∧ q ∈ closure J, w J = 0 := by
    intro q hq hqp
    have hqD : q ∈ D.points := by simpa [P] using hq
    rcases hcover ⟨D.points_subset hqD, hqp⟩ with hqO | hqO
    · rw [← sum_ends_eq_zero D c (colourAt c p + 1) hqD]
      refine Finset.sum_congr (Finset.filter_congr fun J hJ => and_iff_right_of_imp fun hqJ => ?_)
        fun _ _ => rfl
      refine (hside J hJ).resolve_right fun hJO => ?_
      obtain ⟨z, hz, hzJ⟩ := mem_closure_iff.1 hqJ O hO hqO
      exact disjoint_left.1 hd hz (hJO hzJ)
    · refine Finset.sum_eq_zero fun J hJ => ?_
      obtain ⟨-, hJO, hqJ⟩ := Finset.mem_filter.1 hJ
      obtain ⟨z, hz, hzJ⟩ := mem_closure_iff.1 hqJ O' hO' hqO
      exact absurd hz (disjoint_left.1 hd (hJO hzJ))
  -- at the given point there is one
  have hone : ∑ J ∈ D.segments with J ⊆ O ∧ p ∈ closure J, w J = 1 := by
    obtain ⟨J, hJ, hpJ, y, hyJ, -, hyO⟩ := exists_segment_of_mem_closure D inter_subset_left h
      fun h => hpO (Or.inl h.2)
    obtain ⟨J', hJ', hpJ', y', hyJ', -, hyO'⟩ := exists_segment_of_mem_closure D
      inter_subset_left h' fun h => hpO (Or.inr h.2)
    have hJO : J ⊆ O := (hside J hJ).resolve_right fun hJO =>
      disjoint_left.1 hd hyO (hJO hyJ)
    have hJO' : ¬ J' ⊆ O := fun hJO => disjoint_left.1 hd (hJO hyJ') hyO'
    have hne : J ≠ J' := fun e => hJO' (e ▸ hJO)
    have hcard : (D.segments.filter fun J => p ∈ closure J).card = 2 := by
      rw [← D.card_at hpD (hasStarModel_of_notMem_vertices K hp.1 hp.2), ← ncard_coe_finset]
      congr 1
      ext J
      simp
    have hpair : D.segments.filter (fun J => p ∈ closure J) = {J, J'} :=
      (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hJ, hpJ, hJ', hpJ'])
        (by rw [hcard, Finset.card_pair hne])).symm
    have hsingle : D.segments.filter (fun J => J ⊆ O ∧ p ∈ closure J) = {J} := by
      rw [← Finset.filter_filter, Finset.filter_comm, hpair, Finset.filter_insert,
        Finset.filter_singleton, if_pos hJO, if_neg hJO']
      rfl
    rw [hsingle, Finset.sum_singleton]
    change (if colour c J = colourAt c p + 1 then 0 else 1 : ZMod 2) = 1
    rw [colour_eq D c hJ hyJ, colourAt_of_mem_closure D c hJ hp hpJ hyJ, if_neg]
    generalize colourAt c p = k
    revert k
    decide
  rw [Finset.sum_eq_single_of_mem p (by simpa [P] using hpD) hother, hone] at htotal
  exact one_ne_zero htotal

end FurtherProofs.EmbeddedBridge

end
