/-
The edges of two foams that are one piece in a disc and walls outside.
-/
import Canon.Lemmas.FloerLinks.OneLine.Columns
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.Binding

/-!
# Twins

Two foams that are one piece over a strictly convex set and walls outside have the same sides along
every edge of the piece, one of them coloured: the sides of the piece are twins, and walls lie
along an edge of the piece only over the outer end of an inner segment, one in either foam.

* `FloerLinks.OneLine.LooksAlike`: the hypothesis.
* `FloerLinks.OneLine.LooksAlike.exists_corresponds`: the sides along an edge of the piece.
-/

namespace FloerLinks.OneLine

open GlFoam GlFoam.Triangulation FoamCat Set

variable {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'} {V : FoamBetween Δ Δ'}
  {N : ℕ}

/-- All vertices of the triangle are over the set. -/
def IsLocal (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') (t : Fin W.numTriangles) : Prop :=
  ∀ i, (W.vertex t i).1 ∈ U

/-- A triangle is not over the set when a vertex is off it. -/
theorem exists_of_not_isLocal {t : Fin W.numTriangles} (h : ¬ IsLocal U W t) :
    ∃ i, (W.vertex t i).1 ∉ U :=
  not_forall.1 h

/-- A triangle over a segment is not over the set. -/
theorem IsOver.not_isLocal (hW : HasWalls U W) {t : Fin W.numTriangles} {e : Fin Γ.numEdges}
    (h : IsOver U W t e) : ¬ IsLocal U W t := fun hl => by
  obtain ⟨i, hi⟩ := h.leaves hW
  exact hi (hl i)

/-- The sides of two foams with the same ends in the same order and the same third corner. -/
def IsTwin (W : FoamBetween Γ Γ') (V : FoamBetween Δ Δ') (s : W.toFoam.Side)
    (s' : V.toFoam.Side) : Prop :=
  tail V.vertex s' = tail W.vertex s ∧ head V.vertex s' = head W.vertex s ∧
    V.vertex s'.1 (s'.2 + 2) = W.vertex s.1 (s.2 + 2)

/-- The point is the end of one inner segment. -/
def IsEnd (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) (p : ℝ × ℝ) : Prop :=
  ∃ f, innerAt U Γ p = {f}

/-- Sides that are twins, or both of triangles of the walls. -/
def Corresponds (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') (V : FoamBetween Δ Δ')
    (x : W.toFoam.Side) (x' : V.toFoam.Side) : Prop :=
  (IsLocal U W x.1 ∧ IsTwin W V x x') ∨ (¬ IsLocal U W x.1 ∧ ¬ IsLocal U V x'.1)

/-- The foams are one piece over the set and walls outside, over webs that are one inside. -/
structure LooksAlike (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') (V : FoamBetween Δ Δ') : Prop where
  /-- The set is strictly convex. -/
  strict : StrictConvex ℝ U
  /-- The first foam has walls outside. -/
  walls : HasWalls U W
  /-- The second foam has walls outside. -/
  walls' : HasWalls U V
  /-- The first web ends in arcs. -/
  arcs : IsArcEnd U Γ
  /-- The second web ends in arcs. -/
  arcs' : IsArcEnd U Δ
  /-- The webs have the same segments inside. -/
  inner : innerSegments U Γ = innerSegments U Δ
  /-- The foams have the same triangles inside. -/
  pieces : localPieces U W = localPieces U V

theorem IsTwin.edge_eq {s : W.toFoam.Side} {s' : V.toFoam.Side} (h : IsTwin W V s s') :
    edge V.vertex s' = edge W.vertex s := by
  rw [edge, edge, h.1, h.2.1]

theorem IsTwin.symm {s : W.toFoam.Side} {s' : V.toFoam.Side} (h : IsTwin W V s s') :
    IsTwin V W s' s :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- The three corners of a side are those of its triangle. -/
theorem range_vertex (s : W.toFoam.Side) :
    range (W.vertex s.1) =
      {tail W.vertex s, head W.vertex s, W.vertex s.1 (s.2 + 2)} := by
  obtain ⟨t, k⟩ := s
  ext v
  simp only [mem_range, mem_insert_iff, mem_singleton_iff, tail, head]
  constructor
  · rintro ⟨m, rfl⟩
    rcases (show m = k ∨ m = k + 1 ∨ m = k + 2 by omega) with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- A twin is over the set with its original. -/
theorem IsTwin.isLocal_iff {s : W.toFoam.Side} {s' : V.toFoam.Side} (h : IsTwin W V s s') :
    IsLocal U V s'.1 ↔ IsLocal U W s.1 := by
  have e : range (V.vertex s'.1) = range (W.vertex s.1) := by
    rw [range_vertex s', range_vertex s, h.1, h.2.1, h.2.2]
  have key : (∀ v ∈ range (V.vertex s'.1), v.1 ∈ U) ↔
      ∀ v ∈ range (W.vertex s.1), v.1 ∈ U := by rw [e]
  simpa only [IsLocal, forall_mem_range] using key

/-- A side has one twin. -/
theorem IsTwin.unique {s : W.toFoam.Side} {s' s'' : V.toFoam.Side} (h : IsTwin W V s s')
    (h' : IsTwin W V s s'') : s' = s'' := by
  have e : range (V.vertex s'.1) = range (V.vertex s''.1) := by
    rw [range_vertex s', range_vertex s'', h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2]
  have ht : s'.1 = s''.1 := V.triangle_injective (by
    apply Finset.coe_injective
    simpa using e)
  exact Foam.eq_of_edge_eq ht (h.edge_eq.trans h'.edge_eq.symm)

/-- The first corners of a side of the walls over the set lie over one point of the web, outside
the interior. -/
theorem wall_upright (hW : HasWalls U W) (hU : StrictConvex ℝ U) {x : W.toFoam.Side}
    (hx : ¬ IsLocal U W x.1) (ha : (tail W.vertex x).1 ∈ U) (hb : (head W.vertex x).1 ∈ U) :
    (head W.vertex x).1 = (tail W.vertex x).1 ∧ (tail W.vertex x).1 ∈ webSupport Γ ∧
      (tail W.vertex x).1 ∉ interior U := by
  have sub := hW.2.2.1 x.1 (exists_of_not_isLocal hx)
  have ha' := (sub (subset_convexHull ℝ _ (mem_range_self x.2))).1
  refine ⟨?_, ha'.1, ha'.2⟩
  by_contra hne
  have hmid := (sub (convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_range_self x.2))
    (subset_convexHull ℝ _ (mem_range_self (x.2 + 1))) (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num))).1.2
  exact hmid (hU ha hb (Ne.symm hne) (by norm_num) (by norm_num) (by norm_num))

/-- A point of a triangle of the walls is over a segment under the triangle. -/
theorem exists_isOver_segment (hW : HasWalls U W) (hU : StrictConvex ℝ U) {t : Fin W.numTriangles}
    (ht : ∃ i, (W.vertex t i).1 ∉ U) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (range (W.vertex t))) :
    ∃ e, IsOver U W t e ∧ x.1 ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
  have hclosed : IsClosed (⋃ e ∈ {e | IsOver U W t e},
      Prod.fst (β := ℝ) ⁻¹' segment ℝ (Γ.tail e) (Γ.head e)) :=
    (Set.toFinite _).isClosed_biUnion fun e _ => by
      rw [← convexHull_pair]
      exact ((Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)).preimage continuous_fst
  have h := closure_minimal (s := wallPoints U W t) (fun y hy => ?_) hclosed
    (mem_closure_wallPoints hW hU ht hx)
  · simpa using h
  obtain ⟨hmem, hv, e, q, rfl, hq, hout⟩ := hy
  refine mem_biUnion (x := e) ⟨q, hq, hout, hv, hmem⟩ ?_
  show AffineMap.lineMap (Γ.tail e) (Γ.head e) q.1 ∈ segment ℝ (Γ.tail e) (Γ.head e)
  rw [segment_eq_image_lineMap]
  exact mem_image_of_mem _ (Ioo_subset_Icc_self hq.1)

/-- At a point of the rim of the set all segments of the web carry one set of pigments. -/
theorem colour_eq_through (hΓ : IsArcEnd U Γ) {γ : Fin Γ.numEdges → Finset (Fin N)}
    (hγ : Γ.IsColouring γ) {p : ℝ × ℝ} (hpU : p ∈ U) (hpint : p ∉ interior U)
    {e e' : Fin Γ.numEdges}
    (he : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) (he' : p ∈ segment ℝ (Γ.tail e') (Γ.head e')) :
    γ e = γ e' := by
  by_cases hne : e = e'
  · rw [hne]
  obtain ⟨h, h'⟩ := Γ.meet e e' hne ⟨he, he'⟩
  have hs : e ∈ Γ.segmentsThrough p :=
    PlaneWeb.mem_segmentsThrough.2 (h.imp Eq.symm fun h => Eq.symm h)
  have hdeg := Γ.degree p (h.imp (fun h => ⟨e, h.symm⟩) fun h => ⟨e, Eq.symm h⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  exact (hγ.eq_of_card_two hs (hdeg.resolve_right (hΓ.not_isVertex p hpU hpint)) e'
    (PlaneWeb.mem_segmentsThrough.2 (h'.imp Eq.symm fun h => Eq.symm h))).symm

/-- The pigments of a triangle over a segment are those of the segment. -/
theorem pigments_of_isOver (hW : HasWalls U W) (y : Colouring N W.toFoam)
    {t : Fin W.numTriangles} {e : Fin Γ.numEdges} (h : IsOver U W t e) :
    y.pigments t = W.bottomPigments y e :=
  congrArg y.1 (h.facet_bottom hW)

/-- The thickness of a triangle over a segment is that of the segment. -/
theorem thickness_of_isOver (hW : HasWalls U W) {t : Fin W.numTriangles} {e : Fin Γ.numEdges}
    (h : IsOver U W t e) : W.thickness (W.toFoam.facet t) = Γ.thickness e := by
  rw [h.facet_bottom hW]
  exact (W.bottomSide_spec e).2.2

/-- Along a binding the facets carry different pigments. -/
theorem pigments_ne_of_binding {α : Type} [DecidableEq α] {F : Foam α} (c : Colouring N F)
    {s s' : F.Side} (hb : IsBinding F.vertex s) (he : edge F.vertex s' = edge F.vertex s)
    (hne : s' ≠ s) : c.pigments s'.1 ≠ c.pigments s.1 := by
  obtain ⟨d, ⟨hd, hde⟩, -⟩ := Foam.existsUnique_thick hb
  have hmem : ∀ x : F.Side, edge F.vertex x = edge F.vertex s →
      x = d ∨ x = F.prev d ∨ x = F.prev (F.prev d) := fun x hx => by
    have : x ∈ sidesAlong F.vertex d := Foam.mem_sidesAlong.2 (hx.trans hde.symm)
    simpa [(Foam.sidesAlong_of_binding hd.1).2.2.2] using this
  have hpos : ∀ t, (c.pigments t).card ≠ 0 := fun t =>
    (Nat.pos_iff_ne_zero.1 (F.thickness_pos _)).imp fun h => (c.2.1 _).symm.trans h
  have hflow := F.flow d hd
  have hcard : ∀ t, (c.pigments t).card = F.thickness (facetOf F.vertex t) := fun t => c.2.1 _
  have hdis := c.disjoint_pigments_thin hd
  intro heq
  have hc := congrArg Finset.card heq
  have ha := hpos (F.prev d).1
  have hb' := hpos (F.prev (F.prev d)).1
  simp only [hcard] at hc ha hb'
  rcases hmem s' he with rfl | rfl | rfl <;> rcases hmem s rfl with h | h | h <;>
    first
      | (subst h; exact hne rfl)
      | (rw [h] at hc; omega)
      | (rw [h] at heq; rw [heq] at hdis
         exact hpos _ (Finset.card_eq_zero.2 (disjoint_self.1 hdis)))

/-- A triangle with two given vertices has a side along them. -/
theorem exists_side_of_mem {x : W.toFoam.Side} {t : Fin W.numTriangles}
    (ha : tail W.vertex x ∈ range (W.vertex t)) (hb : head W.vertex x ∈ range (W.vertex t)) :
    ∃ k, edge W.vertex (t, k) = edge W.vertex x := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  have hmn : m ≠ n := fun h => Foam.tail_ne_head x (hm.symm.trans (h ▸ hn))
  obtain ⟨k, hk⟩ := exists_edge_eq (W := W) (t := t) hmn
  exact ⟨k, by rw [hk, hm, hn]; rfl⟩

/-- Over an end of an inner segment along every upright edge there is a side of the walls. -/
theorem exists_wall_of_isEnd (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    {x : W.toFoam.Side} {p : ℝ × ℝ} (ha : (tail W.vertex x).1 = p) (hb : (head W.vertex x).1 = p)
    (hpU : p ∈ U) (hp : IsEnd U Γ p) :
    ∃ z : W.toFoam.Side, edge W.vertex z = edge W.vertex x ∧ ¬ IsLocal U W z.1 := by
  classical
  obtain ⟨f, hf⟩ := hp
  have hfm : f ∈ innerAt U Γ p := by simp [hf]
  obtain ⟨hfp, hfin⟩ := Finset.mem_filter.1 hfm
  have hdeg := Γ.degree p
    ((PlaneWeb.mem_segmentsThrough.1 hfp).imp (fun h => ⟨f, h⟩) fun h => ⟨f, h⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  obtain ⟨e, hep, hne⟩ := Finset.exists_mem_ne (s := Γ.segmentsThrough p)
    (by rcases hdeg with h | h <;> exact lt_of_lt_of_eq (by norm_num) h.symm) f
  have hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U := by
    by_contra hin
    rw [not_or, not_not, not_not] at hin
    have : e ∈ innerAt U Γ p := Finset.mem_filter.2 ⟨hep, hin⟩
    rw [hf, Finset.mem_singleton] at this
    exact hne this
  have hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    rcases PlaneWeb.mem_segmentsThrough.1 hep with h | h <;> rw [← h]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  obtain ⟨t, ht, hti, htj, -⟩ := exists_wall_upright hW hU hΓ hout hpe hpe (t₀ := x.1)
    (i := x.2) (j := x.2 + 1) (by omega) ha hb
  obtain ⟨k, hk⟩ := exists_side_of_mem (x := x) hti htj
  exact ⟨(t, k), hk, ht.not_isLocal hW⟩

/-- A side of the walls at an inner segment lies over an end of it. -/
theorem isEnd_of_wall (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    {z : W.toFoam.Side} (hz : ¬ IsLocal U W z.1) {p : ℝ × ℝ} (ha : (tail W.vertex z).1 = p)
    (hb : (head W.vertex z).1 = p) (hpU : p ∈ U) (hne : (innerAt U Γ p).Nonempty) :
    IsEnd U Γ p := by
  obtain ⟨e, he, hpe, -⟩ := exists_wall_direction hW hU (exists_of_not_isLocal hz)
    (show z.2 ≠ z.2 + 1 by omega) (show z.2 ≠ z.2 + 2 by omega)
    (show z.2 + 1 ≠ z.2 + 2 by omega) ha hb
  obtain ⟨f, hf⟩ := hne
  exact ⟨f, (innerAt_outer hΓ hpU hf he hpe).2.1⟩

/-- Over an end of an inner segment there is no second side of the walls along an edge. -/
theorem wall_unique (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    {z z' : W.toFoam.Side} (hz : ¬ IsLocal U W z.1) (hz' : ¬ IsLocal U W z'.1) {p : ℝ × ℝ}
    (ha : (tail W.vertex z).1 = p) (hb : (head W.vertex z).1 = p) (hpU : p ∈ U)
    (hne : (innerAt U Γ p).Nonempty) (he : edge W.vertex z' = edge W.vertex z) : z' = z := by
  refine Foam.eq_of_edge_eq ?_ he
  rcases Foam.ends_of_edge_eq he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact (eq_of_walls_upright hW hU hΓ hpU hne (exists_of_not_isLocal hz)
      (exists_of_not_isLocal hz') (show z.2 ≠ z.2 + 1 by omega) ha hb h₁ h₂).symm
  · exact (eq_of_walls_upright hW hU hΓ hpU hne (exists_of_not_isLocal hz)
      (exists_of_not_isLocal hz') (show z.2 ≠ z.2 + 1 by omega) ha hb h₂ h₁).symm

/-- Over another point of the web a side of the walls has a second one beside it. -/
theorem two_walls (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    {z : W.toFoam.Side} {p : ℝ × ℝ} (ha : (tail W.vertex z).1 = p) (hb : (head W.vertex z).1 = p)
    (hpU : p ∈ U) (hpi : p ∉ interior U) (hsupp : p ∈ webSupport Γ) (h0 : innerAt U Γ p = ∅) :
    ∃ z₁ z₂ : W.toFoam.Side, ∃ e₁ e₂, z₁ ≠ z₂ ∧ edge W.vertex z₁ = edge W.vertex z ∧
      edge W.vertex z₂ = edge W.vertex z ∧ IsOver U W z₁.1 e₁ ∧ IsOver U W z₂.1 e₂ ∧
      p ∈ segment ℝ (Γ.tail e₁) (Γ.head e₁) ∧ p ∈ segment ℝ (Γ.tail e₂) (Γ.head e₂) := by
  obtain ⟨t, t', e, e', hne, ht, ht', hpe, hpe', ha₁, hb₁, ha₂, hb₂⟩ :=
    exists_two_walls_upright hW hU hΓ hpU hpi hsupp h0 (t₀ := z.1) (i := z.2) (j := z.2 + 1)
      (by omega) ha hb
  obtain ⟨k, hk⟩ := exists_side_of_mem (x := z) ha₁ hb₁
  obtain ⟨k', hk'⟩ := exists_side_of_mem (x := z) ha₂ hb₂
  exact ⟨(t, k), (t', k'), e, e', fun h => hne (congrArg Prod.fst h), hk, hk', ht, ht', hpe,
    hpe'⟩

/-- **In a coloured foam** walls meet the piece along edges over ends of inner segments only. -/
theorem isEnd_of_mixed (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    (y : Colouring N W.toFoam) {s z : W.toFoam.Side} (hs : IsLocal U W s.1)
    (hz : ¬ IsLocal U W z.1) (he : edge W.vertex z = edge W.vertex s) :
    ∃ p ∈ U, (tail W.vertex z).1 = p ∧ (head W.vertex z).1 = p ∧ IsEnd U Γ p := by
  classical
  have hzU : (tail W.vertex z).1 ∈ U ∧ (head W.vertex z).1 ∈ U := by
    rcases Foam.ends_of_edge_eq he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;>
      exact ⟨hs _, hs _⟩
  obtain ⟨hb, hsupp, hint⟩ := wall_upright hW hU hz hzU.1 hzU.2
  set p := (tail W.vertex z).1
  refine ⟨p, hzU.1, rfl, hb, isEnd_of_wall hW hU hΓ hz rfl hb hzU.1 ?_⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  obtain ⟨z₁, z₂, e₁, e₂, hne12, h₁, h₂, ho₁, ho₂, hp₁, hp₂⟩ :=
    two_walls hW hU hΓ rfl hb hzU.1 hint hsupp hne
  have hb₁ : IsBinding W.vertex z₁ := by
    refine le_antisymm (W.sides_le z₁) (?_ : 3 ≤ (sidesAlong W.vertex z₁).card)
    refine (Finset.card_eq_three.2 ⟨z₁, z₂, s, hne12,
      fun h => ho₁.not_isLocal hW (h ▸ hs), fun h => ho₂.not_isLocal hW (h ▸ hs), rfl⟩).ge.trans
      (Finset.card_le_card fun w hw => Foam.mem_sidesAlong.2 ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [rfl, h₂.trans h₁.symm, (h₁.trans he).symm]
  refine pigments_ne_of_binding y hb₁ (h₂.trans h₁.symm) hne12.symm ?_
  rw [pigments_of_isOver hW y ho₁, pigments_of_isOver hW y ho₂]
  exact colour_eq_through hΓ (FoamBetween.isColouring_bottomPigments W y) hzU.1 hint hp₂ hp₁

namespace LooksAlike

/-- The relation is symmetric. -/
theorem symm (L : LooksAlike U W V) : LooksAlike U V W :=
  ⟨L.strict, L.walls', L.walls, L.arcs', L.arcs, L.inner.symm, L.pieces.symm⟩

/-- A side of the piece has a twin of equal thickness. -/
theorem exists_twin (L : LooksAlike U W V) {s : W.toFoam.Side} (hs : IsLocal U W s.1) :
    ∃ s', IsTwin W V s s' ∧ V.thickness (V.toFoam.facet s'.1) =
      W.thickness (W.toFoam.facet s.1) := by
  obtain ⟨t, k⟩ := s
  have h : (W.vertex t, W.thickness (W.toFoam.facet t)) ∈ localPieces U W :=
    ⟨t, 0, hs, by simp, rfl⟩
  rw [L.pieces] at h
  obtain ⟨t', r, -, h₁, h₂⟩ := h
  refine ⟨(t', k + r), ⟨?_, ?_, ?_⟩, h₂.symm⟩
  · exact (congrFun h₁ k).symm
  · show V.vertex t' (k + r + 1) = W.vertex t (k + 1)
    rw [add_right_comm]
    exact (congrFun h₁ (k + 1)).symm
  · show V.vertex t' (k + r + 2) = W.vertex t (k + 2)
    rw [add_right_comm]
    exact (congrFun h₁ (k + 2)).symm

/-- The end of an inner segment is one in both webs, equally thick. -/
theorem exists_innerAt (L : LooksAlike U W V) {p : ℝ × ℝ} {f : Fin Γ.numEdges}
    (hf : f ∈ innerAt U Γ p) :
    ∃ f' ∈ innerAt U Δ p, Δ.tail f' = Γ.tail f ∧ Δ.head f' = Γ.head f ∧
      Δ.thickness f' = Γ.thickness f := by
  classical
  obtain ⟨hfp, hfin⟩ := Finset.mem_filter.1 hf
  have h : (Γ.tail f, Γ.head f, Γ.thickness f) ∈ innerSegments U Γ :=
    ⟨f, hfin.1, hfin.2, rfl⟩
  rw [L.inner] at h
  obtain ⟨f', h₁, h₂, he⟩ := h
  obtain ⟨et, eh, eth⟩ : Γ.tail f = Δ.tail f' ∧ Γ.head f = Δ.head f' ∧
      Γ.thickness f = Δ.thickness f' := by simpa [Prod.ext_iff] using he
  refine ⟨f', Finset.mem_filter.2 ⟨PlaneWeb.mem_segmentsThrough.2 ?_, h₁, h₂⟩, et.symm, eh.symm,
    eth.symm⟩
  exact et ▸ eh ▸ PlaneWeb.mem_segmentsThrough.1 hfp

/-- Ends of inner segments are the same in both webs. -/
theorem isEnd_iff (L : LooksAlike U W V) (p : ℝ × ℝ) : IsEnd U Γ p ↔ IsEnd U Δ p := by
  have one : ∀ {A A' B B' : PlaneWeb} {X : FoamBetween A A'} {Y : FoamBetween B B'},
      LooksAlike U X Y → IsEnd U A p → IsEnd U B p := by
    intro A A' B B' X Y M ⟨f, hf⟩
    obtain ⟨f', hf', -⟩ := M.exists_innerAt (f := f) (p := p) (by simp [hf])
    refine ⟨f', Finset.eq_singleton_iff_unique_mem.2 ⟨hf', fun g hg => ?_⟩⟩
    obtain ⟨g', hg', hgt, hgh, -⟩ := M.symm.exists_innerAt hg
    obtain ⟨f'', hf'', hft, hfh, -⟩ := M.symm.exists_innerAt hf'
    rw [hf, Finset.mem_singleton] at hg' hf''
    subst hg' hf''
    exact PlaneWeb.eq_of_ends B (by rw [← hgt, ← hgh, hft, hfh])
  exact ⟨one L, one L.symm⟩

/-- The inner segments at a point are there in both webs. -/
theorem innerAt_nonempty (L : LooksAlike U W V) {p : ℝ × ℝ} (h : (innerAt U Γ p).Nonempty) :
    (innerAt U Δ p).Nonempty := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf', -⟩ := L.exists_innerAt hf
  exact ⟨f', hf'⟩

/-- The walls of the second foam too meet the piece over ends of inner segments only. -/
theorem isEnd_of_mixed' (L : LooksAlike U W V) (y : Colouring N W.toFoam) {s' z : V.toFoam.Side}
    (hs : IsLocal U V s'.1) (hz : ¬ IsLocal U V z.1) (he : edge V.vertex z = edge V.vertex s') :
    ∃ p ∈ U, (tail V.vertex z).1 = p ∧ (head V.vertex z).1 = p ∧ IsEnd U Δ p := by
  classical
  have hzU : (tail V.vertex z).1 ∈ U ∧ (head V.vertex z).1 ∈ U := by
    rcases Foam.ends_of_edge_eq he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;>
      exact ⟨hs _, hs _⟩
  obtain ⟨hb, hsupp, hint⟩ := wall_upright L.walls' L.strict hz hzU.1 hzU.2
  set p := (tail V.vertex z).1
  refine ⟨p, hzU.1, rfl, hb, ?_⟩
  by_contra hnot
  have hempty : innerAt U Δ p = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun hne =>
    hnot (isEnd_of_wall L.walls' L.strict L.arcs' hz rfl hb hzU.1 hne)
  obtain ⟨s, hst, -⟩ := L.symm.exists_twin hs
  have hsl : IsLocal U W s.1 := hst.isLocal_iff.2 hs
  -- in the coloured foam only sides of the piece lie along the edge
  have hends : (tail W.vertex s).1 = p ∧ (head W.vertex s).1 = p := by
    rw [hst.1, hst.2.1]
    rcases Foam.ends_of_edge_eq he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨by rw [← h₁], by rw [← h₂]; exact hb⟩
    · exact ⟨by rw [← h₂]; exact hb, by rw [← h₁]⟩
  have hloc : ∀ x : W.toFoam.Side, edge W.vertex x = edge W.vertex s → IsLocal U W x.1 := by
    intro x hx
    by_contra hxl
    obtain ⟨q, -, hq, -, hend⟩ := isEnd_of_mixed L.walls L.strict L.arcs y hsl hxl hx
    have hqp : q = p := by
      rcases Foam.ends_of_edge_eq hx with ⟨h₁, -⟩ | ⟨h₁, -⟩
      · rw [← hq, h₁, hends.1]
      · rw [← hq, h₁, hends.2]
    exact hnot ((L.isEnd_iff p).1 (hqp ▸ hend))
  have htwo : 2 ≤ (sidesAlong W.vertex s).card := by
    have h1 : 0 < (sidesAlong W.vertex s).card :=
      Finset.card_pos.2 ⟨s, Foam.mem_sidesAlong_self s⟩
    by_contra hlt
    have hne : (tail W.vertex s).2 ≠ (head W.vertex s).2 := fun h =>
      Foam.tail_ne_head s (Prod.ext (hends.1.trans hends.2.symm) h)
    rcases W.boundary_mem_planes s (show (sidesAlong W.vertex s).card = 1 by omega) with
      ⟨a, b⟩ | ⟨a, b⟩ <;> exact hne (a.trans b.symm)
  have htw : ∀ x ∈ sidesAlong W.vertex s, ∃ x' : V.toFoam.Side, IsTwin W V x x' := fun x hx =>
    (L.exists_twin (hloc x (Foam.mem_sidesAlong.1 hx))).imp fun _ h => h.1
  choose φ hφ using htw
  obtain ⟨z₁, z₂, e₁, e₂, hne12, h₁, h₂, ho₁, ho₂, -, -⟩ :=
    two_walls L.walls' L.strict L.arcs' (z := z) rfl hb hzU.1 hint hsupp hempty
  have hsub : insert z₁ (insert z₂ ((sidesAlong W.vertex s).attach.image
      fun x => φ x.1 x.2)) ⊆ sidesAlong V.vertex z := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_image] at hw
    refine Foam.mem_sidesAlong.2 ?_
    rcases hw with rfl | rfl | ⟨x, -, rfl⟩
    · exact h₁
    · exact h₂
    · exact ((hφ x.1 x.2).edge_eq.trans (Foam.mem_sidesAlong.1 x.2)).trans
        (hst.edge_eq.trans he.symm)
  have hcard := (Finset.card_le_card hsub).trans (V.sides_le z)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective, Finset.card_attach] at hcard
  · omega
  · intro x x' h
    refine Subtype.ext (IsTwin.unique (hφ x.1 x.2).symm ?_)
    rw [show φ x.1 x.2 = φ x'.1 x'.2 from h]
    exact (hφ x'.1 x'.2).symm
  · simp only [Finset.mem_image, not_exists, not_and]
    intro x _ h
    exact ho₂.not_isLocal L.walls'
      (h ▸ (hφ x.1 x.2).isLocal_iff.2 (hloc _ (Foam.mem_sidesAlong.1 x.2)))
  · simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨hne12, fun x _ h => ?_⟩
    exact ho₁.not_isLocal L.walls'
      (h ▸ (hφ x.1 x.2).isLocal_iff.2 (hloc _ (Foam.mem_sidesAlong.1 x.2)))

/-- Over one end of inner segments the triangles of the walls have one thickness. -/
theorem thickness_wall (L : LooksAlike U W V) {z : W.toFoam.Side} {z' : V.toFoam.Side}
    (hz : ¬ IsLocal U W z.1) (hz' : ¬ IsLocal U V z'.1) {p : ℝ × ℝ} (hpU : p ∈ U)
    (ha : (tail W.vertex z).1 = p) (ha' : (tail V.vertex z').1 = p) (hend : IsEnd U Γ p) :
    V.thickness (V.toFoam.facet z'.1) = W.thickness (W.toFoam.facet z.1) := by
  classical
  obtain ⟨f, hf⟩ := hend
  obtain ⟨f', hf', -, -, hth⟩ := L.exists_innerAt (f := f) (p := p) (by simp [hf])
  have key : ∀ {A A' : PlaneWeb} {X : FoamBetween A A'}, HasWalls U X → IsArcEnd U A →
      ∀ {x : X.toFoam.Side}, ¬ IsLocal U X x.1 → (tail X.vertex x).1 = p →
        ∀ {g}, g ∈ innerAt U A p → X.thickness (X.toFoam.facet x.1) = A.thickness g := by
    intro A A' X hX hA x hx hxp g hg
    obtain ⟨e, ho, hpe⟩ := exists_isOver_segment hX L.strict (exists_of_not_isLocal hx)
      (subset_convexHull ℝ _ (mem_range_self x.2))
    rw [thickness_of_isOver hX ho]
    rw [show (X.vertex x.1 x.2).1 = p from hxp] at hpe
    obtain ⟨hep, -, hall⟩ := innerAt_outer hA hpU hg (ho.outer hX) hpe
    have hne : e ≠ g := fun h => by
      subst h
      exact (ho.outer hX).elim (· (Finset.mem_filter.1 hg).2.1) (· (Finset.mem_filter.1 hg).2.2)
    obtain ⟨x', hA', hne', -, hth'⟩ := PlaneWeb.exists_opposite hep
      (by rw [hall, Finset.card_pair hne])
    have hx' : x' ∈ ({e, g} : Finset _) := hall ▸ hA' ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rw [← hth', hx'.resolve_left hne'.symm]
  rw [key L.walls' L.arcs' hz' ha' hf', key L.walls L.arcs hz ha (g := f) (by simp [hf]), hth]

/-- **The sides along an edge of the piece:** each has a partner in the other foam, of equal
thickness, and one only. -/
theorem exists_corresponds (L : LooksAlike U W V) (y : Colouring N W.toFoam)
    {s : W.toFoam.Side} (hs : IsLocal U W s.1) {s' : V.toFoam.Side} (hs' : IsTwin W V s s') :
    (∀ x, edge W.vertex x = edge W.vertex s → ∃ x', edge V.vertex x' = edge V.vertex s' ∧
      Corresponds U W V x x') ∧
    (∀ x', edge V.vertex x' = edge V.vertex s' → ∃ x, edge W.vertex x = edge W.vertex s ∧
      Corresponds U W V x x') ∧
    ∀ x x₁ x' x₁', edge W.vertex x = edge W.vertex s → edge W.vertex x₁ = edge W.vertex s →
      edge V.vertex x' = edge V.vertex s' → edge V.vertex x₁' = edge V.vertex s' →
      Corresponds U W V x x' → Corresponds U W V x₁ x₁' →
      (x = x₁ ↔ x' = x₁') ∧
        V.thickness (V.toFoam.facet x'.1) = W.thickness (W.toFoam.facet x.1) := by
  have hs'l : IsLocal U V s'.1 := hs'.isLocal_iff.2 hs
  have fst : ∀ {A A' : PlaneWeb} {X : FoamBetween A A'} {x u : X.toFoam.Side} {p : ℝ × ℝ},
      edge X.vertex x = edge X.vertex u → (tail X.vertex u).1 = p → (head X.vertex u).1 = p →
      (tail X.vertex x).1 = p ∧ (head X.vertex x).1 = p := by
    intro A A' X x u p he h₁ h₂
    rcases Foam.ends_of_edge_eq he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> simp [e₁, e₂, h₁, h₂]
  have upright : ∀ {z : W.toFoam.Side}, edge W.vertex z = edge W.vertex s →
      ¬ IsLocal U W z.1 → ∃ p ∈ U, IsEnd U Γ p ∧ (tail W.vertex s).1 = p ∧
        (head W.vertex s).1 = p := by
    intro z hz hzl
    obtain ⟨p, hpU, h₁, h₂, hend⟩ := isEnd_of_mixed L.walls L.strict L.arcs y hs hzl hz
    exact ⟨p, hpU, hend, fst hz.symm h₁ h₂⟩
  have upright' : ∀ {z : V.toFoam.Side}, edge V.vertex z = edge V.vertex s' →
      ¬ IsLocal U V z.1 → ∃ p ∈ U, IsEnd U Γ p ∧ (tail V.vertex s').1 = p ∧
        (head V.vertex s').1 = p := by
    intro z hz hzl
    obtain ⟨p, hpU, h₁, h₂, hend⟩ := L.isEnd_of_mixed' y hs'l hzl hz
    exact ⟨p, hpU, (L.isEnd_iff p).2 hend, fst hz.symm h₁ h₂⟩
  refine ⟨fun x hx => ?_, fun x' hx' => ?_, fun x x₁ x' x₁' hx hx₁ hx' hx₁' hc hc₁ => ?_⟩
  · by_cases hxl : IsLocal U W x.1
    · obtain ⟨x', hx', -⟩ := L.exists_twin hxl
      exact ⟨x', hx'.edge_eq.trans (hx.trans hs'.edge_eq.symm), Or.inl ⟨hxl, hx'⟩⟩
    · obtain ⟨p, hpU, hend, h₁, h₂⟩ := upright hx hxl
      obtain ⟨z, hz, hzl⟩ := exists_wall_of_isEnd L.walls' L.strict L.arcs' (x := s')
        (p := p) (by rw [hs'.1, h₁]) (by rw [hs'.2.1, h₂]) hpU ((L.isEnd_iff p).1 hend)
      exact ⟨z, hz, Or.inr ⟨hxl, hzl⟩⟩
  · by_cases hxl : IsLocal U V x'.1
    · obtain ⟨x, hxx, -⟩ := L.symm.exists_twin hxl
      exact ⟨x, hxx.edge_eq.trans (hx'.trans hs'.edge_eq), Or.inl
        ⟨hxx.isLocal_iff.2 hxl, hxx.symm⟩⟩
    · obtain ⟨p, hpU, hend, h₁, h₂⟩ := upright' hx' hxl
      obtain ⟨z, hz, hzl⟩ := exists_wall_of_isEnd L.walls L.strict L.arcs (x := s)
        (p := p) (by rw [← hs'.1, h₁]) (by rw [← hs'.2.1, h₂]) hpU hend
      exact ⟨z, hz, Or.inr ⟨hzl, hxl⟩⟩
  rcases hc with ⟨hl, ht⟩ | ⟨hl, hl'⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro rfl
      rcases hc₁ with ⟨-, ht₁⟩ | ⟨hl₁, -⟩
      exacts [ht.unique ht₁, absurd hl hl₁]
    · rintro rfl
      rcases hc₁ with ⟨-, ht₁⟩ | ⟨-, hl₁'⟩
      exacts [ht.symm.unique ht₁.symm, absurd (ht.isLocal_iff.2 hl) hl₁']
    · obtain ⟨x'', hx'', hth⟩ := L.exists_twin hl
      rw [ht.unique hx'', hth]
  · obtain ⟨p, hpU, hend, h₁, h₂⟩ := upright hx hl
    obtain ⟨a₁, b₁⟩ := fst hx h₁ h₂
    obtain ⟨a₁', b₁'⟩ := fst hx' (p := p) (by rw [hs'.1, h₁]) (by rw [hs'.2.1, h₂])
    have hne : (innerAt U Γ p).Nonempty := hend.elim fun f hf => ⟨f, by simp [hf]⟩
    refine ⟨⟨?_, ?_⟩, L.thickness_wall hl hl' hpU a₁ a₁' hend⟩
    · rintro rfl
      rcases hc₁ with ⟨hl₁, -⟩ | ⟨-, hl₁'⟩
      · exact absurd hl₁ hl
      · exact (wall_unique L.walls' L.strict L.arcs' hl' hl₁' a₁' b₁' hpU (L.innerAt_nonempty hne)
          (hx₁'.trans hx'.symm)).symm
    · rintro rfl
      rcases hc₁ with ⟨hl₁, ht₁⟩ | ⟨hl₁, -⟩
      · exact absurd (ht₁.isLocal_iff.2 hl₁) hl'
      · exact (wall_unique L.walls L.strict L.arcs hl hl₁ a₁ b₁ hpU hne (hx₁.trans hx.symm)).symm

end LooksAlike

end FloerLinks.OneLine
