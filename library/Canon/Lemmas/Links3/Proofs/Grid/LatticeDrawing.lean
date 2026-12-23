import Canon.Lemmas.Grid.CubicalKnot.Layers
import Canon.Published3.Combinatorics.StraightLineEmbedding

/-!
# Straight drawings of the lattice graph

A proof about polygons in the cubical lattice draws the edges between the vertices of a set `S` as
segments, and asks that two segments meet only in a common end (`Grid.Cubical.IsEdgeEmbedding`).
This says that the drawing is an official straight-line embedding of the graph that consists of
these edges and their ends.
-/

open Set Grid.Cubical

namespace Published3.Links.LatticeDrawing

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set Vertex} {f : Vertex → E}

/-- The graph of the edges of the cubical lattice between the vertices of a set `S`. Its vertices
are the ends of these edges. -/
def edgeGraph (S : Set Vertex) : SimpleGraph {v : Vertex // v ∈ S ∧ ∃ w ∈ S, Adjacent v w} where
  Adj v w := Adjacent v w
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by simp [Adjacent] at h⟩

/-- An edge from `a` up to `b` between vertices of `S`. -/
def IsUpward (S : Set Vertex) (a b : Vertex) : Prop :=
  a ∈ S ∧ b ∈ S ∧ Adjacent a b ∧ b.level = a.level + 1

/-- A point on an edge has a time on the edge when it is directed upwards. -/
theorem exists_isUpward {v w : Vertex} (hv : v ∈ S) (hw : w ∈ S) (h : Adjacent v w) {p : E}
    (hp : p ∈ segment ℝ (f v) (f w)) : ∃ a b, IsUpward S a b ∧ ({a, b} : Set Vertex) = {v, w} ∧
      ∃ s ∈ Icc (0 : ℝ) 1, (1 - s) • f a + s • f b = p := by
  rcases h.level_eq_or with hl | hl
  · rw [segment_eq_image] at hp
    exact ⟨v, w, ⟨hv, hw, h, hl⟩, rfl, hp⟩
  · rw [segment_symm, segment_eq_image] at hp
    exact ⟨w, v, ⟨hw, hv, h.symm, hl⟩, pair_comm _ _, hp⟩

/-- Every vertex of the graph is an end of an edge. -/
theorem exists_isEdgeEnd (f : Vertex → E) {v : Vertex} (hv : v ∈ S ∧ ∃ w ∈ S, Adjacent v w) :
    ∃ a b, IsUpward S a b ∧ ∃ s ∈ Icc (0 : ℝ) 1, IsEdgeEnd a b s v ∧
      (1 - s) • f a + s • f b = f v := by
  obtain ⟨hv, w, hw, h⟩ := hv
  rcases h.level_eq_or with hl | hl
  · exact ⟨v, w, ⟨hv, hw, h, hl⟩, 0, ⟨le_rfl, zero_le_one⟩, Or.inl ⟨rfl, rfl⟩, by simp⟩
  · exact ⟨w, v, ⟨hw, hv, h.symm, hl⟩, 1, ⟨zero_le_one, le_rfl⟩, Or.inr ⟨rfl, rfl⟩, by simp⟩

/-- At one time an edge has at most one end. -/
theorem isEdgeEnd_unique {a b v w : Vertex} {s : ℝ} (hv : IsEdgeEnd a b s v)
    (hw : IsEdgeEnd a b s w) : v = w := by
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all

/-- An end of an edge is one of its two vertices. -/
theorem mem_of_isEdgeEnd {a b v : Vertex} {s : ℝ} (hv : IsEdgeEnd a b s v) :
    v ∈ ({a, b} : Set Vertex) :=
  hv.imp And.right And.right

/-- A point of a segment that is an end point is reached at the time of this end. -/
theorem isEdgeEnd_of_eq {a b v : Vertex} {s : ℝ} (hab : f a ≠ f b) (hv : v ∈ ({a, b} : Set Vertex))
    (h : (1 - s) • f a + s • f b = f v) : IsEdgeEnd a b s v := by
  rcases hv with rfl | rfl
  · refine Or.inl ⟨?_, rfl⟩
    have h' : s • (f b - f v) = 0 := by
      rw [← sub_eq_zero.2 h]
      module
    exact (smul_eq_zero.1 h').resolve_right (sub_ne_zero.2 hab.symm)
  · refine Or.inr ⟨?_, rfl⟩
    have h' : (1 - s) • (f a - f v) = 0 := by
      rw [← sub_eq_zero.2 h]
      module
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right (sub_ne_zero.2 hab))).symm

/-- **Straight drawings of lattice edges.** Let `S` be a set of vertices of the cubical lattice and
`f` a map of the vertices to a real vector space. The edges between vertices of `S` are embedded by
`f` in the sense of `Grid.Cubical.IsEdgeEmbedding` exactly when `f` is an official straight-line
embedding of the graph of these edges. -/
theorem isEdgeEmbedding_iff (S : Set Vertex) (f : Vertex → E) :
    IsEdgeEmbedding S f ↔ IsStraightLineEmbedding (edgeGraph S) fun v => f v := by
  constructor
  · intro h
    have key : ∀ {a b c d}, IsUpward S a b → IsUpward S c d → ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ t ∈ Icc (0 : ℝ) 1, (1 - s) • f a + s • f b = (1 - t) • f c + t • f d →
          (a = c ∧ b = d ∧ s = t) ∨ ∃ w, IsEdgeEnd a b s w ∧ IsEdgeEnd c d t w :=
      fun ⟨ha, hb, hab, hl⟩ ⟨hc, hd, hcd, hl'⟩ => h _ ha _ hb _ hc _ hd hab hcd hl hl'
    refine ⟨fun v w hvw => ?_, fun {u v w} hvw hu => ?_, fun {v w x y} hvw hxy hne p hp => ?_⟩
    · obtain ⟨a, b, hab, s, hs, hav, he⟩ := exists_isEdgeEnd f v.2
      obtain ⟨c, d, hcd, t, ht, hcw, he'⟩ := exists_isEdgeEnd f w.2
      rcases key hab hcd s hs t ht (he.trans (hvw.trans he'.symm)) with
        ⟨rfl, rfl, rfl⟩ | ⟨u, hu, hu'⟩
      · exact Subtype.ext (isEdgeEnd_unique hav hcw)
      · exact Subtype.ext ((isEdgeEnd_unique hav hu).trans (isEdgeEnd_unique hu' hcw))
    · obtain ⟨a, b, hab, hs', s, hs, he⟩ := exists_isUpward v.2.1 w.2.1 hvw hu
      obtain ⟨c, d, hcd, t, ht, hcu, he'⟩ := exists_isEdgeEnd f u.2
      have hmem : (u : Vertex) ∈ ({a, b} : Set Vertex) := by
        rcases key hab hcd s hs t ht (he.trans he'.symm) with ⟨rfl, rfl, rfl⟩ | ⟨z, hz, hz'⟩
        · exact mem_of_isEdgeEnd hcu
        · exact isEdgeEnd_unique hz' hcu ▸ mem_of_isEdgeEnd hz
      rw [hs'] at hmem
      exact hmem.imp Subtype.ext Subtype.ext
    · obtain ⟨a, b, hab, hs', s, hs, he⟩ := exists_isUpward v.2.1 w.2.1 hvw hp.1
      obtain ⟨c, d, hcd, ht', t, ht, he'⟩ := exists_isUpward x.2.1 y.2.1 hxy hp.2
      rcases key hab hcd s hs t ht (he.trans he'.symm) with ⟨rfl, rfl, rfl⟩ | ⟨z, hz, hz'⟩
      · refine absurd (Sym2.eq_iff.2 ?_) hne
        exact (Set.pair_eq_pair_iff.1 (hs'.symm.trans ht')).imp (And.imp Subtype.ext Subtype.ext)
          (And.imp Subtype.ext Subtype.ext)
      · have hzp : f z = p := by
          rw [← he]
          rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        have h₁ := mem_of_isEdgeEnd hz
        have h₂ := mem_of_isEdgeEnd hz'
        rw [hs'] at h₁
        rw [ht'] at h₂
        rcases h₁ with rfl | rfl
        · exact ⟨v, ⟨Or.inl rfl, h₂.imp Subtype.ext Subtype.ext⟩, hzp⟩
        · exact ⟨w, ⟨Or.inr rfl, h₂.imp Subtype.ext Subtype.ext⟩, hzp⟩
  · intro h a ha b hb c hc d hd hab hcd hl hl' s hs t ht he
    let va : {v : Vertex // v ∈ S ∧ ∃ w ∈ S, Adjacent v w} := ⟨a, ha, b, hb, hab⟩
    let vb : {v : Vertex // v ∈ S ∧ ∃ w ∈ S, Adjacent v w} := ⟨b, hb, a, ha, hab.symm⟩
    let vc : {v : Vertex // v ∈ S ∧ ∃ w ∈ S, Adjacent v w} := ⟨c, hc, d, hd, hcd⟩
    let vd : {v : Vertex // v ∈ S ∧ ∃ w ∈ S, Adjacent v w} := ⟨d, hd, c, hc, hcd.symm⟩
    have hne : ∀ {x y : {v : Vertex // v ∈ S ∧ ∃ w ∈ S, Adjacent v w}}, (edgeGraph S).Adj x y →
        f x ≠ f y := fun hxy e => hxy.ne (h.injective e)
    by_cases hsym : s(va, vb) = s(vc, vd)
    · left
      rcases Sym2.eq_iff.1 hsym with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · obtain rfl : a = c := congrArg Subtype.val h₁
        obtain rfl : b = d := congrArg Subtype.val h₂
        refine ⟨rfl, rfl, ?_⟩
        have h' : (s - t) • (f b - f a) = 0 := by
          rw [← sub_eq_zero.2 he]
          module
        exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right
          (sub_ne_zero.2 (hne (x := vb) (y := va) hab.symm)))
      · obtain rfl : a = d := congrArg Subtype.val h₁
        obtain rfl : b = c := congrArg Subtype.val h₂
        omega
    · right
      obtain ⟨u, ⟨hu, hu'⟩, hup⟩ := h.inter_subset (v := va) (w := vb) (x := vc) (y := vd) hab hcd
        hsym ⟨by rw [segment_eq_image]; exact ⟨s, hs, rfl⟩,
          by rw [segment_eq_image]; exact ⟨t, ht, he.symm⟩⟩
      exact ⟨u, isEdgeEnd_of_eq (hne (x := va) (y := vb) hab)
          (hu.imp (congrArg Subtype.val) (congrArg Subtype.val)) hup.symm,
        isEdgeEnd_of_eq (hne (x := vc) (y := vd) hcd)
          (hu'.imp (congrArg Subtype.val) (congrArg Subtype.val)) (he.symm.trans hup.symm)⟩

end Published3.Links.LatticeDrawing
