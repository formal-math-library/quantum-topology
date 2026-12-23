import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Coherent
import Canon.CombinatorialMap.Homology
import Canon.Lemmas.Links2.SameCycle
import Canon.Lemmas.Port.Combinatorics.TriangleSurface.Euler

/-!
# The combinatorial map of a closed triangulated surface

A closed surface made of triangles with a coherent orientation is a cell decomposition of a closed
oriented surface, so it has a combinatorial map, with the same vertices and edges and the triangles
as faces.  The sums of the proofs over the triangles at an edge and over the edges at a vertex, with
coefficients modulo 2, are the boundary maps of this combinatorial map.

## Main definitions and results

* `Published2.Links.TriangleSurface.combinatorialMap`: the combinatorial map.
* `Published2.Links.TriangleSurface.coboundary_eq_sum_star`: `Canon.TriangleSurface.coboundary` is
  the sum of the boundaries `CombinatorialMapB.star` of the triangles.
* `Published2.Links.TriangleSurface.boundary_combinatorialMap`,
  `Published2.Links.TriangleSurface.edgeSumMap_eq_boundary`: `Canon.TriangleSurface.edgeSum` and
  `Canon.TriangleSurface.edgeSumMap` are the boundary map `CombinatorialMapB.boundary`.
* `Published2.Links.TriangleSurface.port_edgeSum_eq_boundary`: so is
  `Port.TriangleSurface.edgeSum`.

For surfaces with boundary and surfaces that cannot be oriented, see
`Canon.Lemmas.Links2.Proofs.TriangleSurface.Boundary`.
-/

open Finset Canon.TriangleSurface

namespace Published2.Links.TriangleSurface

/-- The value at a vertex of the boundary of a chain of edges: the sum of the values of the chain
over the ends of edges at that vertex. -/
theorem boundary_apply {D V E F : Type*} [Fintype D] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : CombinatorialMapB D V E F) (z : E → ZMod 2) (v : V) :
    M.boundary z v = ∑ d with M.vert d = v, z (M.edge d) := by
  simp only [CombinatorialMapB.boundary, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, CombinatorialMapB.star]
  rw [← sum_fiberwise (univ.filter fun d => M.vert d = v) M.edge fun d => z (M.edge d)]
  refine sum_congr rfl fun e _ => ?_
  rw [filter_filter, sum_congr rfl fun d hd => by rw [(mem_filter.1 hd).2.2], sum_const,
    nsmul_eq_mul]

variable {α : Type*} [DecidableEq α] {S : Finset (Finset α)} {P : α → α → α → Prop}

/-- On a closed coherently oriented surface each directed edge has exactly one triangle on its left:
the triangle whose positive order begins with it. -/
theorem existsUnique_left (hS : IsSurface S) (hb : boundary S = ∅) (hP : IsCoherent S P)
    {a b : α} (h : {a, b} ∈ edges S) : ∃! c, ({a, b, c} : Finset α) ∈ S ∧ P a b c := by
  have hd : degree S {a, b} = 2 := by
    have h1 := one_le_degree h
    have h2 := hS.degree_le _ h
    have h3 : degree S {a, b} ≠ 1 := fun h' => by
      have : ({a, b} : Finset α) ∈ boundary S := mem_filter.2 ⟨h, h'⟩
      simp [hb] at this
    omega
  have key : ∀ t ∈ S, {a, b} ⊆ t → ∃ c, c ∉ ({a, b} : Finset α) ∧ t = {a, b, c} := by
    intro t ht hsub
    obtain ⟨c, hc, rfl⟩ := exists_eq_insert hsub (by rw [hS.card_eq t ht, (mem_edges.1 h).1])
    exact ⟨c, hc, by ext; simp; tauto⟩
  obtain ⟨s, t, hst, hfil⟩ := card_eq_two.1 hd
  obtain ⟨hs, hs'⟩ := mem_filter.1 (hfil ▸ mem_insert_self s {t} : s ∈ S.filter ({a, b} ⊆ ·))
  obtain ⟨ht, ht'⟩ := mem_filter.1
    (hfil ▸ mem_insert_of_mem (mem_singleton_self t) : t ∈ S.filter ({a, b} ⊆ ·))
  obtain ⟨c, -, rfl⟩ := key s hs hs'
  obtain ⟨d, -, rfl⟩ := key t ht ht'
  have hcd : c ≠ d := fun e => hst (by rw [e])
  have huniq : ∀ x y, ({a, b, x} : Finset α) ∈ S → P a b x → ({a, b, y} : Finset α) ∈ S →
      P a b y → x = y := fun x y hx hpx hy hpy => by
    by_contra hxy
    exact (hP.opposite a b x y hx hy hxy).1 hpx hpy
  by_cases hc : P a b c
  · exact ⟨c, ⟨hs, hc⟩, fun y hy => huniq y c hy.1 hy.2 hs hc⟩
  · have hd : P a b d := by
      by_contra hd
      exact hc ((hP.opposite a b c d hs ht hcd).2 hd)
    exact ⟨d, ⟨ht, hd⟩, fun y hy => huniq y d hy.1 hy.2 ht hd⟩

/-- The directed edges of a set of triangles: the ordered pairs of the two ends of an edge. -/
abbrev Dart (S : Finset (Finset α)) : Type _ :=
  {p : α × α // p ∈ (vertices S ×ˢ vertices S).filter fun p => {p.1, p.2} ∈ edges S}

/-- A pair of points is a directed edge when it is an edge. -/
def dart {a b : α} (h : {a, b} ∈ edges S) : Dart S :=
  ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨vertices_edges_subset (mem_vertices.2 ⟨_, h, by simp⟩),
    vertices_edges_subset (mem_vertices.2 ⟨_, h, by simp⟩)⟩, h⟩⟩

/-- The two ends of a directed edge make an edge. -/
theorem Dart.mem_edges (d : Dart S) : {d.1.1, d.1.2} ∈ edges S :=
  (mem_filter.1 d.2).2

variable (hS : IsSurface S) (hb : boundary S = ∅) (hP : IsCoherent S P)

/-- The third corner of the triangle on the left of a directed edge. -/
noncomputable def left (d : Dart S) : α :=
  (existsUnique_left hS hb hP d.mem_edges).choose

/-- The triangle on the left of a directed edge. -/
theorem left_mem (d : Dart S) : {d.1.1, d.1.2, left hS hb hP d} ∈ S :=
  (existsUnique_left hS hb hP d.mem_edges).choose_spec.1.1

/-- The triangle on the left of a directed edge is ordered positively with it. -/
theorem left_pos (d : Dart S) : P d.1.1 d.1.2 (left hS hb hP d) :=
  (existsUnique_left hS hb hP d.mem_edges).choose_spec.1.2

/-- A corner that makes a positive triangle with a directed edge is the one on its left. -/
theorem eq_left {a b c : α} (h : {a, b} ∈ edges S) (hc : {a, b, c} ∈ S) (hp : P a b c) :
    left hS hb hP (dart h) = c :=
  ((existsUnique_left hS hb hP h).unique ⟨left_mem hS hb hP (dart h), left_pos hS hb hP (dart h)⟩
    ⟨hc, hp⟩)

include hS in
/-- The three edges of a triangle. -/
theorem edges_of_mem {a b c : α} (h : {a, b, c} ∈ S) :
    {a, b} ∈ edges S ∧ {b, c} ∈ edges S ∧ {c, a} ∈ edges S := by
  obtain ⟨hab, hbc, hac⟩ := ne_of_card_eq_three (hS.card_eq _ h)
  refine ⟨Canon.TriangleSurface.mem_edges.2 ⟨card_pair hab, _, h, ?_⟩,
    Canon.TriangleSurface.mem_edges.2 ⟨card_pair hbc, _, h, ?_⟩,
    Canon.TriangleSurface.mem_edges.2 ⟨card_pair hac.symm, _, h, ?_⟩⟩ <;>
    simp [insert_subset_iff]

/-- A triangle written in cyclic order. -/
theorem rotate_triangle (a b c : α) : ({b, c, a} : Finset α) = {a, b, c} := by
  ext; simp; tauto

/-- The next directed edge round the triangle on the left. -/
noncomputable def next (d : Dart S) : Dart S :=
  dart (edges_of_mem hS (left_mem hS hb hP d)).2.1

/-- The next directed edge has the first end of the given one opposite to it. -/
theorem left_next (d : Dart S) : left hS hb hP (next hS hb hP d) = d.1.1 :=
  eq_left hS hb hP _ (by rw [rotate_triangle]; exact left_mem hS hb hP d)
    (hP.rotate _ _ _ (left_mem hS hb hP d) (left_pos hS hb hP d))

/-- Three steps round a triangle lead back. -/
theorem next_next_next (d : Dart S) :
    next hS hb hP (next hS hb hP (next hS hb hP d)) = d := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact left_next hS hb hP d
  · exact left_next hS hb hP (next hS hb hP d)

/-- The opposite direction. -/
def rev : Equiv.Perm (Dart S) where
  toFun d := dart (a := d.1.2) (b := d.1.1) (by rw [pair_comm]; exact d.mem_edges)
  invFun d := dart (a := d.1.2) (b := d.1.1) (by rw [pair_comm]; exact d.mem_edges)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The next directed edge round the triangle on the left, as a permutation. -/
noncomputable def nextPerm : Equiv.Perm (Dart S) where
  toFun := next hS hb hP
  invFun d := next hS hb hP (next hS hb hP d)
  left_inv := next_next_next hS hb hP
  right_inv := next_next_next hS hb hP

/-- The rotation about the first end of a directed edge: the other edge at that end of the triangle
on the left. -/
noncomputable def rotation : Equiv.Perm (Dart S) :=
  rev * (nextPerm hS hb hP)⁻¹

/-- The walk round the faces is the walk round the triangles. -/
theorem inv_rotation_mul_rev : (rotation hS hb hP)⁻¹ * rev = nextPerm hS hb hP := by
  rw [rotation, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- The rotation leads to the edge from the first end to the corner on the left. -/
theorem rotation_apply (d : Dart S) :
    (rotation hS hb hP d).1 = (d.1.1, left hS hb hP d) := by
  have : rotation hS hb hP d = rev (next hS hb hP (next hS hb hP d)) := rfl
  rw [this]
  exact Prod.ext (left_next hS hb hP d) rfl

include hP in
/-- Every triangle has a positive order of its corners. -/
theorem exists_pos {t : Finset α} (hS : IsSurface S) (ht : t ∈ S) :
    ∃ a b c, t = {a, b, c} ∧ P a b c := by
  obtain ⟨a, b, c, -, -, -, rfl⟩ := card_eq_three.1 (hS.card_eq t ht)
  by_cases h : P a b c
  · exact ⟨a, b, c, rfl, h⟩
  · exact ⟨b, a, c, insert_comm _ _ _, (hP.swap a b c ht).2 h⟩

/-- Two positive orders of one triangle that begin at the same corner are equal. -/
theorem snd_eq_of_pos {a b c y z : α} (ht : {a, b, c} ∈ S) (hp : P a b c) (hS : IsSurface S)
    (hP : IsCoherent S P) (h : ({a, y, z} : Finset α) = {a, b, c}) (hq : P a y z) : y = b := by
  obtain ⟨hab, hbc, hac⟩ := ne_of_card_eq_three (hS.card_eq _ ht)
  obtain ⟨hay, hyz, haz⟩ := ne_of_card_eq_three (hS.card_eq _ (h ▸ ht))
  have hy : y ∈ ({a, b, c} : Finset α) := h ▸ by simp
  have hz : z ∈ ({a, b, c} : Finset α) := h ▸ by simp
  simp only [mem_insert, mem_singleton] at hy hz
  rcases hy with hy | hy | hy
  · exact absurd hy.symm hay
  · exact hy
  · obtain rfl := hy
    obtain rfl : z = b := (hz.resolve_left haz.symm).resolve_right hyz.symm
    -- `P a z y` and `P a y z`
    have h1 := hP.rotate _ _ _ ht hp
    have h2 := hP.rotate a y z (h ▸ ht) hq
    exact absurd h1 ((hP.swap z y a (by rwa [rotate_triangle])).1 h2)

/-- Two edges of a triangle with a common end are on one cycle of the rotation. -/
theorem sameCycle_dart {v w x : α} (h : {v, w, x} ∈ S) :
    (rotation hS hb hP).SameCycle (dart (edges_of_mem hS h).1)
      (dart (a := v) (b := x) (by rw [pair_comm]; exact (edges_of_mem hS h).2.2)) := by
  by_cases hp : P v w x
  · refine ⟨1, Subtype.ext ?_⟩
    rw [zpow_one]
    exact (rotation_apply hS hb hP _).trans (Prod.ext rfl (eq_left hS hb hP _ h hp))
  · refine Equiv.Perm.SameCycle.symm ⟨1, Subtype.ext ?_⟩
    rw [zpow_one]
    refine (rotation_apply hS hb hP _).trans (Prod.ext rfl (eq_left hS hb hP _ ?_ ?_))
    · rwa [pair_comm]
    · exact hP.rotate _ _ _ (by rwa [insert_comm]) ((hP.swap v w x h).2 hp)

/-- The triangle on the left of a directed edge. -/
noncomputable def leftTriangle (d : Dart S) : S :=
  ⟨{d.1.1, d.1.2, left hS hb hP d}, left_mem hS hb hP d⟩

/-- The next directed edge has the same triangle on its left. -/
theorem leftTriangle_next (d : Dart S) :
    leftTriangle hS hb hP (nextPerm hS hb hP d) = leftTriangle hS hb hP d := by
  refine Subtype.ext ?_
  change ({d.1.2, left hS hb hP d, left hS hb hP (next hS hb hP d)} : Finset α) = _
  rw [left_next]
  exact rotate_triangle _ _ _

/-- The directed edges with one triangle on their left are those of one walk round it. -/
theorem leftTriangle_eq_iff (d d' : Dart S) :
    leftTriangle hS hb hP d = leftTriangle hS hb hP d' ↔ (nextPerm hS hb hP).SameCycle d d' := by
  refine ⟨fun h => ?_, apply_eq_of_sameCycle (leftTriangle_next hS hb hP)⟩
  have key : ∀ x : Dart S, leftTriangle hS hb hP x = leftTriangle hS hb hP d' → x.1.1 = d'.1.1 →
      x = d' := by
    intro x hx h1
    refine Subtype.ext (Prod.ext h1 ?_)
    refine snd_eq_of_pos (c := left hS hb hP d') (z := left hS hb hP x) (left_mem hS hb hP d')
      (left_pos hS hb hP d') hS hP ?_ ?_
    · exact (congrArg (fun a => ({a, x.1.2, left hS hb hP x} : Finset α)) h1.symm).trans
        (congrArg Subtype.val hx)
    · exact h1 ▸ left_pos hS hb hP x
  have hmem : d'.1.1 ∈ ({d.1.1, d.1.2, left hS hb hP d} : Finset α) := by
    have : d'.1.1 ∈ (leftTriangle hS hb hP d').1 := mem_insert_self _ _
    rwa [← h] at this
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h1 | h1 | h1
  · exact key d h h1.symm ▸ Equiv.Perm.SameCycle.refl _ _
  · exact key _ ((leftTriangle_next hS hb hP d).trans h) h1.symm ▸
      Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
  · exact key _ ((leftTriangle_next hS hb hP _).trans ((leftTriangle_next hS hb hP d).trans h))
      h1.symm ▸ Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _))

/-- The directed edges that start at one vertex are those of one cycle of the rotation, because the
triangles at the vertex are joined through edges at it. -/
theorem fst_eq_iff (d d' : Dart S) :
    d.1.1 = d'.1.1 ↔ (rotation hS hb hP).SameCycle d d' := by
  refine ⟨fun h => ?_, apply_eq_of_sameCycle (g := fun x : Dart S => x.1.1) fun x => by
    simp only [rotation_apply]⟩
  -- two directed edges from one vertex in one triangle
  have one : ∀ x y : Dart S, x.1.1 = y.1.1 → ∀ t ∈ S, {x.1.1, x.1.2} ⊆ t → {y.1.1, y.1.2} ⊆ t →
      (rotation hS hb hP).SameCycle x y := by
    rintro ⟨⟨v, w⟩, hx⟩ ⟨⟨v', x⟩, hy⟩ hv t ht h1 h2
    obtain rfl : v = v' := hv
    rcases eq_or_ne w x with rfl | hwx
    · exact .refl _ _
    have hvw := (Canon.TriangleSurface.mem_edges.1 (mem_filter.1 hx).2).1
    have hvx := (Canon.TriangleSurface.mem_edges.1 (mem_filter.1 hy).2).1
    have hvw' : v ≠ w := fun e => by simp [e] at hvw
    have hvx' : v ≠ x := fun e => by simp [e] at hvx
    obtain rfl : {v, w, x} = t := eq_of_subset_of_card_le (by
      simp only [insert_subset_iff, singleton_subset_iff] at h1 h2 ⊢
      exact ⟨h1.1, h1.2, h2.2⟩)
      (by rw [hS.card_eq t ht, card_eq_three.2 ⟨v, w, x, hvw', hvx', hwx, rfl⟩])
    exact sameCycle_dart hS hb hP ht
  have hd := (Canon.TriangleSurface.mem_edges.1 d.mem_edges).2
  have hd' := (Canon.TriangleSurface.mem_edges.1 d'.mem_edges).2
  obtain ⟨s, hs, hds⟩ := hd
  obtain ⟨t, ht, hdt⟩ := hd'
  have hchain := hS.star_connected d.1.1 s hs (hds (by simp)) t ht (h ▸ hdt (by simp))
  suffices H : ∀ u, Relation.ReflTransGen (Adj S (d.1.1 ∈ ·)) s u → ∀ y : Dart S, d.1.1 = y.1.1 →
      {y.1.1, y.1.2} ⊆ u → (rotation hS hb hP).SameCycle d y from H t hchain d' h hdt
  intro u hu
  induction hu with
  | refl => exact fun y hy hsub => one d y hy s hs hds hsub
  | @tail u u' _ huu ih =>
    obtain ⟨-, hu', e, he, hve, heu, heu'⟩ := huu
    intro y hy hsub
    obtain ⟨w, hw⟩ : ∃ w, e = {d.1.1, w} := by
      obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 (Canon.TriangleSurface.mem_edges.1 he).1
      rcases mem_insert.1 hve with h | h
      · exact ⟨b, by rw [h]⟩
      · exact ⟨a, by rw [mem_singleton.1 h, pair_comm]⟩
    subst hw
    exact (ih (dart he) rfl heu).trans (one (dart he) y hy u' hu' heu' hsub)

/-- The combinatorial map of a closed surface `S` made of triangles with a coherent orientation `P`:
its vertices, edges and faces are the vertices, edges and triangles of `S`, its darts the directed
edges, and the face on the left of a directed edge is the triangle in which the edge comes first in
the positive order. -/
noncomputable def combinatorialMap : CombinatorialMapB (Dart S) (vertices S) (edges S) S where
  rot := rotation hS hb hP
  flip := rev
  vert d := ⟨d.1.1, vertices_edges_subset (mem_vertices.2 ⟨_, d.mem_edges, by simp⟩)⟩
  edge d := ⟨{d.1.1, d.1.2}, d.mem_edges⟩
  face := leftTriangle hS hb hP
  flip_flip _ := rfl
  flip_ne d h := by
    have h1 : d.1.2 = d.1.1 := congrArg (fun x : Dart S => x.1.1) h
    have := (Canon.TriangleSurface.mem_edges.1 d.mem_edges).1
    simp [h1] at this
  vert_surjective := by
    rintro ⟨v, hv⟩
    obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hv
    obtain ⟨a, b, c, rfl, -⟩ := exists_pos hP hS ht
    have h := edges_of_mem hS ht
    simp only [mem_insert, mem_singleton] at hvt
    rcases hvt with rfl | rfl | rfl
    exacts [⟨dart h.1, rfl⟩, ⟨dart h.2.1, rfl⟩, ⟨dart h.2.2, rfl⟩]
  edge_surjective := by
    rintro ⟨e, he⟩
    obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 (Canon.TriangleSurface.mem_edges.1 he).1
    exact ⟨dart he, rfl⟩
  face_surjective := by
    rintro ⟨t, ht⟩
    obtain ⟨a, b, c, rfl, hp⟩ := exists_pos hP hS ht
    refine ⟨dart (edges_of_mem hS ht).1, Subtype.ext ?_⟩
    change ({a, b, left hS hb hP _} : Finset α) = _
    rw [eq_left hS hb hP _ ht hp]
  vert_eq_iff d d' := by rw [Subtype.mk.injEq, fst_eq_iff hS hb hP]
  edge_eq_iff d d' := by
    obtain ⟨⟨a, b⟩, h⟩ := d
    obtain ⟨⟨x, y⟩, h'⟩ := d'
    have hab := (Canon.TriangleSurface.mem_edges.1 (mem_filter.1 h).2).1
    have hab' : a ≠ b := fun e => by simp [e] at hab
    simp only [Subtype.mk.injEq, rev, dart, Equiv.coe_fn_mk, Prod.mk.injEq]
    constructor
    · intro e
      have hx : x ∈ ({a, b} : Finset α) := e ▸ by simp
      have hy : y ∈ ({a, b} : Finset α) := e ▸ by simp
      have hxy := (Canon.TriangleSurface.mem_edges.1 (mem_filter.1 h').2).1
      have hxy' : x ≠ y := fun e => by simp [e] at hxy
      simp only [mem_insert, mem_singleton] at hx hy
      grind
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [rfl, pair_comm _ _]
  face_eq_iff d d' := by rw [inv_rotation_mul_rev, leftTriangle_eq_iff]

/-- A triangle of a closed surface has each of its edges on its boundary once: its boundary, which
is its star in the dual map, is the sum of its three edges. -/
theorem star_dual_combinatorialMap (t : S) (e : edges S) :
    (combinatorialMap hS hb hP).dual.star t e = if e.1 ⊆ t.1 then 1 else 0 := by
  have hstar : (combinatorialMap hS hb hP).dual.star t e =
      ((univ.filter fun d => leftTriangle hS hb hP d = t ∧
        (⟨{d.1.1, d.1.2}, d.mem_edges⟩ : edges S) = e).card : ZMod 2) := by
    simp only [CombinatorialMapB.star]
    congr 2
  rw [hstar]
  split_ifs with h
  · obtain ⟨t, ht⟩ := t
    obtain ⟨e, he⟩ := e
    -- the order of the corners in which the edge comes first and which is positive
    obtain ⟨a, b, c, rfl, rfl, hp⟩ : ∃ a b c, e = {a, b} ∧ t = {a, b, c} ∧ P a b c := by
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (Canon.TriangleSurface.mem_edges.1 he).1
      obtain ⟨c, -, rfl⟩ := exists_eq_insert h (by rw [hS.card_eq t ht, card_pair hab])
      have hc : ({c, a, b} : Finset α) = {a, b, c} := (rotate_triangle c a b).symm
      by_cases hp : P a b c
      · exact ⟨a, b, c, rfl, hc, hp⟩
      · exact ⟨b, a, c, pair_comm _ _, hc.trans (insert_comm _ _ _),
          (hP.swap a b c (hc ▸ ht)).2 hp⟩
    have hone : (univ.filter fun d => leftTriangle hS hb hP d = ⟨{a, b, c}, ht⟩ ∧
        (⟨{d.1.1, d.1.2}, d.mem_edges⟩ : edges S) = ⟨{a, b}, he⟩) = {dart he} := by
      refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, Subtype.ext ?_, rfl⟩, ?_⟩
      · change ({a, b, left hS hb hP _} : Finset α) = _
        rw [eq_left hS hb hP he ht hp]
      · intro d hd
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hd
        refine (((combinatorialMap hS hb hP).edge_eq_iff (dart he) d).1 h2.symm).resolve_right ?_
        rintro rfl
        have h1' : ({b, a, left hS hb hP (rev (dart he))} : Finset α) = {a, b, c} :=
          congrArg Subtype.val h1
        have hl := left_mem hS hb hP (rev (dart he))
        obtain ⟨-, hbz, haz⟩ := ne_of_card_eq_three (hS.card_eq _ hl)
        have hz : left hS hb hP (rev (dart he)) ∈ ({a, b, c} : Finset α) := h1' ▸ by simp
        simp only [mem_insert, mem_singleton] at hz
        have hp' := left_pos hS hb hP (rev (dart he))
        rw [(hz.resolve_left hbz.symm).resolve_left haz.symm] at hp'
        exact (hP.swap a b c ht).1 hp' hp
    rw [hone, card_singleton, Nat.cast_one]
  · rw [filter_eq_empty_iff.2 fun d _ hd => h ?_, card_empty, Nat.cast_zero]
    rw [← hd.1, ← hd.2]
    change ({d.1.1, d.1.2} : Finset α) ⊆ {d.1.1, d.1.2, left hS hb hP d}
    simp [insert_subset_iff]

/-- On a closed coherently oriented surface the mod 2 coboundary of a function on the triangles is
the sum of the boundaries of the triangles with these coefficients. -/
theorem coboundary_eq_sum_star (R : Finset α → ZMod 2) (e : edges S) :
    coboundary S R e = ∑ t : S, R t * (combinatorialMap hS hb hP).dual.star t e := by
  simp only [star_dual_combinatorialMap, mul_ite, mul_one, mul_zero, coboundary, sum_filter]
  exact sum_subtype S (fun _ => Iff.rfl) fun t => if e.1 ⊆ t then R t else 0

/-- On a closed coherently oriented surface the mod 2 sums at the vertices are the boundary. -/
theorem boundary_combinatorialMap (z : Finset α → ZMod 2) (v : vertices S) :
    (combinatorialMap hS hb hP).boundary (fun e => z e) v = edgeSum (edges S) z v := by
  rw [boundary_apply, edgeSum]
  refine sum_bij (fun d _ => ({d.1.1, d.1.2} : Finset α)) ?_ ?_ ?_ fun _ _ => rfl
  · intro d hd
    have : d.1.1 = v := congrArg Subtype.val (mem_filter.1 hd).2
    exact mem_filter.2 ⟨d.mem_edges, by simp [← this]⟩
  · intro d hd d' hd' h
    have h1 : d.1.1 = v := congrArg Subtype.val (mem_filter.1 hd).2
    have h2 : d'.1.1 = v := congrArg Subtype.val (mem_filter.1 hd').2
    have h3 := ((combinatorialMap hS hb hP).edge_eq_iff d d').1 (Subtype.ext h)
    refine (h3.resolve_right ?_).symm
    rintro rfl
    exact (combinatorialMap hS hb hP).flip_ne d
      (Subtype.ext (Prod.ext (h2.trans h1.symm) (h1.trans h2.symm)))
  · intro e he
    obtain ⟨he, hv⟩ := mem_filter.1 he
    obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 (Canon.TriangleSurface.mem_edges.1 he).1
    rcases mem_insert.1 hv with h | h
    · exact ⟨dart he, mem_filter.2 ⟨mem_univ _, Subtype.ext h.symm⟩, rfl⟩
    · exact ⟨rev (dart he), mem_filter.2 ⟨mem_univ _, Subtype.ext (mem_singleton.1 h).symm⟩,
        pair_comm _ _⟩

/-- The mod 2 sum `Port.TriangleSurface.edgeSum` of a function `z` of the edges of a closed
coherently oriented surface `S` over the edges at a vertex `v` is the value at `v` of the boundary
of `z` in the combinatorial map of `S`. -/
theorem port_edgeSum_eq_boundary (z : Finset α → ZMod 2) (v : vertices S) :
    Port.TriangleSurface.edgeSum (Port.TriangleSurface.edges S) z v =
      (combinatorialMap hS hb hP).boundary (fun e => z e) v :=
  (boundary_combinatorialMap hS hb hP z v).symm

include hb in
/-- On a closed surface no edge is on the boundary. -/
theorem interior_eq_edges : interior S = edges S := by
  rw [interior, hb, sdiff_empty]

include hb in
/-- On a closed surface no vertex is on the boundary. -/
theorem interiorVertices_eq_vertices : interiorVertices S = vertices S := by
  simp [interiorVertices, hb, vertices]

/-- On a closed coherently oriented surface `S` the map `Canon.TriangleSurface.edgeSumMap S` is the
boundary map modulo 2 of the combinatorial map of `S`, from chains of edges to chains of
vertices. -/
theorem edgeSumMap_eq_boundary (z : edges S → ZMod 2) (v : vertices S) :
    edgeSumMap S (fun e => z ⟨e, interior_eq_edges hb ▸ e.2⟩)
        ⟨v, (interiorVertices_eq_vertices hb).symm ▸ v.2⟩ =
      (combinatorialMap hS hb hP).boundary z v := by
  let z' : Finset α → ZMod 2 := fun e => if h : e ∈ edges S then z ⟨e, h⟩ else 0
  have hz : z = fun e : edges S => z' e := funext fun e => by simp only [z', e.2, dif_pos]
  rw [hz, boundary_combinatorialMap]
  refine (edgeSumMap_apply z' _).trans ?_
  rw [interior_eq_edges hb]

end Published2.Links.TriangleSurface
