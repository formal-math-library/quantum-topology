import Canon.Lemmas.Triangulation.LensSingularManifold
import Canon.Lemmas.Triangulation.TorusKuhn

/-!
# The complex of the triangulated three-torus

The torus `ℝ³ / ℤ³` is cut into 27 cubes and each of them into six tetrahedra, one for every order
of the coordinates.  The simplices through a vertex are described by the differences of levels, so
that the links of all edges are found by looking at those of seven.

* `FurtherTheory.TorusCobordism.isSingularManifold`: the complex is a singular 3-manifold.
* `FurtherTheory.TorusCobordism.crossing`: the signed crossing of a wall `xⱼ = 0` by an edge.
* `FurtherTheory.TorusCobordism.crossing_add`: the crossings are closed.
* `FurtherTheory.TorusCobordism.crossing_mul`: only one tetrahedron has edges in a row that cross
  the three walls.
-/

open Finset PreAbstractSimplicialComplex TorusKuhn

namespace FurtherTheory.TorusCobordism

/-- The link of a vertex of a circle consists of two points. -/
theorem isTwoPoints_link {V : Type*} [DecidableEq V]
    {L : PreAbstractSimplicialComplex V} (h : L.IsCircle) {v : V} (hv : {v} ∈ L.faces) :
    (L.link {v}).IsTwoPoints := by
  obtain ⟨a, b, hab, h'⟩ := h.exists_two_neighbours hv
  have hw : ∀ w, {w} ∈ (L.link {v}).faces ↔ w = a ∨ w = b := fun w => by
    rw [← h', mem_faces_link, disjoint_singleton, pair_comm, insert_eq]
    exact and_iff_right (singleton_nonempty w)
  refine isTwoPoints_iff.2 ⟨a, b, hab, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨hne, hd, hf⟩ := ht
    have hle := h.card_le_two hf
    rw [card_union_of_disjoint hd, card_singleton] at hle
    obtain ⟨w, rfl⟩ := card_eq_one.1 (le_antisymm (by omega) hne.card_pos)
    rw [singleton_inj, singleton_inj]
    exact (hw w).1 ⟨hne, hd, hf⟩
  · rintro (rfl | rfl)
    · exact (hw _).2 (.inl rfl)
    · exact (hw _).2 (.inr rfl)

/-- The coordinates that the permutation `σ` puts on the first `i` places. -/
def initial (σ : Equiv.Perm (Fin 3)) (i : Fin 4) : Finset (Fin 3) :=
  univ.filter fun l => (σ l : ℕ) < i

/-- The levels of the vertex `j` of a tetrahedron less those of its vertex `i`. -/
def gap (σ : Equiv.Perm (Fin 3)) (i j : Fin 4) : Fin 3 → Fin 3 := fun l =>
  (if l ∈ initial σ j then 1 else 0) - if l ∈ initial σ i then 1 else 0

/-- A chain of sets of coordinates consists of initial sets for one order of the coordinates. -/
theorem exists_initial : ∀ C : Finset (Finset (Fin 3)), (∀ S ∈ C, ∀ T ∈ C, S ⊆ T ∨ T ⊆ S) →
    ∃ σ, ∀ S ∈ C, ∃ i, S = initial σ i := by
  decide +kernel

theorem initial_mono (σ : Equiv.Perm (Fin 3)) : Monotone (initial σ) := fun i j h l hl => by
  rw [initial, mem_filter] at hl ⊢
  exact ⟨hl.1, hl.2.trans_le h⟩

/-- The vertices of a simplex are vertices of one cube, for one order of the coordinates. -/
theorem exists_cubeVertex {s : Finset (Fin (3 ^ 3))} (hs : s ∈ (complex 3).faces) :
    ∃ b σ, ∀ v ∈ s, ∃ i, v = cubeVertex b (initial σ i) := by
  obtain ⟨-, b, hb, hC⟩ := hs
  obtain ⟨σ, hσ⟩ := exists_initial (univ.filter fun S => cubeVertex b S ∈ s)
    fun S hS T hT => hC S T (mem_filter.1 hS).2 (mem_filter.1 hT).2
  refine ⟨b, σ, fun v hv => ?_⟩
  obtain ⟨S, rfl⟩ := hb v hv
  obtain ⟨j, hj⟩ := hσ S (mem_filter.2 ⟨mem_univ S, hv⟩)
  exact ⟨j, hj ▸ rfl⟩

/-- The simplices at the vertex `a`, by the differences of the levels. -/
theorem mem_faces_iff {s : Finset (Fin (3 ^ 3))} {a : Fin (3 ^ 3)} (ha : a ∈ s) :
    s ∈ (complex 3).faces ↔ ∃ σ i, ∀ v ∈ s, ∃ j, v = vertexAt (level a + gap σ i j) := by
  constructor
  · intro hs
    obtain ⟨b, σ, h⟩ := exists_cubeVertex hs
    obtain ⟨i, hi⟩ := h a ha
    refine ⟨σ, i, fun v hv => ?_⟩
    obtain ⟨j, rfl⟩ := h v hv
    refine ⟨j, congrArg vertexAt (funext fun l => ?_)⟩
    rw [hi, Pi.add_apply, level_cubeVertex, gap]
    by_cases h1 : l ∈ initial σ j <;> by_cases h2 : l ∈ initial σ i <;> simp [h1, h2]
  · rintro ⟨σ, i, h⟩
    have h' : ∀ v ∈ s, ∃ j, v = cubeVertex (fun l => level a l - if l ∈ initial σ i then 1 else 0)
        (initial σ j) := fun v hv => by
      obtain ⟨j, rfl⟩ := h v hv
      refine ⟨j, congrArg vertexAt (funext fun l => ?_)⟩
      rw [Pi.add_apply, gap]
      by_cases h1 : l ∈ initial σ j <;> by_cases h2 : l ∈ initial σ i <;>
        simp [h1, h2, sub_eq_add_neg]
    refine ⟨⟨a, ha⟩, _, fun v hv => (h' v hv).imp' _ fun j hj => hj, fun S T hS hT => ?_⟩
    obtain ⟨j, hj⟩ := h' _ hS
    obtain ⟨k, hk⟩ := h' _ hT
    rw [cubeVertex_injective _ hj, cubeVertex_injective _ hk]
    exact (le_total j k).imp (fun h => initial_mono σ h) fun h => initial_mono σ h

/-- The link of the edge from the origin to `e`, for the seven directions upward, in cyclic
order. -/
def linkCycle (e : Fin 3 → Fin 3) : List (Fin 3 → Fin 3) :=
  match e 0, e 1, e 2 with
  | 1, 0, 0 => [![1, 1, 0], ![1, 1, 1], ![1, 0, 1], ![0, 2, 0], ![0, 2, 2], ![0, 0, 2]]
  | 0, 1, 0 => [![1, 1, 0], ![1, 1, 1], ![0, 1, 1], ![2, 0, 0], ![2, 0, 2], ![0, 0, 2]]
  | 0, 0, 1 => [![1, 0, 1], ![1, 1, 1], ![0, 1, 1], ![2, 0, 0], ![2, 2, 0], ![0, 2, 0]]
  | 1, 1, 0 => [![1, 0, 0], ![1, 1, 1], ![0, 1, 0], ![0, 0, 2]]
  | 1, 0, 1 => [![1, 0, 0], ![1, 1, 1], ![0, 0, 1], ![0, 2, 0]]
  | 0, 1, 1 => [![0, 1, 0], ![1, 1, 1], ![0, 0, 1], ![2, 0, 0]]
  | 1, 1, 1 => [![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 1, 1], ![0, 0, 1], ![1, 0, 1]]
  | _, _, _ => []

/-- The links are cycles of at least three vertices, all of them outside the edge. -/
theorem linkCycle_nodup : ∀ σ i j, i < j → 3 ≤ (linkCycle (gap σ i j)).length ∧
    (linkCycle (gap σ i j)).Nodup ∧ ∀ v ∈ linkCycle (gap σ i j), v ≠ 0 ∧ v ≠ gap σ i j := by
  decide +kernel

/-- An edge and two neighbours in its link span a tetrahedron. -/
theorem linkCycle_edge : ∀ σ i j, i < j →
    ∀ p ∈ (linkCycle (gap σ i j)).zip ((linkCycle (gap σ i j)).rotate 1),
      ∃ τ k, (∃ l, gap τ k l = gap σ i j) ∧ (∃ l, gap τ k l = p.1) ∧ ∃ l, gap τ k l = p.2 := by
  decide +kernel

/-- Every tetrahedron at an edge is spanned by it and two neighbours in its link. -/
theorem linkCycle_complete : ∀ σ i j, i < j → ∀ τ k, (∃ l, gap τ k l = gap σ i j) →
    ∃ p ∈ (linkCycle (gap σ i j)).zip ((linkCycle (gap σ i j)).rotate 1),
      ∀ l, gap τ k l = 0 ∨ gap τ k l = gap σ i j ∨ gap τ k l = p.1 ∨ gap τ k l = p.2 := by
  decide +kernel

/-- The link of the edge between two vertices, the second one above the first, is a circle. -/
theorem isCircle_link_of_lt {a : Fin (3 ^ 3)} {σ : Equiv.Perm (Fin 3)} {i j : Fin 4} (hij : i < j) :
    ((complex 3).toPreAbstractSimplicialComplex.link
      {a, vertexAt (level a + gap σ i j)}).IsCircle := by
  set e := gap σ i j
  have hat : Function.Injective fun x => vertexAt (level a + x) := fun x y h =>
    add_left_cancel (finFunctionFinEquiv.injective h)
  have ha : vertexAt (level a + 0) = a := by rw [add_zero, vertexAt_level]
  obtain ⟨h3, hnd, hne⟩ := linkCycle_nodup σ i j hij
  have hmem : ∀ t : Finset (Fin (3 ^ 3)), t ∈ ((complex 3).toPreAbstractSimplicialComplex.link
      {a, vertexAt (level a + e)}).faces ↔ t.Nonempty ∧ Disjoint t {a, vertexAt (level a + e)} ∧
        ∃ τ k, (∃ l, gap τ k l = e) ∧ ∀ v ∈ t, ∃ l, v = vertexAt (level a + gap τ k l) := by
    intro t
    refine and_congr_right fun _ => and_congr_right fun _ =>
      (mem_faces_iff (a := a) (by simp)).trans (exists₂_congr fun τ k => ?_)
    have h0 : ∃ l, a = vertexAt (level a + gap τ k l) := ⟨k, by
      rw [show gap τ k k = 0 from funext fun l => sub_self _, ha]⟩
    have he : (∃ l, vertexAt (level a + e) = vertexAt (level a + gap τ k l)) ↔
        ∃ l, gap τ k l = e := exists_congr fun l => (hat.eq_iff (a := e)).trans eq_comm
    simp only [mem_union, mem_insert, mem_singleton, or_imp, forall_and, forall_eq, h0, he,
      true_and]
    exact and_comm
  refine isCircle_of_list (hnd.map hat) (by simpa using h3) fun t => ?_
  rw [hmem, ← List.map_rotate, List.zip_map]
  simp only [List.mem_map, exists_exists_and_eq_and, Prod.map_fst, Prod.map_snd]
  constructor
  · rintro ⟨hne', hd, τ, k, hk, ht⟩
    obtain ⟨p, hp, h⟩ := linkCycle_complete σ i j hij τ k hk
    have hsub : t ⊆ {vertexAt (level a + p.1), vertexAt (level a + p.2)} := fun v hv => by
      have hv' := disjoint_left.1 hd hv
      obtain ⟨l, rfl⟩ := ht v hv
      rw [mem_insert, mem_singleton, not_or] at hv'
      rw [mem_insert, mem_singleton]
      rcases h l with h | h | h | h
      · exact absurd (by rw [h, ha]) hv'.1
      · exact absurd (by rw [h]) hv'.2
      · exact .inl (by rw [h])
      · exact .inr (by rw [h])
    rw [← coe_subset, coe_pair, Set.subset_pair_iff_eq, coe_eq_empty, coe_eq_singleton,
      coe_eq_singleton, coe_eq_pair] at hsub
    rcases hsub with h | h | h | h
    · exact absurd h hne'.ne_empty
    · exact .inl ⟨p.1, (List.of_mem_zip hp).1, h⟩
    · exact .inl ⟨p.2, List.mem_rotate.1 (List.of_mem_zip hp).2, h⟩
    · exact .inr ⟨p, hp, h⟩
  · have hd : ∀ v ∈ linkCycle e, Disjoint {vertexAt (level a + v)}
        ({a, vertexAt (level a + e)} : Finset (Fin (3 ^ 3))) := fun v hv => by
      rw [disjoint_singleton_left, mem_insert, mem_singleton, not_or]
      exact ⟨fun h => (hne v hv).1 (hat (h.trans ha.symm)), fun h => (hne v hv).2 (hat h)⟩
    rintro (⟨v, hv, rfl⟩ | ⟨p, hp, rfl⟩)
    · refine ⟨singleton_nonempty _, hd v hv, ?_⟩
      rw [← List.map_fst_zip (l₁ := linkCycle e) (l₂ := (linkCycle e).rotate 1)
        (List.length_rotate _ _).ge] at hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      obtain ⟨τ, k, he, ⟨l, hl⟩, -⟩ := linkCycle_edge σ i j hij p hp
      exact ⟨τ, k, he, fun v hv => ⟨l, by rw [hl, mem_singleton.1 hv]⟩⟩
    · obtain ⟨τ, k, he, ⟨l, hl⟩, l', hl'⟩ := linkCycle_edge σ i j hij p hp
      refine ⟨insert_nonempty _ _, ?_, τ, k, he, fun v hv => ?_⟩
      · rw [insert_eq, disjoint_union_left]
        exact ⟨hd _ (List.of_mem_zip hp).1, hd _ (List.mem_rotate.1 (List.of_mem_zip hp).2)⟩
      · rcases mem_insert.1 hv with rfl | hv
        · exact ⟨l, by rw [hl]⟩
        · exact ⟨l', by rw [hl', mem_singleton.1 hv]⟩

/-- The link of an edge is a circle. -/
theorem isCircle_link {s : Finset (Fin (3 ^ 3))} (hs : s ∈ (complex 3).faces) (h2 : s.card = 2) :
    ((complex 3).toPreAbstractSimplicialComplex.link s).IsCircle := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
  obtain ⟨σ, i, h⟩ := (mem_faces_iff (mem_insert_self a {b})).1 hs
  obtain ⟨j, hj⟩ := h b (mem_insert_of_mem (mem_singleton_self b))
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hj]
    exact isCircle_link_of_lt hij
  · refine absurd ?_ hab
    rw [hj, show gap σ i i = 0 from funext fun l => sub_self _, add_zero, vertexAt_level]
  · have ha : a = vertexAt (level b + gap σ j i) := by
      rw [hj, level_vertexAt, add_assoc,
        show gap σ i j + gap σ j i = 0 from funext fun l => sub_add_sub_cancel _ _ _ |>.trans
          (sub_self _), add_zero, vertexAt_level]
    rw [pair_comm, ha]
    exact isCircle_link_of_lt hij

/-- **The triangulated three-torus is a singular 3-manifold.** -/
theorem isSingularManifold :
    (complex 3).toPreAbstractSimplicialComplex.IsSingularManifold := by
  refine ⟨Set.toFinite _, fun s hs => ?_, fun s hs h2 => isCircle_link hs h2, fun s hs h3 => ?_⟩
  · obtain ⟨a, ha⟩ := hs.1
    obtain ⟨σ, i, h⟩ := (mem_faces_iff ha).1 hs
    refine (card_le_card fun v hv => ?_).trans
      (card_image_le (s := univ) (f := fun j => vertexAt (level a + gap σ i j)))
    obtain ⟨j, rfl⟩ := h v hv
    exact mem_image_of_mem _ (mem_univ j)
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
    have hd : Disjoint ({a, b} : Finset (Fin (3 ^ 3))) {c} := by simp [hac.symm, hbc.symm]
    have hu : ({a, b} : Finset (Fin (3 ^ 3))) ∪ {c} = {a, b, c} := by
      rw [insert_union, ← insert_eq]
    rw [← hu, ← link_link _ hd]
    have hs' : ({a, b} : Finset (Fin (3 ^ 3))) ∪ {c} ∈ (complex 3).faces := hu ▸ hs
    exact isTwoPoints_link (isCircle_link (((complex 3).isRelLowerSet_faces hs').2
      subset_union_left (insert_nonempty _ _)) (card_pair hab))
      ⟨singleton_nonempty c, hd.symm, by rwa [union_comm]⟩

/-- The crossing of the wall of the coordinate `j` by the edge from `u` to `v`. -/
def crossing (j : Fin 3) (u v : Fin (3 ^ 3)) : ℤ :=
  if level u j = 2 ∧ level v j = 0 then 1 else if level u j = 0 ∧ level v j = 2 then -1 else 0

set_option maxRecDepth 100000 in
/-- `crossing_add` for the vertices of a tetrahedron of a cube. -/
theorem crossing_add_aux : ∀ (b : Fin 3 → Fin 3) (σ : Equiv.Perm (Fin 3)) (i j : Fin 4),
    cubeVertex b (initial σ i) < cubeVertex b (initial σ j) → ∀ k,
    cubeVertex b (initial σ j) < cubeVertex b (initial σ k) → ∀ l,
      crossing l (cubeVertex b (initial σ i)) (cubeVertex b (initial σ j)) +
        crossing l (cubeVertex b (initial σ j)) (cubeVertex b (initial σ k)) =
          crossing l (cubeVertex b (initial σ i)) (cubeVertex b (initial σ k)) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `crossing_mul` for the vertices of a tetrahedron of a cube. -/
theorem crossing_mul_aux : ∀ (b : Fin 3 → Fin 3) (σ : Equiv.Perm (Fin 3)) (i j : Fin 4),
    cubeVertex b (initial σ i) < cubeVertex b (initial σ j) → ∀ k,
    cubeVertex b (initial σ j) < cubeVertex b (initial σ k) → ∀ l,
    cubeVertex b (initial σ k) < cubeVertex b (initial σ l) →
      crossing 0 (cubeVertex b (initial σ k)) (cubeVertex b (initial σ l)) *
        crossing 1 (cubeVertex b (initial σ j)) (cubeVertex b (initial σ k)) *
        crossing 2 (cubeVertex b (initial σ i)) (cubeVertex b (initial σ j)) =
      if cubeVertex b (initial σ i) = 0 ∧ cubeVertex b (initial σ j) = 18 ∧
        cubeVertex b (initial σ k) = 24 ∧ cubeVertex b (initial σ l) = 26 then -1 else 0 := by
  decide +kernel

/-- **The crossings of a wall are closed.**  On a triangle they add up. -/
theorem crossing_add {s : Finset (Fin (3 ^ 3))} (hs : s ∈ (complex 3).faces) {u v w : Fin (3 ^ 3)}
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) (huv : u < v) (hvw : v < w) (j : Fin 3) :
    crossing j u v + crossing j v w = crossing j u w := by
  obtain ⟨b, σ, h⟩ := exists_cubeVertex hs
  obtain ⟨i, rfl⟩ := h u hu
  obtain ⟨k, rfl⟩ := h v hv
  obtain ⟨l, rfl⟩ := h w hw
  exact crossing_add_aux b σ i k huv l hvw j

/-- **The corner.**  Only one tetrahedron crosses the three walls with its edges in a row, from the
last coordinate to the first. -/
theorem crossing_mul {s : Finset (Fin (3 ^ 3))} (hs : s ∈ (complex 3).faces)
    {u v w x : Fin (3 ^ 3)} (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) (hx : x ∈ s) (huv : u < v)
    (hvw : v < w) (hwx : w < x) :
    crossing 0 w x * crossing 1 v w * crossing 2 u v =
      if u = 0 ∧ v = 18 ∧ w = 24 ∧ x = 26 then -1 else 0 := by
  obtain ⟨b, σ, h⟩ := exists_cubeVertex hs
  obtain ⟨i, rfl⟩ := h u hu
  obtain ⟨k, rfl⟩ := h v hv
  obtain ⟨l, rfl⟩ := h w hw
  obtain ⟨m, rfl⟩ := h x hx
  exact crossing_mul_aux b σ i k huv l hvw m hwx

end FurtherTheory.TorusCobordism
