import Canon.Bridge.Proofs.CraneYetter.Manifold
import Canon.Lemmas.Links2.Proofs.Triangulation.CombinatorialSphere

/-!
# Combinatorial 4-manifolds as oriented triangulations

An ordered oriented combinatorial 4-manifold, `Canon.OrientedCombinatorialFourManifold`, is a
triangulation, `TriangulationB`, of its realisation with an orientation: the vertices are numbered
in increasing order, and the signs of the 4-simplices are kept.  Every oriented triangulation that
is a combinatorial 4-manifold comes from exactly one on the same numbered vertices.

## Main definitions

* `Published2.Links.Triangulation.triangulation`: the triangulation.
* `Published2.Links.Triangulation.signOrientation`: its orientation.
* `Published2.Links.Triangulation.tupleEquiv`: its simplices are those of the manifold.
* `Published2.Links.Triangulation.ofOrientation`: the ordered oriented combinatorial 4-manifold of
  an oriented triangulation.

## Main results

* `Published2.Links.Triangulation.isCombinatorialFourManifold_triangulation`: it is a combinatorial
  4-manifold.
* `Published2.Links.Triangulation.existsUnique_orientedCombinatorialFourManifold`: the converse.
* `Published2.Links.Triangulation.natCard_cofaces_le_two`: at most two 4-simplices of a triangulated
  combinatorial 4-manifold share a tetrahedron.
-/

universe t t'

open Canon CraneYetter.Bridge

namespace Published2.Links.Triangulation

/-- In a triangulated combinatorial 4-manifold a tetrahedron lies on at most two 4-simplices. -/
theorem natCard_cofaces_le_two {X : Type t} [TopologicalSpace X] {T : TriangulationB X}
    (hT : SimplicialComplex.IsCombinatorialFourManifold T.complex) (τ : T.Simplex 3) :
    Nat.card {s : T.Simplex 4 // τ.1 ⊆ s.1} ≤ 2 := by
  classical
  obtain ⟨v, hv⟩ : τ.1.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, b, -, -, -, -, -, hab⟩ :=
    SimplicialComplex.exists_pair_cofaces_of_vertexLink (by norm_num) (hT v) τ.2.1 hv τ.2.2
  have h : ∀ s : {s : T.Simplex 4 // τ.1 ⊆ s.1},
      s.1.1 ∈ ({insert a τ.1, insert b τ.1} : Finset _) := fun s => by
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show (s.1.1 \ τ.1).card = 1 by
      rw [Finset.card_sdiff_of_subset s.2, s.1.2.2, τ.2.2])
    have hs : insert c τ.1 = s.1.1 := by
      rw [Finset.insert_eq, ← hc, Finset.sdiff_union_of_subset s.2]
    rw [← hs]
    rcases hab c (Finset.mem_sdiff.1 (hc ▸ Finset.mem_singleton_self c)).2 (hs ▸ s.1.2.1) with
      rfl | rfl <;> simp
  refine (Nat.card_le_card_of_injective (fun s => (⟨s.1.1, h s⟩ :
    ({insert a τ.1, insert b τ.1} : Finset _))) fun s s' e => Subtype.ext (Subtype.ext
      (congrArg (·.1) e))).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Finset.card_le_two

variable {V : Type t} [DecidableEq V] [Fintype V]

section Complex

variable (K : AbstractSimplicialComplex V) {n : ℕ} (e : V ≃ Fin n)

/-- A complex with its vertices numbered. -/
def numberedComplex : AbstractSimplicialComplex (Fin n) where
  faces := {s | s.map e.symm.toEmbedding ∈ K.faces}
  isRelLowerSet_faces := fun s hs => ⟨by simpa using (K.isRelLowerSet_faces hs).1,
    fun t hts ht => (K.isRelLowerSet_faces hs).2 (Finset.map_subset_map.2 hts) (by simpa using ht)⟩
  singleton_mem v := by simpa using K.singleton_mem (e.symm v)

omit [DecidableEq V] [Fintype V] in
theorem mem_numberedComplex {s : Finset (Fin n)} :
    s ∈ (numberedComplex K e).faces ↔ s.map e.symm.toEmbedding ∈ K.faces :=
  Iff.rfl

open Classical in
/-- Numbering the vertices of a combinatorial 4-manifold gives a combinatorial 4-manifold. -/
theorem isCombinatorialFourManifold_numberedComplex
    (h : SimplicialComplex.IsCombinatorialFourManifold K) :
    SimplicialComplex.IsCombinatorialFourManifold (numberedComplex K e) := by
  intro v
  obtain ⟨g⟩ := h (e.symm v)
  have hl : ∀ w, w ∈ SimplicialComplex.linkVertices (numberedComplex K e) {v} ↔
      e.symm w ∈ SimplicialComplex.linkVertices K {e.symm v} := by
    intro w
    simp [SimplicialComplex.linkVertices, mem_numberedComplex]
  refine ⟨plHomeomorphTrans (PLHomeomorph.ofVertexEquiv (e.symm.subtypeEquiv hl)
    (L := SimplicialComplex.vertexLink K (e.symm v)) fun s => and_congr (by simp) ?_) g⟩
  rw [mem_numberedComplex, Finset.map_insert, Finset.map_map, Finset.map_map]
  rfl

end Complex

section Manifold

variable (M : OrientedCombinatorialFourManifold V)

/-- The signs that the 4-simplices induce on a tetrahedron add up to zero. -/
theorem sum_inducedSign_eq_zero (τ : M.Simplex 3) :
    ∑ p : M.Simplex 4 × Fin 5,
      (if p.1.face p.2 = τ then ((M.sign p.1 * (-1) ^ (p.2 : ℕ) : ℤˣ) : ℤ) else 0) = 0 := by
  obtain ⟨p, ⟨hp, hp1⟩, hpu⟩ := M.existsUnique_coface τ 1
  obtain ⟨q, ⟨hq, hq1⟩, hqu⟩ := M.existsUnique_coface τ (-1)
  have hpq : p ≠ q := by
    rintro rfl
    exact absurd (hp1.symm.trans hq1) (by decide)
  rw [Finset.sum_eq_add p q hpq (fun r _ hr => if_neg fun h => ?_)
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
    if_pos hp, if_pos hq, hp1, hq1]
  · rfl
  · rcases Int.units_eq_one_or (M.sign r.1 * (-1) ^ (r.2 : ℕ)) with h1 | h1
    · exact hr.1 (hpu r ⟨h, h1⟩)
    · exact hr.2 (hqu r ⟨h, h1⟩)

/-- The numbering of the vertices in increasing order. -/
noncomputable def numbering : V ≃ Fin (Fintype.card V) :=
  letI := M.order
  (Fintype.orderIsoFinOfCardEq V rfl).symm.toEquiv

theorem numbering_lt_iff {v w : V} : numbering M v < numbering M w ↔ M.order.lt v w :=
  letI := M.order
  (Fintype.orderIsoFinOfCardEq V rfl).symm.lt_iff_lt

/-- An ordered combinatorial 4-manifold, its vertices numbered in increasing order, as a
triangulation of its realisation. -/
noncomputable abbrev triangulation : TriangulationB
    (numberedComplex M.toAbstractSimplicialComplex (numbering M)).stdRealization :=
  TriangulationB.ofHomeomorph _ (Homeomorph.refl _)

variable {M} {n : ℕ}

omit [Fintype V] in
theorem image_vertex {e : V ≃ Fin n} {d : ℕ} {s : Finset (Fin n)} (hs : s.card = d) :
    Finset.univ.image (fun i => e.symm (s.orderEmbOfFin hs i)) = s.map e.symm.toEmbedding := by
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ s hs]
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

/-- A simplex of the triangulation as an increasing tuple of vertices. -/
noncomputable def tuple (s : (triangulation M).Simplex n) : M.Simplex n :=
  ⟨fun i => (numbering M).symm (s.vertex i), fun i j h => (M.rel_iff _ _).2
    ⟨(numbering_lt_iff M).1 (by simpa using h), (M.isRelLowerSet_faces s.2.1).2 (fun x hx => by
      rw [← image_vertex s.2.2]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      obtain rfl | rfl := hx <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.insert_nonempty _ _)⟩, (image_vertex s.2.2 (e := numbering M)).symm ▸ s.2.1⟩

/-- The vertices of a simplex of the triangulation. -/
theorem vertices_tuple (s : (triangulation M).Simplex n) :
    (tuple s).vertices = s.1.map (numbering M).symm.toEmbedding :=
  image_vertex s.2.2

variable (M n) in
/-- The simplices of the triangulation are the increasing tuples that span a face. -/
noncomputable def tupleEquiv : (triangulation M).Simplex n ≃ M.Simplex n where
  toFun := tuple
  invFun u := ⟨u.vertices.map (numbering M).toEmbedding, by
    change Finset.map _ _ ∈ M.faces
    simpa [Finset.map_map] using (show u.vertices ∈ M.faces from u.2.2), by
    rw [Finset.card_map, u.card_vertices]⟩
  left_inv s := Subtype.ext (by simp [vertices_tuple, Finset.map_map])
  right_inv u := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (by
    simp [vertices_tuple, Finset.map_map])

/-- The faces of a simplex of the triangulation are those of its increasing tuple. -/
theorem face_tuple_eq_iff (s : (triangulation M).Simplex (n + 1)) (i : Fin (n + 2))
    (t : (triangulation M).Simplex n) :
    (tuple s).face i = tuple t ↔ s.1.erase (s.vertex i) = t.1 := by
  have h : ((tuple s).face i).vertices =
      (s.1.erase (s.vertex i)).map (numbering M).symm.toEmbedding := by
    rw [OrderedSimplicialComplex.Simplex.vertices_face, vertices_tuple, Finset.map_erase]
    rfl
  refine ⟨fun e => Finset.map_injective (numbering M).symm.toEmbedding ?_, fun e =>
    OrderedSimplicialComplex.Simplex.eq_of_vertices_eq ?_⟩
  · rw [← h, e, vertices_tuple]
  · rw [h, e, vertices_tuple]

variable (M)

/-- The signs of the 4-simplices as an orientation of the triangulation. -/
noncomputable def signOrientation : (triangulation M).Orientation 4 where
  sign s := M.sign (tuple s)
  boundary_eq_zero t ht := by
    let _ := TriangulationB.Simplex.instFintype (triangulation M) 4
    by_cases hc : t.card = 4
    · refine Eq.trans ?_ (sum_inducedSign_eq_zero M (tuple ⟨t, ht, hc⟩))
      rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, ← (tupleEquiv M 4).sum_comp]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
        if_congr (face_tuple_eq_iff s i ⟨t, ht, hc⟩).symm ?_ rfl
      push_cast
      exact mul_comm _ _
    · refine finsum_eq_zero_of_forall_eq_zero fun s => Finset.sum_eq_zero fun i _ =>
        if_neg ?_
      rintro rfl
      exact hc ((Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ s.2.2 i)).trans
        (congrArg (· - 1) s.2.2))

/-- The triangulation of an ordered oriented combinatorial 4-manifold is a combinatorial
4-manifold. -/
theorem isCombinatorialFourManifold_triangulation :
    SimplicialComplex.IsCombinatorialFourManifold (triangulation M).complex :=
  isCombinatorialFourManifold_numberedComplex _ _ M.isCombinatorialFourManifold

end Manifold

section Converse

/-- A complex with numbered vertices as an ordered complex: the vertices of a simplex stand in the
order of their numbers. -/
def orderedComplex {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    OrderedSimplicialComplex (Fin n) where
  toAbstractSimplicialComplex := K
  rel v w := v < w ∧ {v, w} ∈ K.faces
  mem_of_rel h := h.2
  rel_irrefl v h := lt_irrefl v h.1
  rel_trans hs _ hu _ _ _ hw h h' := ⟨h.1.trans h'.1, (K.isRelLowerSet_faces hs).2
    (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)⟩
  rel_or_rel hs _ hv _ hw hne := hne.lt_or_gt.imp
    (fun h => ⟨h, (K.isRelLowerSet_faces hs).2
      (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)⟩)
    fun h => ⟨h, (K.isRelLowerSet_faces hs).2
      (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hv)) (Finset.insert_nonempty _ _)⟩

variable {X : Type t} [TopologicalSpace X] {T : TriangulationB X} {n : ℕ}

/-- A simplex of the ordered complex of a triangulation as a simplex of the triangulation. -/
def toSimplex (s : (orderedComplex T.complex).Simplex n) : T.Simplex n :=
  ⟨s.vertices, s.2.2, s.card_vertices⟩

/-- The vertices of both simplices stand in the same order. -/
theorem vertex_toSimplex (s : (orderedComplex T.complex).Simplex n) (i : Fin (n + 1)) :
    (toSimplex s).vertex i = s.1 i := by
  refine (congrFun (Finset.orderEmbOfFin_unique (toSimplex s).2.2
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) fun i j h => (s.2.1 i j h).1) i).symm

/-- The faces of both simplices are the same. -/
theorem erase_vertex_toSimplex (s : (orderedComplex T.complex).Simplex (n + 1)) (i : Fin (n + 2)) :
    (toSimplex s).1.erase ((toSimplex s).vertex i) = (s.face i).vertices := by
  rw [vertex_toSimplex, OrderedSimplicialComplex.Simplex.vertices_face]
  rfl

/-- The part of a simplex in the boundary of the signed sum of all simplices. -/
theorem sum_erase_vertex_eq (s : T.Simplex n) (c : ℤ) (i : Fin (n + 1)) :
    ∑ k : Fin (n + 1), (if s.1.erase (s.vertex k) = s.1.erase (s.vertex i) then
      (-1) ^ (k : ℕ) * c else 0) = (-1) ^ (i : ℕ) * c := by
  rw [Finset.sum_eq_single i (fun k _ hk => if_neg fun h => hk ?_)
    fun h => absurd (Finset.mem_univ _) h, if_pos rfl]
  exact s.vertex.injective ((Finset.erase_inj _ (Finset.orderEmbOfFin_mem _ _ _)).1 h)

theorem toSimplex_injective :
    Function.Injective (toSimplex : (orderedComplex T.complex).Simplex n → T.Simplex n) :=
  fun _ _ h => OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (congrArg (·.1) h)

/-- An oriented triangulation that is a combinatorial 4-manifold, as an ordered oriented
combinatorial 4-manifold on the same numbered vertices. -/
def ofOrientation (hT : SimplicialComplex.IsCombinatorialFourManifold T.complex)
    (o : T.Orientation 4) : OrientedCombinatorialFourManifold (Fin T.numVertices) where
  toOrderedSimplicialComplex := orderedComplex T.complex
  order := inferInstance
  rel_iff _ _ := Iff.rfl
  isCombinatorialFourManifold := hT
  sign s := o.sign (toSimplex s)
  sign_coherent t t' i j hne h := by
    have ht : (toSimplex t).1.erase ((toSimplex t).vertex i) = (t.face i).vertices :=
      erase_vertex_toSimplex t i
    have ht' : (toSimplex t').1.erase ((toSimplex t').vertex j) = (t.face i).vertices :=
      (erase_vertex_toSimplex t' j).trans (congrArg _ h.symm)
    have key := o.boundary_eq_zero (t.face i).vertices (t.face i).2.2
    rw [finsum_eq_sum_of_fintype, Finset.sum_eq_add (toSimplex t) (toSimplex t')
      (toSimplex_injective.ne hne) (fun s _ hs => Finset.sum_eq_zero fun k _ => if_neg fun hk => ?_)
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)] at key
    · rw [← ht, sum_erase_vertex_eq, ht, ← ht', sum_erase_vertex_eq] at key
      refine Units.ext ?_
      push_cast
      linarith
    · have hc := natCard_cofaces_le_two hT (toSimplex (t.face i))
      rw [Nat.card_eq_fintype_card] at hc
      refine absurd (Fintype.two_lt_card_iff.2 ⟨⟨toSimplex t, ?_⟩, ⟨toSimplex t', ?_⟩, ⟨s, ?_⟩,
        fun e => toSimplex_injective.ne hne (congrArg (·.1) e),
        fun e => hs.1 (congrArg (·.1) e).symm, fun e => hs.2 (congrArg (·.1) e).symm⟩) hc.not_gt
      · exact ht.symm.subset.trans (Finset.erase_subset _ _)
      · exact ht'.symm.subset.trans (Finset.erase_subset _ _)
      · exact hk.symm.subset.trans (Finset.erase_subset _ _)

/-- Every oriented triangulation that is a combinatorial 4-manifold comes from exactly one ordered
oriented combinatorial 4-manifold on the same numbered vertices. -/
theorem existsUnique_orientedCombinatorialFourManifold
    (hT : SimplicialComplex.IsCombinatorialFourManifold T.complex) (o : T.Orientation 4) :
    ∃! M : OrientedCombinatorialFourManifold (Fin T.numVertices),
      M.toAbstractSimplicialComplex = T.complex ∧
        M.order = (inferInstance : LinearOrder (Fin T.numVertices)) ∧
        ∀ (s : M.Simplex 4) (hs : s.vertices ∈ T.complex.faces),
          M.sign s = o.sign ⟨s.vertices, hs, s.card_vertices⟩ := by
  refine ⟨ofOrientation hT o, ⟨rfl, rfl, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨⟨K, rel, h1, h2, h3, h4⟩, order, hrel, hM, sign, hs⟩ ⟨rfl, rfl, hsign⟩
  obtain rfl : rel = fun v w => v < w ∧ {v, w} ∈ T.complex.faces :=
    funext₂ fun v w => propext (hrel v w)
  obtain rfl : sign = fun s => o.sign ⟨s.vertices, s.2.2, s.card_vertices⟩ :=
    funext fun s => hsign s s.2.2
  rfl

end Converse

end Published2.Links.Triangulation
