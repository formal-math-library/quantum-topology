/-
The vertices of the boundary of a foam are those with the link of a boundary point.
-/
import Canon.LinkPoly.FoamEvaluation.Foam

/-!
# Boundary points of a foam and their links

* `GlFoam.Foam.isBoundaryLink_iff`: a vertex of a foam has the link of a boundary point exactly
  when a boundary side ends at it.
* `GlFoam.Foam.isClosed_iff_links`: a foam is closed exactly when all its vertices have links of
  interior points.
-/

namespace GlFoam.Foam

open Triangulation

variable {α : Type} [DecidableEq α] {F : Foam α}

/-- The link of a vertex has finitely many points. -/
theorem finite_neighbours (F : Foam α) (v : α) : (neighbours F.vertex v).Finite := by
  refine (Set.finite_range fun p : Fin F.numTriangles × Fin 3 => F.vertex p.1 p.2).subset ?_
  rintro w ⟨s, hs⟩
  rcases Sym2.eq_iff.1 hs with ⟨-, h⟩ | ⟨h, -⟩
  · exact ⟨(s.1, s.2 + 1), h⟩
  · exact ⟨s, h⟩

/-- A triangle through two points has a side between them. -/
theorem exists_side {a b : α} (hab : a ≠ b) {t : Fin F.numTriangles}
    (ha : a ∈ Set.range (F.vertex t)) (hb : b ∈ Set.range (F.vertex t)) :
    ∃ k, edge F.vertex (t, k) = s(a, b) := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have : j = i + 1 ∨ i = j + 1 := by
    have : i ≠ j := fun h => hab (h ▸ rfl)
    omega
  rcases this with rfl | rfl
  · exact ⟨i, rfl⟩
  · exact ⟨j, Sym2.eq_swap⟩

/-- Two triangles with three corners in common are one. -/
theorem triangle_eq {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {t t' : Fin F.numTriangles}
    (ht : ∀ x ∈ [a, b, c], x ∈ Set.range (F.vertex t))
    (ht' : ∀ x ∈ [a, b, c], x ∈ Set.range (F.vertex t')) : t = t' := by
  apply F.triangle_injective
  have key : ∀ u, (∀ x ∈ [a, b, c], x ∈ Set.range (F.vertex u)) →
      Finset.univ.image (F.vertex u) = ({a, b, c} : Finset α) := by
    intro u hu
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      obtain ⟨k, hk⟩ := hu x (by simpa using hx)
      exact Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩
    · rw [Finset.card_image_of_injective _ (F.vertex_injective u)]
      simp [hab, hac, hbc]
  exact (key t ht).trans (key t' ht').symm

/-- The ends of a side differ from each other. -/
theorem ne_of_edge_eq {s : Fin F.numTriangles × Fin 3} {v w : α}
    (hs : edge F.vertex s = s(v, w)) : v ≠ w := by
  have hne : tail F.vertex s ≠ head F.vertex s := fun h =>
    absurd (F.vertex_injective s.1 h) ((by decide : ∀ k : Fin 3, k ≠ k + 1) s.2)
  rintro rfl
  rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne (h1.trans h2.symm)

/-- A point of the link of a vertex is not this vertex. -/
theorem ne_neighbour {v : α} (w : neighbours F.vertex v) : v ≠ (w : α) := by
  obtain ⟨w, u, hu⟩ := w
  exact ne_of_edge_eq hu

/-- A boundary side at a vertex ends at a point of its link with one arc. -/
theorem ncard_neighborSet_of_boundary {v : α} {z : neighbours F.vertex v}
    {s : Fin F.numTriangles × Fin 3} (hs : edge F.vertex s = s(v, z))
    (hb : IsBoundary F.vertex s) :
    ((linkGraph F.vertex v).neighborSet z).ncard ≤ 1 := by
  have := (finite_neighbours F v).to_subtype
  rw [Set.ncard_le_one_iff (Set.toFinite _)]
  intro x y hx hy
  have key : ∀ t, v ∈ Set.range (F.vertex t) → (z : α) ∈ Set.range (F.vertex t) → t = s.1 := by
    intro t h1 h2
    obtain ⟨k, hk⟩ := exists_side (ne_of_edge_eq hs) h1 h2
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hb
    have h1 : (t, k) ∈ sidesAlong F.vertex s :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.trans hs.symm⟩
    have h2 : s ∈ sidesAlong F.vertex s := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    rw [ha, Finset.mem_singleton] at h1 h2
    exact congrArg Prod.fst (h1.trans h2.symm)
  obtain ⟨hzx, t, hv, hz, hx⟩ := hx
  obtain ⟨hzy, t', hv', hz', hy⟩ := hy
  obtain rfl := key t hv hz
  obtain rfl := key t' hv' hz'
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, hj⟩ := hz
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb'⟩ := hy
  have hij : i ≠ j := fun e => ne_neighbour z (hi.symm.trans ((congrArg (F.vertex s.1) e).trans hj))
  have hia : i ≠ a := fun e => ne_neighbour x (hi.symm.trans ((congrArg (F.vertex s.1) e).trans ha))
  have hib : i ≠ b := fun e => ne_neighbour y (hi.symm.trans ((congrArg (F.vertex s.1) e).trans hb'))
  have hja : j ≠ a := fun e => hzx (Subtype.ext (hj.symm.trans ((congrArg (F.vertex s.1) e).trans ha)))
  have hjb : j ≠ b := fun e => hzy (Subtype.ext (hj.symm.trans ((congrArg (F.vertex s.1) e).trans hb')))
  obtain rfl : a = b := by omega
  exact Subtype.ext (ha.symm.trans hb')

/-- At a side off the boundary the point of the link at its other end has two arcs or more. -/
theorem two_le_ncard_neighborSet {v : α} {z : neighbours F.vertex v}
    {s : Fin F.numTriangles × Fin 3} (hs : edge F.vertex s = s(v, z))
    (hb : ¬ IsBoundary F.vertex s) :
    2 ≤ ((linkGraph F.vertex v).neighborSet z).ncard := by
  have := (finite_neighbours F v).to_subtype
  have hmem : s ∈ sidesAlong F.vertex s := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨s', hs', hne⟩ : ∃ s' ∈ sidesAlong F.vertex s, s' ≠ s := by
    by_contra h
    push Not at h
    exact hb (Finset.card_eq_one.2 ⟨s, Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, h⟩⟩)
  have hs' : edge F.vertex s' = s(v, z) := ((Finset.mem_filter.1 hs').2).trans hs
  have side : ∀ u, edge F.vertex u = s(v, z) → ∀ x ∈ [v, (z : α)],
      x ∈ Set.range (F.vertex u.1) := by
    intro u hu x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases Sym2.eq_iff.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with rfl | rfl <;>
      first
      | exact ⟨u.2, h1⟩
      | exact ⟨u.2 + 1, h2⟩
  have third : ∀ u, edge F.vertex u = s(v, z) → ∃ w : neighbours F.vertex v,
      (w : α) = F.vertex u.1 (u.2 + 2) ∧ (linkGraph F.vertex v).Adj z w := by
    intro u hu
    have h3 : u.2 + 2 + 1 = u.2 := (by decide : ∀ k : Fin 3, k + 2 + 1 = k) u.2
    have hk : ∀ i, i ≠ u.2 + 2 → F.vertex u.1 i ≠ F.vertex u.1 (u.2 + 2) := fun i hi e =>
      hi (F.vertex_injective u.1 e)
    have hw : F.vertex u.1 (u.2 + 2) ∈ neighbours F.vertex v := by
      rcases Sym2.eq_iff.1 hu with ⟨h1, -⟩ | ⟨-, h1⟩
      · refine ⟨(u.1, u.2 + 2), ?_⟩
        rw [← h1]
        show s(F.vertex u.1 (u.2 + 2), F.vertex u.1 (u.2 + 2 + 1)) = _
        rw [h3, Sym2.eq_swap]
        rfl
      · refine ⟨(u.1, u.2 + 1), ?_⟩
        rw [← h1]
        show s(F.vertex u.1 (u.2 + 1), F.vertex u.1 (u.2 + 1 + 1)) = _
        rw [(by decide : ∀ k : Fin 3, k + 1 + 1 = k + 2) u.2]
        rfl
    refine ⟨⟨_, hw⟩, rfl, fun e => ?_, u.1, side u hu v (by simp), side u hu z (by simp),
      Set.mem_range_self _⟩
    have e : (z : α) = F.vertex u.1 (u.2 + 2) := congrArg Subtype.val e
    rcases Sym2.eq_iff.1 hu with ⟨-, h⟩ | ⟨h, -⟩
    · exact hk _ ((by decide : ∀ k : Fin 3, k + 1 ≠ k + 2) u.2) (h.trans e)
    · exact hk _ ((by decide : ∀ k : Fin 3, k ≠ k + 2) u.2) (h.trans e)
  obtain ⟨w, hw, hzw⟩ := third s hs
  obtain ⟨w', hw', hzw'⟩ := third s' hs'
  have hne' : w ≠ w' := by
    intro e
    have ht : s.1 = s'.1 := by
      refine triangle_eq (F := F) (ne_of_edge_eq hs) (ne_neighbour w) (fun e => hzw.ne (Subtype.ext e)) (fun x hx => ?_) fun x hx => ?_
      all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      · rcases hx with rfl | rfl | rfl
        · exact side s hs _ (by simp)
        · exact side s hs _ (by simp)
        · exact ⟨_, hw.symm⟩
      · rcases hx with rfl | rfl | rfl
        · exact side s' hs' _ (by simp)
        · exact side s' hs' _ (by simp)
        · exact ⟨_, (hw'.symm.trans (congrArg Subtype.val e.symm))⟩
    obtain ⟨t, k⟩ := s
    obtain ⟨t', k'⟩ := s'
    obtain rfl : t = t' := ht
    have hk : k' = k := by
      have e2 : F.vertex t (k + 2) = F.vertex t (k' + 2) :=
        hw.symm.trans ((congrArg Subtype.val e).trans hw')
      exact (add_right_cancel (F.vertex_injective t e2)).symm
    exact hne (by rw [hk])
  exact (Set.one_lt_ncard (Set.toFinite _)).2 ⟨w, hzw, w', hzw', hne'⟩

/-- A vertex of a foam has the link of a boundary point exactly when a boundary side ends at
it. -/
theorem isBoundaryLink_iff (F : Foam α) {v : α} (hv : v ∈ points F.vertex) :
    IsBoundaryLink (linkGraph F.vertex v) ↔ ∃ s, IsBoundary F.vertex s ∧ v ∈ edge F.vertex s := by
  classical
  have := (finite_neighbours F v).fintype
  constructor
  · rintro ⟨hT, hcard, -, -⟩
    have : Nontrivial (neighbours F.vertex v) := by
      rw [Nat.card_eq_fintype_card] at hcard
      exact Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨z, hz⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨s, hs⟩ := z.2
    refine ⟨s, by_contra fun hb => ?_, by rw [hs]; exact Sym2.mem_mk_left _ _⟩
    have h := two_le_ncard_neighborSet hs hb
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
      SimpleGraph.card_neighborSet_eq_degree, hz] at h
    omega
  · rintro ⟨s, hb, hs⟩
    obtain ⟨w, hw⟩ := hs
    have h := ncard_neighborSet_of_boundary (z := ⟨w, s, hw⟩) hw hb
    refine (F.link v hv).resolve_left fun hi => ?_
    rcases hi.2.1 ⟨w, s, hw⟩ with h' | h' <;> omega

/-- A foam is closed exactly when the link of every vertex is that of an interior point. -/
theorem isClosed_iff_links (F : Foam α) :
    F.IsClosed ↔ ∀ v ∈ points F.vertex, IsInteriorLink (linkGraph F.vertex v) := by
  refine ⟨fun h v hv => (F.link v hv).resolve_right fun hb => ?_, fun h s hs => ?_⟩
  · obtain ⟨s, hs, -⟩ := (F.isBoundaryLink_iff hv).1 hb
    exact h s hs
  · have hv : tail F.vertex s ∈ points F.vertex :=
      Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩
    have hle := ncard_neighborSet_of_boundary (v := tail F.vertex s)
      (z := ⟨head F.vertex s, s, rfl⟩) rfl hs
    rcases (h _ hv).2.1 ⟨head F.vertex s, s, rfl⟩ with h' | h' <;> omega

end GlFoam.Foam
