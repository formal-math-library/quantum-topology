/-
The rim and the steps of a listed surface, as the boundary and the edge paths of a complex.
-/
import Canon.Published2.Pseudomanifold.Boundary
import Canon.Published2.SimplicialPath
import Canon.Surface.ConjugacyProblem.Proofs.Double.RimCycles

/-!
# The rim and the steps of a listed surface

The decision procedure for conjugacy of surface homeomorphisms gets a surface as a list of
simplices, each a list of numbers, and a bound; numbers above the bound are ignored.  The edges that
the program finds on the rim are those of the boundary of the listed complex.  The relators that it
writes down for the double of the surface are those of the edge paths of two copies of the complex
and the identifications of the copies along the boundary.

## Main definitions

* `Published2.Links.SurfaceDouble.vertexComplex c`: the listed complex on the set of its vertices.
* `Published2.Links.SurfaceDouble.letter k e`: the number of an oriented edge of the copy `k`.

## Main results

* `Published2.Links.SurfaceDouble.isRimPair_iff`: rim edges are the edges of the boundary.
* `Published2.Links.SurfaceDouble.isShared_iff`: what the two copies share.
* `Published2.Links.SurfaceDouble.relatorSet_stepRelators`: the relators of the program.

These hold for lists of simplices of dimension at most two, in particular for listed surfaces by
`length_faceLabels_le`.
-/

open NormalSurfaces.Conjugacy

namespace Published2.Links.SurfaceDouble

variable {c : ℕ × List (List ℕ)}

section Rim

theorem mem_listedFamily {s : Finset (Fin (c.1 + 1))} :
    s ∈ listedFamily c ↔ s.Nonempty ∧ ∃ m ∈ c.2, s ⊆ faceOfList c m :=
  and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
    forall₂_congr fun _ _ => mem_faceOfList.symm

/-- The simplices of a listed surface have dimension at most two. -/
theorem length_faceLabels_le
    (h : TopManifold.IsTopologicalManifold 2 (Manifold3.tetrahedraSpace c)) :
    ∀ m ∈ c.2, (faceLabels c m).length ≤ 3 := by
  intro m hm
  rw [length_faceLabels]
  rcases (faceOfList c m).eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  · simpa using card_le_three (isTopologicalManifold_space_listComplex h) (map_faceOfList_mem hm h0)

/-- **Rim edges.** For a list of simplices of dimension at most two the program finds the pair
`(a, b)` on the rim exactly when `a` and `b` are the two vertices of an edge of the boundary of the
listed complex. -/
theorem isRimPair_iff (hc : ∀ m ∈ c.2, (faceLabels c m).length ≤ 3) (a b : Fin (c.1 + 1)) :
    isRimPair c a b = true ↔ a ≠ b ∧ {a, b} ∈ Pseudomanifold.boundary (listedFamily c) 2 := by
  have key (u : Finset (Fin (c.1 + 1))) : (u ∈ listedFamily c ∧ {a, b} ⊆ u ∧ u.card = 2 + 1) ↔
      ∃ m ∈ c.2, isTriangleAt c a b m = true ∧ faceOfList c m = u := by
    simp only [isTriangleAt_iff, length_faceLabels, mem_listedFamily, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, Nat.le_of_lt_succ a.2, Nat.le_of_lt_succ b.2, true_and]
    constructor
    · rintro ⟨⟨-, m, hm, hum⟩, ⟨ha, hb⟩, h3⟩
      have hle := length_faceLabels m ▸ hc m hm
      obtain rfl := Finset.eq_of_subset_of_card_le hum (by omega)
      exact ⟨m, hm, ⟨h3, mem_faceOfList.1 ha, mem_faceOfList.1 hb⟩, rfl⟩
    · rintro ⟨m, hm, ⟨h3, ha, hb⟩, rfl⟩
      exact ⟨⟨⟨a, mem_faceOfList.2 ha⟩, m, hm, subset_rfl⟩,
        ⟨mem_faceOfList.2 ha, mem_faceOfList.2 hb⟩, h3⟩
  have hrim : isRimPair c a b = true ↔ a ≠ b ∧ ∃! u, u ∈ listedFamily c ∧ {a, b} ⊆ u ∧
      u.card = 2 + 1 := by
    simp only [isRimPair, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, key, and_assoc,
      Fin.val_inj, faceLabels_eq_iff]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨⟨m, hm, h⟩, huniq⟩
      refine ⟨faceOfList c m, ⟨m, hm, h, rfl⟩, ?_⟩
      rintro _ ⟨m', hm', h', rfl⟩
      exact (huniq m' hm' m hm).resolve_left (by simp [h, h'])
    · rintro ⟨_, ⟨m, hm, h, rfl⟩, huniq⟩
      refine ⟨⟨m, hm, h⟩, fun m₁ hm₁ m₂ hm₂ => or_iff_not_imp_left.2 fun h₁₂ => ?_⟩
      rw [Bool.not_eq_false, Bool.and_eq_true] at h₁₂
      exact (huniq _ ⟨m₁, hm₁, h₁₂.1, rfl⟩).trans (huniq _ ⟨m₂, hm₂, h₁₂.2, rfl⟩).symm
  rw [hrim]
  refine and_congr_right fun hab => ⟨fun h => ?_, ?_⟩
  · obtain ⟨u, ⟨hu, hsub, -⟩, -⟩ := id h
    exact ⟨⟨a, Finset.mem_insert_self _ _⟩, {a, b},
      ((listedFamily c).isRelLowerSet_faces hu).2 hsub ⟨a, Finset.mem_insert_self _ _⟩, subset_rfl,
      Finset.card_pair hab, h⟩
  · rintro ⟨-, t, -, hsub, h2, h⟩
    rwa [← Finset.eq_of_subset_of_card_le hsub (by rw [h2, Finset.card_pair hab])] at h

/-- The simplices of the boundary are those in a rim edge. -/
theorem mem_boundary_iff (hc : ∀ m ∈ c.2, (faceLabels c m).length ≤ 3)
    {s : Finset (Fin (c.1 + 1))} : s ∈ Pseudomanifold.boundary (listedFamily c) 2 ↔
      s.Nonempty ∧ ∃ x y : Fin (c.1 + 1), isRimPair c x y = true ∧ s ⊆ {x, y} := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨t, ht, hst, h2, h⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h2
    exact ⟨x, y, (isRimPair_iff hc x y).2 ⟨hxy, ⟨x, Finset.mem_insert_self _ _⟩, _, ht, subset_rfl,
      h2, h⟩, hst⟩
  · rintro ⟨x, y, h, hs⟩
    obtain ⟨-, -, t, ht, hxy, h2, h⟩ := (isRimPair_iff hc x y).1 h
    exact ⟨t, ht, hs.trans hxy, h2, h⟩

/-- **The shared part.** The two copies of the listed complex share the segment from `a` to `b` when
`a` and `b` lie in one simplex of the boundary; they share everything when the boundary is empty. -/
theorem isShared_iff (hc : ∀ m ∈ c.2, (faceLabels c m).length ≤ 3) (a b : Fin (c.1 + 1)) :
    isShared c a b = true ↔ Pseudomanifold.boundary (listedFamily c) 2 = ⊥ ∨
      {a, b} ∈ Pseudomanifold.boundary (listedFamily c) 2 := by
  have hmem (p : ℕ × ℕ) : p ∈ rimPairs c ↔
      ∃ x y : Fin (c.1 + 1), isRimPair c x y = true ∧ p = ((x : ℕ), (y : ℕ)) := by
    simp only [rimPairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨⟨x, hx, y, hy, rfl⟩, h⟩
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, h, rfl⟩
    · rintro ⟨x, y, h, rfl⟩
      exact ⟨⟨x, x.2, y, y.2, rfl⟩, h⟩
  rw [NormalSurfaces.Conjugacy.isShared_iff]
  refine or_congr ?_ ?_
  · rw [List.eq_nil_iff_forall_not_mem, ← le_bot_iff]
    constructor
    · intro h s hs
      obtain ⟨-, x, y, hxy, -⟩ := (mem_boundary_iff hc).1 hs
      exact h _ ((hmem _).2 ⟨x, y, hxy, rfl⟩)
    · intro h p hp
      obtain ⟨x, y, hxy, -⟩ := (hmem p).1 hp
      exact h ((isRimPair_iff hc x y).1 hxy).2
  · rw [mem_boundary_iff hc, and_iff_right ⟨a, Finset.mem_insert_self _ _⟩]
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨x, y, hxy, rfl⟩ := (hmem p).1 hp
      exact ⟨x, y, hxy, by simpa only [Fin.val_inj] using h⟩
    · rintro ⟨x, y, hxy, h⟩
      exact ⟨_, (hmem _).2 ⟨x, y, hxy, rfl⟩, by simpa only [Fin.val_inj] using h⟩

end Rim

section Steps

/-- The vertices of the listed complex: the labels of the listed simplices. -/
abbrev Vertex (c : ℕ × List (List ℕ)) : Type :=
  {i : Fin (c.1 + 1) // ({i} : Finset (Fin (c.1 + 1))) ∈ listedFamily c}

/-- The listed simplicial complex on the set of its vertices. -/
def vertexComplex (c : ℕ × List (List ℕ)) : AbstractSimplicialComplex (Vertex c) where
  faces := {s | s.Nonempty ∧ ∃ m ∈ c.2, ∀ i ∈ s, i.1 ∈ faceOfList c m}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hrs hr =>
    ⟨hr, hs.2.imp fun _ hm => ⟨hm.1, fun i hi => hm.2 i (hrs hi)⟩⟩⟩
  singleton_mem := fun i => ⟨Finset.singleton_nonempty i,
    (mem_listedFamily.1 i.2).2.imp fun _ hm => ⟨hm.1, fun _ hj =>
      Finset.mem_singleton.1 hj ▸ Finset.singleton_subset_iff.1 hm.2⟩⟩

/-- The number that the program gives to an oriented edge on the side `k`. -/
def letter (k : Bool)
    (e : SimplicialPath.OrientedEdge (vertexComplex c).toPreAbstractSimplicialComplex) : ℕ :=
  stepCode (k, e.source.1, e.target.1)

/-- **The relators of the double.** For a list of simplices of dimension at most two the program
writes down the relators of the edge paths, without a tree, of two copies of the listed complex, and
for every oriented edge in the boundary a relator that identifies its two copies.  When the
boundary is empty, all edges are identified. -/
theorem relatorSet_stepRelators (hc : ∀ m ∈ c.2, (faceLabels c m).length ≤ 3) :
    relatorSet (stepRelators c) =
      (⋃ k, FreeGroup.map (letter k) ''
        SimplicialPath.relators (vertexComplex c).toPreAbstractSimplicialComplex ⊥) ∪
        {r | ∃ e : SimplicialPath.OrientedEdge (vertexComplex c).toPreAbstractSimplicialComplex,
          (Pseudomanifold.boundary (listedFamily c) 2 = ⊥ ∨
            {e.source.1, e.target.1} ∈ Pseudomanifold.boundary (listedFamily c) 2) ∧
          r = .of (letter true e) * (.of (letter false e))⁻¹} := by
  classical
  -- a label of a listed simplex as a vertex
  have hvert {m : List ℕ} (hm : m ∈ c.2) {a : ℕ} (ha : a ≤ c.1 ∧ a ∈ m) :
      ∃ i : Vertex c, (i.1 : ℕ) = a ∧ i.1 ∈ faceOfList c m :=
    have hi : (⟨a, Nat.lt_succ_of_le ha.1⟩ : Fin (c.1 + 1)) ∈ faceOfList c m :=
      mem_faceOfList.2 ha.2
    ⟨⟨_, mem_listedFamily.2 ⟨Finset.singleton_nonempty _, m, hm,
      Finset.singleton_subset_iff.2 hi⟩⟩, rfl, hi⟩
  have hlabel {m : List ℕ} {i : Vertex c} (hi : i.1 ∈ faceOfList c m) :
      (i.1 : ℕ) ∈ faceLabels c m :=
    mem_faceLabels.2 ⟨Nat.le_of_lt_succ i.1.2, mem_faceOfList.1 hi⟩
  ext r
  constructor
  · intro hr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨m, hm, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨k, hw⟩ : ∃ k, w ∈ faceRelators c k m :=
        (List.mem_append.1 hw).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨b, hb, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hw
      obtain ⟨a, rfl, ha'⟩ := hvert hm (mem_faceLabels.1 ha)
      obtain ⟨b, rfl, hb'⟩ := hvert hm (mem_faceLabels.1 hb)
      obtain ⟨d, rfl, hd'⟩ := hvert hm (mem_faceLabels.1 hd)
      have hs : ({a, b, d} : Finset (Vertex c)) ∈ vertexComplex c :=
        ⟨⟨a, by simp⟩, m, hm, by simp [ha', hb', hd']⟩
      exact .inl (Set.mem_iUnion.2 ⟨k, _, .inr ⟨_, hs, a, b, d, by simp, by simp, by simp, rfl⟩,
        rfl⟩)
    · obtain ⟨a, -, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨b, hflt, rfl⟩ := List.mem_map.1 hw
      obtain ⟨hab, hsh⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.1 hflt).2
      obtain ⟨ha, hb, m, hm, ham, hbm⟩ := inCommonFace_iff.1 hab
      obtain ⟨a, rfl, ha'⟩ := hvert hm ⟨ha, ham⟩
      obtain ⟨b, rfl, hb'⟩ := hvert hm ⟨hb, hbm⟩
      exact .inr ⟨⟨a, b, {a, b}, ⟨⟨a, by simp⟩, m, hm, by simp [ha', hb']⟩, by simp, by simp⟩,
        (isShared_iff hc _ _).1 hsh, rfl⟩
  · rintro (hr | ⟨⟨a, b, s, hs, ha, hb⟩, he, rfl⟩)
    · obtain ⟨k, _, h | ⟨s, hs, a, b, d, ha, hb, hd, rfl⟩, rfl⟩ := Set.mem_iUnion.1 hr
      · exact h.elim fun e he => he.1.elim
      obtain ⟨-, m, hm, h⟩ := hs
      refine List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, ?_⟩), rfl⟩
      have hin (k : Bool) : [(stepCode (k, a.1, b.1), true), (stepCode (k, b.1, d.1), true),
          (stepCode (k, a.1, d.1), false)] ∈ faceRelators c k m :=
        List.mem_flatMap.2 ⟨a.1, hlabel (h a ha), List.mem_flatMap.2
          ⟨b.1, hlabel (h b hb), List.mem_map.2 ⟨d.1, hlabel (h d hd), rfl⟩⟩⟩
      cases k
      · exact List.mem_append_left _ (hin _)
      · exact List.mem_append_right _ (hin _)
    · have hsh := (isShared_iff hc a.1 b.1).2 he
      obtain ⟨-, m, hm, h⟩ := hs
      have hab := inCommonFace_iff.2 ⟨Nat.le_of_lt_succ a.1.2, Nat.le_of_lt_succ b.1.2, m, hm,
        mem_faceOfList.1 (h a ha), mem_faceOfList.1 (h b hb)⟩
      exact List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_flatMap.2
        ⟨a.1, List.mem_range.2 a.1.2, List.mem_map.2 ⟨b.1, List.mem_filter.2
          ⟨List.mem_range.2 b.1.2, (Bool.and_eq_true _ _).mpr ⟨hab, hsh⟩⟩, rfl⟩⟩), rfl⟩

end Steps

end Published2.Links.SurfaceDouble
