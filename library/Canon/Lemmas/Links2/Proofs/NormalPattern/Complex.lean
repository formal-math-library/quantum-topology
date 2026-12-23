import Canon.Bridge.Proofs.Export.Knot.PatternCurves
import Canon.Export.Knot.NormalPattern
import Canon.Lemmas.Export.Knot.PatternComplexes
import Canon.Lemmas.Links2.PureComplex
import Canon.SimplicialComplex.StarLink

/-!
# Complexes of tetrahedra are pure complexes of dimension three

The proofs on normal patterns work with a finite set of tetrahedra on ordered vertices. Such a set
is the same as a finite simplicial complex that is pure of dimension three. Under this equivalence
the triangles, edges and stars of the one are those of the other.

## Main results

* `Published2.Links.NormalPattern.complexEquiv`: complexes of tetrahedra are the finite pure
  complexes of dimension three.
* `Published2.Links.NormalPattern.coe_triangles`, `Published2.Links.NormalPattern.coe_tetsAt`,
  `Published2.Links.NormalPattern.coe_trianglesAt`: triangles and stars agree.
* `Published2.Links.NormalPattern.isPseudomanifold_iff`: the two notions of pseudomanifold.
-/

open Finset PreAbstractSimplicialComplex Export.ArcPatternTest

namespace Published2.Links.NormalPattern

variable {V : Type*}

/-- The simplicial complex whose faces are the nonempty sets of vertices of the tetrahedra. -/
abbrev toComplex (K : Canon.TetraComplex V) : PreAbstractSimplicialComplex V :=
  complexOf (K.tets : Set (Finset V))

/-- The tetrahedra are the faces with four vertices. -/
theorem mem_tets_iff {K : Canon.TetraComplex V} {t : Finset V} :
    t ∈ K.tets ↔ t ∈ (toComplex K).faces ∧ t.card = 4 :=
  (mem_tetrahedra_iff K.card_of_mem).symm

/-- The tetrahedra are the facets of the pure complex. -/
theorem coe_tets (K : Canon.TetraComplex V) :
    (K.tets : Set (Finset V)) = PureComplex.facets (toComplex K) 3 :=
  Set.ext fun _ => mem_tets_iff

/-- The complex of a set of tetrahedra has finitely many faces. -/
theorem finite_faces (K : Canon.TetraComplex V) : (toComplex K).faces.Finite := by
  classical
  exact (K.tets.biUnion Finset.powerset).finite_toSet.subset fun s ⟨_, t, ht, hst⟩ =>
    mem_coe.2 (mem_biUnion.2 ⟨t, ht, mem_powerset.2 hst⟩)

/-- The complex of a set of tetrahedra is pure of dimension three. -/
theorem isPure (K : Canon.TetraComplex V) : PureComplex.IsPure (toComplex K) 3 :=
  fun _ ⟨_, t, ht, hst⟩ => ⟨t, mem_tets_iff.1 ht, hst⟩

/-- **Complexes of tetrahedra are pure complexes.** A finite set of tetrahedra is the same as a
finite simplicial complex that is pure of dimension three: the tetrahedra are its facets, and its
faces are the nonempty sets of vertices of the tetrahedra. -/
noncomputable def complexEquiv : Canon.TetraComplex V ≃
    {K : PreAbstractSimplicialComplex V // K.faces.Finite ∧ PureComplex.IsPure K 3} where
  toFun K := ⟨toComplex K, finite_faces K, isPure K⟩
  invFun K :=
    { tets := (K.2.1.subset (Set.sep_subset _ _) : (PureComplex.facets K.1 3).Finite).toFinset
      card_of_mem := fun _ hs => ((Set.Finite.mem_toFinset _).1 hs).2 }
  left_inv K := by
    obtain ⟨T, hT⟩ := K
    rw [Canon.TetraComplex.mk.injEq]
    ext t
    rw [Set.Finite.mem_toFinset, ← coe_tets, mem_coe]
  right_inv K := by
    refine Subtype.ext (PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_))
    constructor
    · rintro ⟨hs, t, ht, hst⟩
      exact (K.1.isRelLowerSet_faces ((Set.Finite.mem_toFinset _).1 ht).1).2 hst hs
    · intro hs
      obtain ⟨t, ht, hst⟩ := K.2.2 s hs
      exact ⟨(K.1.isRelLowerSet_faces hs).1, t, (Set.Finite.mem_toFinset _).2 ht, hst⟩

variable (K : Canon.TetraComplex V)

/-- A set of `n` vertices, `n` positive, is a face exactly when it lies in a tetrahedron. -/
theorem mem_faces_iff {n : ℕ} (hn : 0 < n) {s : Finset V} :
    s ∈ (toComplex K).faces ∧ s.card = n ↔ ∃ t ∈ K.tets, s ⊆ t ∧ s.card = n :=
  ⟨fun ⟨⟨_, t, ht, hst⟩, hs⟩ => ⟨t, ht, hst, hs⟩,
    fun ⟨t, ht, hst, hs⟩ => ⟨⟨card_pos.1 (hs ▸ hn), t, ht, hst⟩, hs⟩⟩

variable [LinearOrder V]

/-- The triangles of a complex of tetrahedra are the faces with three vertices. -/
theorem mem_triangles_iff {F : Finset V} :
    F ∈ K.triangles ↔ F ∈ (toComplex K).faces ∧ F.card = 3 :=
  K.mem_triangles.trans (mem_faces_iff K (by norm_num)).symm

/-- **Triangles agree.** The triangles of a complex of tetrahedra are the ridges of the pure
complex of dimension three. -/
theorem coe_triangles : (K.triangles : Set (Finset V)) = PureComplex.ridges (toComplex K) 3 :=
  Set.ext fun _ => (mem_triangles_iff K).trans
    ⟨fun h => (isPure K).mem_ridges h.1 h.2,
      fun h => ⟨PureComplex.mem_faces_of_mem_ridges three_pos h, h.2⟩⟩

/-- The edges of a complex of tetrahedra are the faces with two vertices. -/
theorem mem_edges_iff {e : Finset V} :
    e ∈ K.edges ↔ e ∈ (toComplex K).faces ∧ e.card = 2 :=
  K.mem_edges.trans (mem_faces_iff K (by norm_num)).symm

/-- **Stars agree.** The tetrahedra at a face are the tetrahedra of its star. -/
theorem coe_tetsAt (f : (toComplex K).faces) :
    (K.tetsAt f : Set (Finset V)) = PureComplex.facets ((toComplex K).simplexStar f) 3 := by
  ext t
  rw [Canon.TetraComplex.tetsAt, coe_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ht, hft⟩
    have h := mem_tets_iff.1 ht
    exact ⟨⟨h.1.1, t, h.1, hft, Subset.refl t⟩, h.2⟩
  · rintro ⟨⟨ht, u, ⟨_, w, hw, huw⟩, hfu, htu⟩, h4⟩
    obtain rfl : t = w := eq_of_subset_of_card_le (htu.trans huw) (by rw [K.card_of_mem w hw, h4])
    exact ⟨hw, hfu.trans huw⟩

/-- There are no tetrahedra at a nonempty set that is not a face. -/
theorem tetsAt_eq_empty {f : Finset V} (hf : f.Nonempty) (h : f ∉ (toComplex K).faces) :
    K.tetsAt f = ∅ :=
  filter_eq_empty_iff.2 fun _ ht hft => h ⟨hf, _, ht, hft⟩

/-- **Triangles at an edge agree.** The triangles at a face are the triangles of its star that
contain it. -/
theorem coe_trianglesAt (e : (toComplex K).faces) :
    (K.trianglesAt e : Set (Finset V)) =
      {F ∈ PureComplex.ridges ((toComplex K).simplexStar e) 3 | (e : Finset V) ⊆ F} := by
  ext F
  rw [Canon.TetraComplex.trianglesAt, coe_filter, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    K.mem_triangles, PureComplex.ridges, ← coe_tetsAt]
  simp only [Canon.TetraComplex.tetsAt, coe_filter, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨t, ht, hFt, hF⟩, heF⟩ => ⟨⟨⟨t, ⟨ht, heF.trans hFt⟩, hFt⟩, hF⟩, heF⟩,
    fun ⟨⟨⟨t, ht, hFt⟩, hF⟩, heF⟩ => ⟨⟨t, ht.1, hFt, hF⟩, heF⟩⟩

/-- Two tetrahedra are adjacent at a set of vertices when they share a triangle containing it. -/
theorem isAdjacentAt_iff {e s t : Finset V} :
    Export.IsAdjacentAt (toComplex K) e s t ↔
      ∃ F ∈ K.trianglesAt e, s ∈ K.tetsAt F ∧ t ∈ K.tetsAt F := by
  simp only [Canon.TetraComplex.trianglesAt, Canon.TetraComplex.tetsAt, mem_filter]
  constructor
  · rintro ⟨hs, hs4, ht, ht4, F, hF, heF, hFs, hFt⟩
    have hs := mem_tets_iff.2 ⟨hs, hs4⟩
    exact ⟨F, ⟨K.mem_triangles.2 ⟨s, hs, hFs, hF⟩, heF⟩, ⟨hs, hFs⟩, mem_tets_iff.2 ⟨ht, ht4⟩, hFt⟩
  · rintro ⟨F, ⟨hF, heF⟩, ⟨hs, hFs⟩, ht, hFt⟩
    obtain ⟨_, _, _, hF3⟩ := K.mem_triangles.1 hF
    have hs := mem_tets_iff.1 hs
    have ht := mem_tets_iff.1 ht
    exact ⟨hs.1, hs.2, ht.1, ht.2, F, hF3, heF, hFs, hFt⟩

/-- The tetrahedra at an edge are connected through triangles at that edge: labellings that agree
across those triangles are constant exactly when chains of adjacent tetrahedra join any two. -/
theorem star_connected_iff (e : Finset V) :
    (∀ d : Finset V → ZMod 2,
      (∀ F ∈ K.trianglesAt e, ∀ s ∈ K.tetsAt F, ∀ t ∈ K.tetsAt F, d s = d t) →
        ∀ s ∈ K.tetsAt e, ∀ t ∈ K.tetsAt e, d s = d t) ↔
      ∀ s ∈ K.tetsAt e, ∀ t ∈ K.tetsAt e,
        Relation.EqvGen (Export.IsAdjacentAt (toComplex K) e) s t := by
  classical
  constructor
  · intro h s hs t ht
    have := h (fun u => if Relation.EqvGen (Export.IsAdjacentAt (toComplex K) e) s u then 1 else 0)
      (fun F hF u hu w hw => ?_) s hs t ht
    · by_contra hn
      simp [hn, Relation.EqvGen.refl] at this
    · have huw : Relation.EqvGen (Export.IsAdjacentAt (toComplex K) e) u w :=
        .rel _ _ ((isAdjacentAt_iff K).2 ⟨F, hF, hu, hw⟩)
      exact if_congr ⟨fun h => h.trans _ _ _ huw, fun h => h.trans _ _ _ (huw.symm _ _)⟩ rfl rfl
  · intro h d hd s hs t ht
    refine Relation.EqvGen.rec (fun u w huw => ?_) (fun _ => rfl) (fun _ _ _ h => h.symm)
      (fun _ _ _ _ _ h h' => h.trans h') (h s hs t ht)
    obtain ⟨F, hF, hu, hw⟩ := (isAdjacentAt_iff K).1 huw
    exact hd F hF u hu w hw

/-- **Pseudomanifolds.** The complex of a set of tetrahedra is a pseudomanifold exactly when it is
one in the sense of the proofs, there is a tetrahedron at all, and any two tetrahedra are joined by
a chain in which neighbours share a triangle. So the notion of the proofs is the official one
without strong connectivity, with the empty complex allowed. -/
theorem isPseudomanifold_iff : Export.IsPseudomanifold (toComplex K) ↔
    K.IsPseudoManifold ∧ K.tets.Nonempty ∧ ∀ s ∈ K.tets, ∀ t ∈ K.tets,
      Relation.EqvGen (Export.IsAdjacentAt (toComplex K) ∅) s t := by
  have hle : (∀ F ∈ K.triangles, (K.tetsAt F).card ≤ 2) ↔ ∀ F ∈ (toComplex K).faces, F.card = 3 →
      {t | t ∈ (toComplex K).faces ∧ t.card = 4 ∧ F ⊆ t}.ncard ≤ 2 := by
    have hn : ∀ F : Finset V, {t | t ∈ (toComplex K).faces ∧ t.card = 4 ∧ F ⊆ t}.ncard =
        (K.tetsAt F).card := fun F => by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext t
      rw [Canon.TetraComplex.tetsAt, coe_filter, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        mem_tets_iff, and_assoc]
    simp only [hn, mem_triangles_iff]
    exact ⟨fun h F hF hF3 => h F ⟨hF, hF3⟩, fun h F hF => h F hF.1 hF.2⟩
  have hedge : (∀ e ∈ K.edges, ∀ d : Finset V → ZMod 2,
      (∀ F ∈ K.trianglesAt e, ∀ s ∈ K.tetsAt F, ∀ t ∈ K.tetsAt F, d s = d t) →
        ∀ s ∈ K.tetsAt e, ∀ t ∈ K.tetsAt e, d s = d t) ↔
      ∀ e ∈ (toComplex K).faces, e.card = 2 → ∀ s ∈ (toComplex K).faces, s.card = 4 → e ⊆ s →
        ∀ t ∈ (toComplex K).faces, t.card = 4 → e ⊆ t →
          Relation.EqvGen (Export.IsAdjacentAt (toComplex K) e) s t := by
    refine (forall₂_congr fun e _ => star_connected_iff K e).trans ?_
    simp only [mem_edges_iff, Canon.TetraComplex.tetsAt, mem_filter, mem_tets_iff]
    exact ⟨fun h e he he2 s hs hs4 hes t ht ht4 het =>
        h e ⟨he, he2⟩ s ⟨⟨hs, hs4⟩, hes⟩ t ⟨⟨ht, ht4⟩, het⟩,
      fun h e he s hs t ht => h e he.1 he.2 s hs.1.1 hs.1.2 hs.2 t ht.1.1 ht.1.2 ht.2⟩
  constructor
  · intro h
    refine ⟨⟨hle.2 h.ncard_tetrahedra_le, hedge.2 h.connected_at_edge⟩, ?_, fun s hs t ht => ?_⟩
    · obtain ⟨_, _, t, ht, -⟩ := h.nonempty
      exact ⟨t, ht⟩
    · have hs := mem_tets_iff.1 hs
      have ht := mem_tets_iff.1 ht
      exact h.strongly_connected s hs.1 hs.2 t ht.1 ht.2
  · rintro ⟨h, ⟨t, ht⟩, hc⟩
    exact ⟨finite_faces K, ⟨t, (mem_tets_iff.1 ht).1⟩,
      fun s hs => let ⟨t, ht, hst⟩ := isPure K s hs; ⟨t, ht.1, ht.2, hst⟩,
      hle.1 h.card_tetsAt_le,
      fun s hs hs4 t ht ht4 => hc s (mem_tets_iff.2 ⟨hs, hs4⟩) t (mem_tets_iff.2 ⟨ht, ht4⟩),
      hedge.1 h.star_connected⟩

end Published2.Links.NormalPattern
