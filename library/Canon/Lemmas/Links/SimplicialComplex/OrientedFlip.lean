/-
Bistellar moves on five vertices and the orientations that they carry over.
-/
import Canon.Lemmas.SimplicialComplex.FlipOrientation
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Bistellar moves on five vertices and orientations

A bistellar move of dimension three is the flip of a complex along two sets of vertices with five
elements in total.  The orientation `flipOrientation` that an oriented complex induces on its flip
agrees with the given one on the tetrahedra that are not removed, and a removed tetrahedron and a
new one induce the same orientation on a common triangle.

## Main results

* `Published.SimplicialComplex.exists_flippable`,
  `Published.SimplicialComplex.isBistellarMoveOfDim_flip`: bistellar moves are flips.
* `Published.SimplicialComplex.exists_exchange`: a new tetrahedron has a common triangle with a
  removed one.
* `Published.SimplicialComplex.mem_flipOrientation_iff_of_common`,
  `Published.SimplicialComplex.mem_flipOrientation_iff_of_exchange`: the induced orientation.
* `Published.SimplicialComplex.flippable_boundary`: a tetrahedron of the boundary of the 4-simplex
  can be subdivided at a new vertex.
-/

namespace Published.SimplicialComplex

open PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V] {K L : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
  {s t : Finset V}

/-- The flip is the complex that results from a bistellar move. -/
theorem flip_eq_bistellarFlip (K : PreAbstractSimplicialComplex V) (s t : Finset V) :
    K.flip s t = K.bistellarFlip s t := by
  ext f
  change ¬s ⊆ f ∧ (f ∈ K.faces ∨ f.Nonempty ∧ f ⊆ s ∪ t) ↔
    f ∈ K.faces ∧ ¬s ⊆ f ∨ f.Nonempty ∧ f ⊆ s ∪ t ∧ ¬s ⊆ f
  tauto

/-- A bistellar move of dimension three is a flip on five vertices. -/
theorem exists_flippable (h : K.IsBistellarMoveOfDim 3 L) :
    ∃ s t : Finset V, K.Flippable s t ∧ s.card + t.card = 5 ∧ L = K.flip s t := by
  obtain ⟨s, t, hs, ht, hst, htK, hl, hc, rfl⟩ := h
  refine ⟨s, t, ⟨hs, htK, ht, hst, fun g hg => ?_⟩, hc, (flip_eq_bistellarFlip K s t).symm⟩
  have h := Set.ext_iff.1 hl g
  exact ⟨fun h' => (h.1 ⟨hg, h'⟩).2, fun h' => (h.2 ⟨hg, h'⟩).2⟩

/-- A flip on five vertices is a bistellar move of dimension three. -/
theorem isBistellarMoveOfDim_flip (h : K.Flippable s t) (hc : s.card + t.card = 5) :
    K.IsBistellarMoveOfDim 3 (K.flip s t) :=
  ⟨s, t, h.mem, h.nonempty, h.disjoint, h.not_mem, Set.ext fun g => and_congr_right (h.link_iff g),
    hc, flip_eq_bistellarFlip K s t⟩

/-- In an ordering of a new tetrahedron one vertex can be replaced so that a removed tetrahedron
results. -/
theorem exists_exchange (h : K.Flippable s t) (hc : s.card + t.card = 5) {w : Fin 4 → V}
    (hw : Function.Injective w) (hL : Finset.univ.image w ∈ (K.flip s t).faces)
    (hK : Finset.univ.image w ∉ K.faces) :
    ∃ (v : Fin 4 → V) (i : Fin 4), Finset.univ.image v ∈ K.faces \ (K.flip s t).faces ∧
      ∀ j ≠ i, v j = w j := by
  obtain ⟨x, hx, him⟩ := h.exists_eq_erase_of_mem_flip hc hL hK (card_image_of_injective_ordering hw)
  obtain ⟨y, hy⟩ := h.nonempty
  obtain ⟨i, rfl⟩ : ∃ i, w i = y := mem_image_univ_iff.1 (him ▸ Finset.mem_erase.2
    ⟨(h.ne_of_mem hx hy).symm, Finset.mem_union_right _ hy⟩)
  refine ⟨Equiv.swap x (w i) ∘ w, i, ?_, fun j hj => Equiv.swap_apply_of_ne_of_ne ?_ (hw.ne hj)⟩
  · rw [h.image_swap_comp_of_erase_left hx hy him]
    exact ⟨h.erase_mem hy, fun h' => h'.1 fun z hz =>
      Finset.mem_erase.2 ⟨h.ne_of_mem hz hy, Finset.mem_union_left _ hz⟩⟩
  · rintro rfl
    exact (Finset.mem_erase.1 (him ▸ mem_image_univ_iff.2 ⟨j, rfl⟩)).1 rfl

/-- The tetrahedra that a flip does not remove keep their orientation. -/
theorem mem_flipOrientation_iff_of_common (hP : K.IsOrientation P) (hf : K.Flippable s t)
    (hc : s.card + t.card = 5) (v : Fin 4 → V) (hK : Finset.univ.image v ∈ K.faces)
    (hL : Finset.univ.image v ∈ (K.flip s t).faces) : v ∈ P ↔ v ∈ flipOrientation P s t := by
  rw [hP.mem_flipOrientation_iff_of_image_mem hf hc hK]
  exact ⟨fun h => ⟨h, hL.1⟩, fun h => h.1⟩

/-- A removed tetrahedron and a new one induce the same orientation on a common triangle. -/
theorem mem_flipOrientation_iff_of_exchange (hP : K.IsOrientation P) (hf : K.Flippable s t)
    (hc : s.card + t.card = 5) (v w : Fin 4 → V) (i : Fin 4)
    (hv : Finset.univ.image v ∈ K.faces \ (K.flip s t).faces)
    (hw : Finset.univ.image w ∈ (K.flip s t).faces \ K.faces) (hi : ∀ j ≠ i, v j = w j) :
    v ∈ P ↔ w ∈ flipOrientation P s t := by
  have hsv : s ⊆ Finset.univ.image v := by
    by_contra h'
    exact hv.2 ⟨h', Or.inl hv.1⟩
  by_cases hinj : Function.Injective w
  · obtain ⟨x, hx, him⟩ := hf.exists_eq_erase_of_mem_flip hc hw.1 hw.2
      (card_image_of_injective_ordering hinj)
    have hxw (j : Fin 4) : w j ≠ x := by
      rintro rfl
      exact (Finset.mem_erase.1 (him ▸ mem_image_univ_iff.2 ⟨j, rfl⟩)).1 rfl
    have hvi : v i = x := by
      obtain ⟨j, hj⟩ := mem_image_univ_iff.1 (hsv hx)
      by_contra hne
      exact hxw j (by rw [← hi j (by rintro rfl; exact hne hj), hj])
    have hwi : w i ∉ s := fun h' => by
      obtain ⟨j, hj⟩ := mem_image_univ_iff.1 (hsv h')
      by_cases hji : j = i
      · rw [hji, hvi] at hj
        exact hxw i hj.symm
      · rw [hi j hji] at hj
        exact hji (hinj hj)
    have hwt : w i ∈ t := (Finset.mem_union.1 (Finset.mem_erase.1
      (him ▸ mem_image_univ_iff.2 ⟨i, rfl⟩)).2).resolve_left hwi
    have hvw : Equiv.swap x (w i) ∘ w = v := by
      funext j
      by_cases hji : j = i
      · rw [hji, hvi]
        exact Equiv.swap_apply_right _ _
      · rw [hi j hji]
        exact Equiv.swap_apply_of_ne_of_ne (hxw j) (hinj.ne hji)
    rw [hP.mem_flipOrientation_iff_swap_comp_mem hf hc hinj hx hwt him, hvw]
  · -- an ordering with a repeated vertex is not positive
    refine iff_of_false (fun h' => hinj fun j k hjk => ?_) fun h' => hinj ((hP.flip hf hc).1 w h').1
    have key {j k : Fin 4} (hjk : w j = w k) (hne : j ≠ k) (hj : j = i) : False := by
      refine hw.2 ((K.isRelLowerSet_faces hv.1).2 (fun z hz => ?_) ⟨_, mem_image_univ_iff.2 ⟨0, rfl⟩⟩)
      obtain ⟨l, rfl⟩ := mem_image_univ_iff.1 hz
      by_cases hl : l = i
      · rw [hl, ← hj, hjk, ← hi k (by rintro rfl; exact hne hj)]
        exact mem_image_univ_iff.2 ⟨k, rfl⟩
      · rw [← hi l hl]
        exact mem_image_univ_iff.2 ⟨l, rfl⟩
    by_contra hne
    by_cases hj : j = i
    · exact key hjk hne hj
    · by_cases hk : k = i
      · exact key hjk.symm (Ne.symm hne) hk
      · exact hne ((hP.1 v h').1 (by rw [hi j hj, hi k hk, hjk]))

/-- The tetrahedron `0123` of the boundary of the 4-simplex with the vertices `0, …, 4` can be
subdivided at a new vertex `5`. -/
theorem flippable_boundary :
    ((skeleton (Fin 5) 3).map Fin.castSucc).Flippable {0, 1, 2, 3} {5} := by
  refine ⟨mem_faces_map_castSucc_skeleton.2 (by decide), fun h =>
    (mem_faces_map_castSucc_skeleton.1 h).2.2 (by decide), by decide, by decide,
    fun g hg => iff_of_false (fun h => ?_) fun h => ?_⟩
  · have h4 := (mem_faces_map_castSucc_skeleton.1 h.2).2.1
    rw [Finset.card_union_of_disjoint h.1, show ({0, 1, 2, 3} : Finset (Fin 6)).card = 4 from rfl]
      at h4
    have := hg.card_pos
    omega
  · rw [Finset.ssubset_singleton_iff] at h
    exact hg.ne_empty h

end Published.SimplicialComplex
