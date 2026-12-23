import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.LayerHomeomorph
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.ListComplex

/-!
# The space of a list of simplices

The official space `Manifold3.tetrahedraSpace c` of a number `n` and a list of sets of labels is the
union of the closed faces of the standard simplex that the sets span. Two proofs use the same
polyhedron in another form: `NormalSurfaces.Haken.supportedWeights A` for a finite set `A` of sets
of labels, and the geometric complex `NormalSurfaces.Conjugacy.listComplex c`.

## Main results

* `Published2.Links.NormalSurface.supportedWeights_eq_tetrahedraSpace`
* `Published2.Links.NormalSurface.tetrahedraSpace_eq_supportedWeights`
* `Published2.Links.NormalSurface.mem_faces_listComplex_iff_closedFace_subset`
-/

open AbstractSimplicialComplex Manifold3 NormalSurfaces

namespace Published2.Links.NormalSurface

/-- **The weights supported on one of some sets of labels** form the official space of every list
that names these sets. -/
theorem supportedWeights_eq_tetrahedraSpace {n : ℕ} {A : Finset (Finset (Fin (n + 1)))}
    {L : List (List ℕ)}
    (hL : ∀ s, s ∈ A ↔ ∃ l ∈ L, s = Finset.univ.filter fun v : Fin (n + 1) => (v : ℕ) ∈ l) :
    Haken.supportedWeights A = tetrahedraSpace (n, L) := by
  ext w
  simp only [Haken.supportedWeights, tetrahedraSpace, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hw, t, ht, hs⟩
    obtain ⟨l, hl, rfl⟩ := (hL t).1 ht
    exact ⟨l, hl, hw, fun i hi => not_imp_comm.1 (hs i) hi⟩
  · rintro ⟨l, hl, hw, hs⟩
    exact ⟨hw, _, (hL _).2 ⟨l, hl, rfl⟩, fun i hi => not_imp_comm.1 (hs i) hi⟩

/-- Every finite set of sets of labels is named by a list, so the weights supported on one of its
members always form an official space. -/
theorem exists_supportedWeights_eq_tetrahedraSpace {n : ℕ} (A : Finset (Finset (Fin (n + 1)))) :
    ∃ L, Haken.supportedWeights A = tetrahedraSpace (n, L) := by
  classical
  have hs : ∀ s : Finset (Fin (n + 1)),
      s = Finset.univ.filter fun v : Fin (n + 1) => (v : ℕ) ∈ s.toList.map Fin.val := fun s => by
    ext v
    simp [Fin.val_inj]
  refine ⟨A.toList.map fun s => s.toList.map Fin.val,
    supportedWeights_eq_tetrahedraSpace fun s => ?_⟩
  constructor
  · exact fun h => ⟨_, List.mem_map_of_mem (Finset.mem_toList.2 h), hs s⟩
  · rintro ⟨_, hl, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
    exact hs t ▸ Finset.mem_toList.1 ht

/-- Without labels there are no weights. -/
theorem supportedWeights_fin_zero (A : Finset (Finset (Fin 0))) :
    Haken.supportedWeights A = ∅ :=
  Set.eq_empty_of_forall_notMem fun w hw => by simpa using hw.1.2

open scoped Classical in
/-- **The official space of a list** consists of the weights supported on one of its members. -/
theorem tetrahedraSpace_eq_supportedWeights (c : ℕ × List (List ℕ)) :
    tetrahedraSpace c = Haken.supportedWeights
      (c.2.map fun l => Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ l).toFinset :=
  (supportedWeights_eq_tetrahedraSpace fun s => by simp [eq_comm]).symm

/-- **The geometric complex of a list** has the official space of the list as its polyhedron, and
its simplices are the nonempty sets of unit vectors whose closed face lies in that space. So for
every list the complex and the space determine each other. -/
theorem mem_faces_listComplex_iff_closedFace_subset (c : ℕ × List (List ℕ)) :
    (Conjugacy.listComplex c).space = tetrahedraSpace c ∧
      ∀ f, f ∈ (Conjugacy.listComplex c).faces ↔ ∃ s : Finset (Fin (c.1 + 1)),
        s.Nonempty ∧ s.map Canon.unitVertex = f ∧ closedFace s ⊆ tetrahedraSpace c := by
  refine ⟨Conjugacy.space_listComplex c, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨s, rfl⟩ := Conjugacy.exists_map_eq_of_mem_faces c hf
    obtain ⟨hs, l, hl, hsl⟩ := (Conjugacy.mem_faces_listComplex c).1 hf
    exact ⟨s, hs, rfl, fun w hw => Set.mem_iUnion₂.2 ⟨l, hl, hw.1, fun i hi => hw.2 i fun his =>
      hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hsl i his⟩)⟩⟩
  · rintro ⟨s, hs, rfl, hsub⟩
    have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
    have hw : (fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∈ closedFace s :=
      ⟨⟨fun i => by dsimp only; split_ifs <;> positivity, by simp [hc.ne']⟩, fun i hi => if_neg hi⟩
    obtain ⟨l, hl, -, h0⟩ := Set.mem_iUnion₂.1 (hsub hw)
    refine (Conjugacy.mem_faces_listComplex c).2 ⟨hs, l, hl, fun i hi => ?_⟩
    by_contra hil
    exact (inv_pos.2 hc).ne'
      ((if_pos hi).symm.trans (h0 i fun h => hil (Finset.mem_filter.1 h).2))

end Published2.Links.NormalSurface
