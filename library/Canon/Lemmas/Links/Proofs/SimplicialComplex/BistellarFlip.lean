import Canon.Lemmas.Links.SimplicialComplex.OrientedFlip

/-!
# Bistellar flips

A bistellar flip of an abstract simplicial complex replaces the join of a simplex `s` with the
boundary of a simplex `t` by the join of the boundary of `s` with `t`.  The notions
`PreAbstractSimplicialComplex.Flippable` (the conditions on `s` and `t`) and
`PreAbstractSimplicialComplex.flip` (the new complex) are those of the bistellar move
`PreAbstractSimplicialComplex.IsBistellarMoveOfDim`.

## Main results

* `Published.Links.BistellarFlip.flippable_iff`,
  `Published.Links.BistellarFlip.flippable_iff_isBistellarPair`: the conditions `Flippable` on `s`
  and `t` are the conditions of a bistellar move.
* `Published.Links.BistellarFlip.isBistellarMoveOfDim_iff`: one complex arises from another by a
  bistellar move of dimension `n` exactly when it is the flip along flippable simplices with
  `n + 2` vertices in all.
-/

namespace Published.Links.BistellarFlip

open PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V] {K L : PreAbstractSimplicialComplex V} {s t : Finset V}

/-- The conditions `PreAbstractSimplicialComplex.Flippable` on a pair of simplices are the
conditions of the bistellar move `PreAbstractSimplicialComplex.IsBistellarMoveOfDim`: `s` is a face,
`t` is nonempty, disjoint from `s` and not a face, and the link of `s` is the boundary of `t`. -/
theorem flippable_iff :
    K.Flippable s t ↔ s ∈ K.faces ∧ t.Nonempty ∧ Disjoint s t ∧ t ∉ K.faces ∧
      (K.link s).faces = {g : Finset V | g.Nonempty ∧ g ⊂ t} := by
  refine ⟨fun h => ⟨h.mem, h.nonempty, h.disjoint, h.not_mem, Set.ext fun g => ?_⟩,
    fun ⟨hs, ht, hst, hK, hl⟩ => ⟨hs, hK, ht, hst, fun g hg => ?_⟩⟩
  · exact and_congr_right (h.link_iff g)
  · have h := Set.ext_iff.1 hl g
    exact ⟨fun h' => (h.1 ⟨hg, h'⟩).2, fun h' => (h.2 ⟨hg, h'⟩).2⟩

/-- The conditions `PreAbstractSimplicialComplex.Flippable` are the conditions
`PreAbstractSimplicialComplex.IsBistellarPair`. -/
theorem flippable_iff_isBistellarPair : K.Flippable s t ↔ K.IsBistellarPair s t := by
  refine ⟨fun h => ⟨h.mem, h.nonempty, h.disjoint, h.not_mem, fun g hg hd => ?_⟩,
    fun ⟨hs, ht, hst, hK, hl⟩ => ⟨hs, hK, ht, hst, fun g hg => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · rw [← h.link_iff g hg, Finset.union_comm]
    exact (and_iff_right hd.symm).symm
  · exact (hl g hg h.1.symm).1 (Finset.union_comm s g ▸ h.2)
  · have hd : Disjoint s g := Finset.disjoint_of_subset_right h.1 hst
    exact ⟨hd.symm, Finset.union_comm s g ▸ (hl g hg hd).2 h⟩

/-- **Bistellar moves are flips.** A complex `L` arises from `K` by a bistellar move
`PreAbstractSimplicialComplex.IsBistellarMoveOfDim` of dimension `n` exactly when `L` is the flip
`PreAbstractSimplicialComplex.flip` of `K` along simplices `s` and `t` that satisfy
`PreAbstractSimplicialComplex.Flippable` and have `n + 2` vertices in all. -/
theorem isBistellarMoveOfDim_iff {n : ℕ} :
    IsBistellarMoveOfDim n K L ↔
      ∃ s t : Finset V, K.Flippable s t ∧ s.card + t.card = n + 2 ∧ L = K.flip s t := by
  simp only [IsBistellarMoveOfDim, flippable_iff, SimplicialComplex.flip_eq_bistellarFlip,
    and_assoc]

end Published.Links.BistellarFlip
