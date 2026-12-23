/-
The operators of cell weights on the collapsed homology after a birth.
-/
import Canon.Lemmas.Grid.Torsion.ArcOp
import Canon.Lemmas.Grid.Torsion.MergedBlockWeight

/-!
# Cell weights after a birth

Let `G'` carry a small unknot over the blocked square of the merged block `H` of `G`, and let
`b₁`, `b₂` be the maps of collapsed homology induced by the two inclusions of the complex of `G`.
The operator of an old cell commutes with both maps, and that of one further cell, between the
unknot and the component next to it, carries the first copy to the second and kills the second.

## Main definitions

* `Grid.Diagram.birthCell`: the image of an old cell.
* `Grid.Diagram.birthSquare`: the further cell.

## Main results

* `Grid.Diagram.IsSplitBlock.cellMap_birthCell_comp`: the old cells.
* `Grid.Diagram.IsSplitBlock.cellMap_birthSquare_comp`: the further cell.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {n l l' : ℕ}

/-- The image of an old cell after a birth. -/
def birthCell (G : Diagram n) (c : Fin n) (q : Fin n × Fin n) : Fin (n + 2) × Fin (n + 2) :=
  (c.succ.succ.succAbove (G.blockCell c q).1,
    (G.X c).castSucc.succ.succAbove (G.blockCell c q).2)

/-- The cell in the column of the component next to the unknot and the row of the unknot. -/
def birthSquare (G : Diagram n) (c : Fin n) : Fin (n + 2) × Fin (n + 2) :=
  (c.castSucc.castSucc, (G.X c).castSucc.castSucc)

namespace IsSplitBlock

variable {G : Diagram n} {H : Diagram (n + 1)} {c : Fin n} {G' : Diagram (n + 2)}
  (h : IsSplitBlock H (G.blockMarks c) G' c.succ (G.X c).castSucc)
  (hO : H.O = insertPoint c.succ (G.X c).castSucc G.O) {m : Fin (l + 1) → Fin n}
  {m' : Fin (l' + 1) → Fin (n + 2)}
  (hm : ∀ t, c.succ.castSucc.succAbove (c.succ.succAbove (m t)) ∈ Set.range m')
  {b₁ b₂ : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m'}
  (hb₁ : IsInduced G m G' m'
    (stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc ∘ₗ G.blockFst H c) b₁)
  (hb₂ : IsInduced G m G' m'
    (stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc ∘ₗ G.blockSnd H c) b₂)

/-- The inclusion carries the count without marks to the differential. -/
theorem countOp_stabEmbed_blockPart (h : IsSplitBlock H (G.blockMarks c) G' c.succ (G.X c).castSucc)
    (u : Gens (n + 1)) :
    G'.countOp (ZMod 2) ∅ 0 (stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc u) =
      stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc (G.blockPart H c 0 u) := by
  rw [h.countOp_stabEmbed, blockPart, blockOp, blockOp, ← markedOp_add_markedOp]

include h hm in
/-- A homotopy on the merged block gives one after the inclusion. -/
theorem eq_of_blockHomotopy {φ ψ : Gens n →ₗ[ZMod 2] Gens (n + 2)}
    {F F' : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m'}
    (hF : IsInduced G m G' m' φ F) (hF' : IsInduced G m G' m' ψ F')
    (L : Gens n →ₗ[ZMod 2] Gens (n + 1))
    (hL : ∀ i z, L (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ (c.succ.succAbove i) (L z))
    (he : ∀ u, φ u + ψ u = stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc
      (G.blockPart H c 0 (L u) + L (G.countOp (ZMod 2) ∅ 0 u))) : F = F' := by
  refine hF.eq_of_homotopic hF'
    (H := stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc ∘ₗ L)
    (collapseRel_le_comap_of_exists _ fun t => ?_) fun u => ?_
  · obtain ⟨a, ha⟩ := hm t
    exact ⟨a, fun z => by rw [ha, LinearMap.comp_apply, LinearMap.comp_apply, hL, stabEmbed_mulVar]⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, h.countOp_stabEmbed_blockPart, ← map_add,
      add_comm (L _), ← he, ZModModule.sub_eq_add, ZModModule.sub_eq_add, ZModModule.add_self]
    exact zero_mem _

include h hO hm hb₁ hb₂ in
/-- **The old cells commute with the two copies.** -/
theorem cellMap_birthCell_comp (q : Fin n × Fin n) :
    G'.cellMap m' (Pi.single (G.birthCell c q) 1) ∘ₗ b₁ =
        b₁ ∘ₗ G.cellMap m (Pi.single q 1) ∧
      G'.cellMap m' (Pi.single (G.birthCell c q) 1) ∘ₗ b₂ =
        b₂ ∘ₗ G.cellMap m (Pi.single q 1) := by
  obtain ⟨L₁, L₂, hL₁, hL₂, h₁, h₂⟩ := G.exists_blockWeight_homotopy c hO q
  have hs := h.cellOp_single_stabEmbed (c.castSucc, (G.X c).castSucc) (G.blockCell c q)
  refine ⟨h.eq_of_blockHomotopy hm ((isInduced_cellMap _).comp hb₁)
      (hb₁.comp (isInduced_cellMap _)) L₁ hL₁ fun u => ?_,
    h.eq_of_blockHomotopy hm ((isInduced_cellMap _).comp hb₂)
      (hb₂.comp (isInduced_cellMap _)) L₂ hL₂ fun u => ?_⟩
  · rw [← h₁]
    simp only [LinearMap.comp_apply, map_add, birthCell, hs]
    rfl
  · rw [← h₂]
    simp only [LinearMap.comp_apply, map_add, birthCell, hs]
    rfl

include h hO hm hb₁ hb₂ in
/-- **The further cell carries the first copy to the second and kills the second.** -/
theorem cellMap_birthSquare_comp :
    G'.cellMap m' (Pi.single (G.birthSquare c) 1) ∘ₗ b₁ = b₂ ∧
      G'.cellMap m' (Pi.single (G.birthSquare c) 1) ∘ₗ b₂ = 0 := by
  obtain ⟨L, hL, hC⟩ := G.exists_blockOp_one_blockFst_homotopy (H := H) (c := c) hO
  have hcell : G.birthSquare c =
      (c.succ.succ.succAbove c.castSucc, (G.X c).castSucc.succ.succAbove (G.X c).castSucc) := by
    refine Prod.ext ?_ ?_
    · exact (Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])).symm
    · exact (Fin.succAbove_succ_self _).symm
  have hs := h.cellOp_single_stabEmbed (c.castSucc, (G.X c).castSucc)
    (c.castSucc, (G.X c).castSucc)
  refine ⟨h.eq_of_blockHomotopy hm ((isInduced_cellMap _).comp hb₁) hb₂ L hL fun u => ?_,
    h.eq_of_blockHomotopy hm ((isInduced_cellMap _).comp hb₂) isInduced_zero 0
      (fun i z => by simp) fun u => ?_⟩
  · rw [← hC, ← G.blockWeight_square H c]
    simp only [LinearMap.comp_apply, map_add, hcell, hs]
    rfl
  · simp only [LinearMap.comp_apply, hcell, hs, LinearMap.zero_apply, map_zero, add_zero]
    rw [show H.markedCellOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ
        (Pi.single (c.castSucc, (G.X c).castSucc) 1) (0, 0) +
        H.markedCellOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ
          (Pi.single (c.castSucc, (G.X c).castSucc) 1) (0, 1) = G.blockOp H c (0, 1) from
      G.blockWeight_square H c, G.blockOp_one_blockSnd, map_zero]

end IsSplitBlock

end Diagram

end Grid
