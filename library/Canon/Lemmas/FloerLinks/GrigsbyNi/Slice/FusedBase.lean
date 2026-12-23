/-
The fused grid before any block is absorbed or deleted.
-/
import Canon.Lemmas.Dowlin.DesignedBase
import Canon.Lemmas.Dowlin.TurnedAbsorb
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedFold

/-!
# The fused grid before any deletion

The lines of a block of the fused grid are the images of those of the designed grid, and with
every block evaluated at the choice given by flags the weights are the images of the marks of the
diagram with these flags, gathered.

## Main results

* `Grid.BraidGrid.blockDefect_fusedGrid`, `Grid.BraidGrid.halfWeight_fusedGrid_flags`,
  `Grid.BraidGrid.halfWeight_fusedGrid`.
-/

open Finset Function Dowlin

attribute [local instance] MvPolynomial.invertibleTwo

namespace Grid.BraidGrid

/-- A map of rational polynomial rings keeps one half. -/
theorem map_invOf_two {σ τ : Type} (f : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial τ ℚ) :
    f (⅟2) = ⅟2 := by
  refine (invOf_eq_right_inv ?_).symm
  rw [← map_ofNat f 2, ← map_mul, mul_invOf_self, map_one]

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
  (o : Equiv.Perm (Fin w.length))

/-- The gathering of the columns of the fused grid. -/
abbrev fusedCol : Fin (size w) → Fin (size w - n + 1) := colFold (Nat.succ_pos _) (n - 1)

/-- The gathering of the rows of the fused grid. -/
abbrev fusedRow : Fin (size w) → Fin (size w - n + 1) := rowFold (Nat.succ_pos _)

include hn hnm

/-- A column of a block lies alone over its image. -/
theorem fusedCol_exit_unique (t : Fin w.length) (e : Bool) (i : Fin (size w))
    (h : fusedCol w (n := n) i = fusedCol w (n := n) (colIdx w (.exit t e))) :
    i = colIdx w (.exit t e) := by
  refine eq_of_fuseIndex_eq_exit w hn hnm ?_
  rwa [fuseIndex_keptCol w hn hnm]

/-- A row of a block lies alone over its image. -/
theorem fusedRow_block_unique (t : Fin w.length) (u : Bool) (i : Fin (size w))
    (h : fusedRow w (n := n) i = fusedRow w (n := n) (rowIdx w (.block t u))) :
    i = rowIdx w (.block t u) := by
  refine eq_of_fuseIndex_eq_block w hn hnm ?_
  rwa [fuseIndex_keptRow w hn hnm]

/-- The points of the fused grid. -/
theorem point_fusedGrid (i : Fin w.length) :
    (fusedGrid w hn hnm o).point i =
      (fusedCol w (colE w (o i)), fusedRow w (rowN w (o i))) := by
  show fusedPoint w hn hnm (o i) = _
  rw [fusedPoint, fuseIndex_keptCol w hn hnm, fuseIndex_keptRow w hn hnm]

/-- The left column of a block is gathered onto the left column. -/
theorem predCircle_fusedCol (t : Fin w.length) :
    predCircle (fusedCol w (n := n) (colE w t)) = fusedCol w (colW w t) := by
  have h := predCircle_fusedPoint_fst w hn hnm t
  simp only [fusedPoint] at h
  rwa [fuseIndex_keptCol w hn hnm] at h

/-- The lower row of a block is gathered onto the lower row. -/
theorem predCircle_fusedRow (t : Fin w.length) :
    predCircle (fusedRow w (n := n) (rowN w t)) = fusedRow w (rowS w t) := by
  have h := predCircle_fusedPoint_snd w hn hnm t
  simp only [fusedPoint] at h
  rwa [fuseIndex_keptRow w hn hnm] at h

/-- The four lines of a block are the images of those of the designed grid. -/
theorem lines_fusedGrid (i : Fin w.length) :
    (fusedGrid w hn hnm o).upperRow i =
        cutHom w n ((blockGrid w ℚ (hn.trans_le hnm)).upperRow (o i)) ∧
      (fusedGrid w hn hnm o).lowerRow i =
        cutHom w n ((blockGrid w ℚ (hn.trans_le hnm)).lowerRow (o i)) ∧
      (fusedGrid w hn hnm o).leftCol i =
        cutHom w n ((blockGrid w ℚ (hn.trans_le hnm)).leftCol (o i)) ∧
      (fusedGrid w hn hnm o).rightCol i =
        cutHom w n ((blockGrid w ℚ (hn.trans_le hnm)).rightCol (o i)) := by
  have hw : (fusedGrid w hn hnm o).weight = _ := fusedWeight_eq_foldWeight w hn hnm
  have hp := point_fusedGrid w hn hnm o i
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [BlockGrid.upperRow, hp, hw]
    rw [prod_foldWeight_row (y := rowN w (o i)) _ (fusedRow_block_unique w hn hnm _ true), map_prod]
    rfl
  · simp only [BlockGrid.lowerRow, hp, hw, predCircle_fusedRow w hn hnm]
    rw [prod_foldWeight_row (y := rowS w (o i)) _ (fusedRow_block_unique w hn hnm _ false), map_prod]
    simp [blockGrid, blockPoint, predCircle_rowN, rowS]
  · simp only [BlockGrid.leftCol, hp, hw, predCircle_fusedCol w hn hnm]
    rw [prod_foldWeight_col (x := colW w (o i)) _ (fusedCol_exit_unique w hn hnm _ false), map_prod]
    simp [blockGrid, blockPoint, predCircle_colE, colW]
  · simp only [BlockGrid.rightCol, hp, hw]
    rw [prod_foldWeight_col (x := colE w (o i)) _ (fusedCol_exit_unique w hn hnm _ true), map_prod]
    rfl

/-- The pair of a block is the image of that of the designed grid. -/
theorem blockDefect_fusedGrid (i : Fin w.length) :
    (fusedGrid w hn hnm o).blockDefect i = cutHom w n (defectForm w (o i)) ∧
      (fusedGrid w hn hnm o).blockTotal i = cutHom w n (totalForm w (o i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := lines_fusedGrid w hn hnm o i
  rw [← blockDefect_blockGrid w (hn.trans_le hnm), ← blockTotal_blockGrid w (hn.trans_le hnm)]
  simp only [BlockGrid.blockDefect, BlockGrid.blockTotal, h1, h2, h3, h4, map_add, map_sub]
  exact ⟨trivial, trivial⟩

/-- The middle and the slopes are the images of those of the designed grid. -/
theorem mid_slope_fusedGrid (i : Fin w.length) :
    (fusedGrid w hn hnm o).mid i = cutHom w n ((blockGrid w ℚ (hn.trans_le hnm)).mid (o i)) ∧
      ∀ b, (fusedGrid w hn hnm o).slope i b =
        cutHom w n ((blockGrid w ℚ (hn.trans_le hnm)).slope (o i) b) := by
  obtain ⟨h1, h2, h3, h4⟩ := lines_fusedGrid w hn hnm o i
  constructor
  · simp only [BlockGrid.mid, h1, h2, h3, h4, map_add, map_mul, map_invOf_two]
  · rintro (_ | _) <;> simp only [BlockGrid.slope, h1, h2, h3, h4, map_add, map_sub]

/-- **Evaluated at the choice that puts the `X`s of the blocks as the flags `r` say** the fused
grid gathers the marks of the diagram with these flags. -/
theorem halfWeight_fusedGrid_flags (r : Fin w.length → Bool) :
    (fusedGrid w hn hnm o).halfWeight ((fun t => sgn w t ^^ r t) ∘ o) =
      foldWeight (fusedCol w) (fusedRow w) (cutHom w n ∘ (diagram w r).markWeight ℚ) := by
  rw [← weightAt_blockGrid w ℚ (hn.trans_le hnm) r]
  generalize hc : (fun t => sgn w t ^^ r t) = c
  simp only [funext_iff] at hc
  simp only [hc]
  set G := blockGrid w ℚ (hn.trans_le hnm)
  have hcomp : (cutHom w n : _ → _) ∘ G.weightAt (RingHom.id _) G.mid (c)
      (fun t => ⅟2 * G.slope t (!c t)) =
      G.weightAt (cutHom w n).toRingHom G.mid (c)
        (fun t => cutHom w n (⅟2 * G.slope t (!c t))) := by
    have h := G.map_weightAt (cutHom w n).toRingHom (RingHom.id _) G.mid (c)
      (fun t => ⅟2 * G.slope t (!c t))
    simpa [Function.comp_def] using h
  rw [hcomp, BlockGrid.halfWeight, BlockGrid.weightAt, BlockGrid.weightAt, foldWeight_mul,
    foldWeight_prod]
  congr 1
  · exact fusedWeight_eq_foldWeight w hn hnm
  · refine (Fintype.prod_equiv o _ _ fun i => ?_)
    obtain ⟨hμ, hs⟩ := mid_slope_fusedGrid w hn hnm o i
    rw [foldWeight_cornerWeight _ (by unfold size; omega)
      (fun x hx => by
        obtain ⟨e, rfl⟩ := (mem_pointCols_blockPoint w).1 hx
        exact fusedCol_exit_unique w hn hnm _ e)
      (fun y hy => by
        obtain ⟨u, rfl⟩ := (mem_pointRows_blockPoint w).1 hy
        exact fusedRow_block_unique w hn hnm _ u)
      (by
        show _ = fusedCol w (predCircle (colE w (o i)))
        rw [predCircle_colE]
        exact predCircle_fusedCol w hn hnm _)
      (by
        show _ = fusedRow w (predCircle (rowN w (o i)))
        rw [predCircle_rowN]
        exact predCircle_fusedRow w hn hnm _),
      point_fusedGrid]
    simp only [comp_apply, RingHom.id_apply, hμ, hs, map_mul, map_invOf_two]
    rfl

/-- **Evaluated at the oriented choice** the fused grid gathers the marks of the oriented
smoothing. -/
theorem halfWeight_fusedGrid :
    (fusedGrid w hn hnm o).halfWeight (orientedChoice w ∘ o) =
      foldWeight (fusedCol w) (fusedRow w)
        (cutHom w n ∘ (diagram w (oriented w)).markWeight ℚ) := by
  rw [← halfWeight_fusedGrid_flags w hn hnm o (oriented w)]
  congr 2
  funext t
  cases hs : sgn w t <;> simp [oriented, orientedChoice, hs]

end Grid.BraidGrid
