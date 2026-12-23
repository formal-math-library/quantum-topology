/-
One of the two swaps along a part of the double sum does not lower the Euler characteristic.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Surfaces

/-!
# The Euler characteristic after a swap

A part of the double sum of two fibres consists of pieces of both.  Exchanging it in one fibre
changes the Euler characteristic by the difference of the weights of these pieces, and exchanging
it in the other one by the opposite.  So one of the two swaps does not lower it.

## Main results

* `FurtherTheorems.ZeroSurgery.isPart_symm`
* `FurtherTheorems.ZeroSurgery.exists_hasEulerChar_le_swap`
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open Circle (phase CrossingFlows)
open Canon Manifold3.JunkSwap

namespace FurtherTheorems.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {f g : C(M, Circle)} {r w δ δ' : ℝ} {D : CrossingFlows f g r} {T : Set M}

/-- A part of the double sum is one for the maps in the opposite order, with any shift. -/
theorem isPart_symm (h : IsPart D T w δ) (hδ' : |δ'| = w / 2) : IsPart D.symm T w δ' where
  pos := h.pos
  lt := h.lt
  abs_shift := hδ'
  subset := by
    rw [show doubleSum w g f = doubleSum w f g by simp only [doubleSum, sumMap_comm]]
    exact h.subset
  isClopen := h.isClopen_symm

/-- The pieces of the second fibre in the swapped one are those off the part. -/
private theorem sidePiece_swap (h : IsPart D T w δ) :
    sidePiece D {x | swapMap D T w δ x = 1} = cutSheet f g \ sidePiece D T := by
  ext x
  refine and_congr_right fun hx => ?_
  obtain ⟨h1, h2, h3⟩ := side_far D hx.1 fun h0 => hx.2 (Circle.phase_eq_zero_iff.1 h0)
  refine (h.swapMap_eq_one_iff_level h1 ?_).trans ?_
  · linarith [abs_sub_abs_le_abs_sub (phase f (D.side x)) δ, h.abs_shift, h.lt, h.pos]
  · rw [sideLabel_eq_false_iff, h3]
    exact ⟨fun h h' => h h'.2, fun h h' => h ⟨hx, h'⟩⟩

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The swap changes twice the Euler characteristic by the difference of the weights of the pieces
of the two fibres in the part. -/
private theorem exists_hasEulerChar_swap (h : IsPart D T w δ) (hfg : Circle.IsTransversePair f g)
    (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ a b m n, HasEulerChar ↥(g ⁻¹' {1}) a ∧ HasEulerChar ↥{x | swapMap D T w δ x = 1} b ∧
      HasPieceWeight D (sidePiece D T) m ∧ HasPieceWeight D.symm (sidePiece D.symm T) n ∧
      2 * b = 2 * a - m + n := by
  obtain ⟨b, k, n, hb, hk, hn, hbe⟩ := h.exists_weights_swap hfg o Subset.rfl
    (by rw [Subtype.coe_preimage_self]; exact isClopen_univ)
  obtain ⟨a, l, ha, hl, hae⟩ := exists_weights_level D hfg o Subset.rfl
    (by rw [Subtype.coe_preimage_self]; exact isClopen_univ)
  have hX : IsSheetPiece f g (sidePiece D T) := h.isSheeted_part.fst.isSheetPiece_sidePiece
  obtain ⟨m, hm⟩ := hX.exists_hasPieceWeight hfg D o
  rw [h.sidePiece_symm_swap] at hn
  rw [sidePiece_swap h] at hk
  have hcut : sidePiece D (g ⁻¹' {1}) = cutSheet f g := Set.ext fun x => and_iff_left_of_imp
    fun hx => (side_far D hx.1 fun h0 => hx.2 (Circle.phase_eq_zero_iff.1 h0)).1
  rw [hcut] at hl
  have := hl.unique (hm.add (isSheetPiece_cutSheet f g) hX hX.subset hk)
  exact ⟨a, b, m, n, ha, hb, hm, hn, by linarith⟩

/-- **One of the two swaps along a part of the double sum** does not lower the Euler
characteristic. -/
theorem exists_hasEulerChar_le_swap (h : IsPart D T w δ) (hδ' : |δ'| = w / 2)
    (hfg : Circle.IsTransversePair f g) (o : Manifold.Orientation (𝓡∂ 3) M) :
    (∃ a b, HasEulerChar ↥(g ⁻¹' {1}) a ∧ HasEulerChar ↥{x | swapMap D T w δ x = 1} b ∧ a ≤ b) ∨
      ∃ a b, HasEulerChar ↥(f ⁻¹' {1}) a ∧ HasEulerChar ↥{x | swapMap D.symm T w δ' x = 1} b ∧
        a ≤ b := by
  obtain ⟨a, b, m, n, ha, hb, hm, hn, h1⟩ := exists_hasEulerChar_swap h hfg o
  obtain ⟨a', b', n', m', ha', hb', hn', hm', h2⟩ :=
    exists_hasEulerChar_swap (isPart_symm h hδ') hfg.symm o
  have e1 := hm.unique hm'
  have e2 := hn.unique hn'
  rcases le_total m n with hle | hle
  · exact Or.inl ⟨a, b, ha, hb, by linarith⟩
  · exact Or.inr ⟨a', b', ha', hb', by linarith⟩

end FurtherTheorems.ZeroSurgery

end
