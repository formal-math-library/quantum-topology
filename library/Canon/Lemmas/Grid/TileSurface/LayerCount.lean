/-
Lemmas only: the signed count of the top states of tiles is, up to sign, a bordered determinant,
so a nonzero determinant obstructs exactness.
-/
import Canon.Lemmas.Grid.StateSumDet
import Canon.Lemmas.Grid.TileSurface.BorderedTiles
import Canon.Lemmas.Grid.TileSurface.Layer

/-!
# The Maslov count of the top states

The Maslov parity of a state is the sign of its permutation up to a constant
(`Grid.Diagram.negOnePow_maslov`), so the Euler characteristic of the top states of crossing
tiles is, up to sign, their bordered determinant.  If this is not zero, the complex of a closed
set of such states is not exact in some degree (`Grid.Diagram.exists_not_isExactAt_of_det_ne_zero`).
For several layers the family `T` consists of all their tiles.
-/

open Finset

namespace Grid

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → RectB n} {σ : ι → ℤˣ}

namespace Diagram

open Classical in
/-- **The Euler characteristic of the top states.**  It is a sign times the bordered determinant
of the tiles. -/
theorem sum_negOnePow_topStates_eq_det (G : Diagram n)
    (hfree : ∀ t t' p, IsTileCorner (T t') p → ¬ InTileBlock (T t) p)
    (hcross : ∀ a b x, a ≠ b → x ∈ tileU (T a) ×ˢ tileV (T a) → x ∈ tileU (T b) ×ˢ tileV (T b) →
      tileU (T a) ≠ tileU (T b) ∧ tileV (T a) ≠ tileV (T b)) :
    ∃ ε : ℤˣ, ∑ x ∈ univ.filter (fun x => x ∈ topStates T σ Set.univ),
      ((G.maslov x).negOnePow : ℤ) =
      (ε : ℤ) * (TileDet.bordered (fun t => tileU (T t)) (fun t => tileV (T t)) (TileCrosses T)
        univ (univ.filter fun t => σ t = 1)).det := by
  refine ⟨(-1) ^ (n + 1) * Equiv.Perm.sign G.O * (-1) ^ #(univ.filter fun t => σ t = 1), ?_⟩
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, mul_assoc,
    ← sum_sign_tiles_eq_det hfree hcross, mul_sum]
  refine sum_congr (Finset.ext fun x => by simp [topStates]) fun x _ => ?_
  rw [G.negOnePow_maslov, Units.val_mul]

open Classical in
/-- **A nonzero determinant obstructs exactness.** -/
theorem exists_not_isExactAt_of_det_ne_zero {G : Diagram n} {k : Type*} [CommRing k] [IsDomain k]
    {S : EmptyRectB n → ℤˣ} {Q : Set (Fin n × Fin n)} (hQ : G.ContainsMarks Q)
    (hS : IsSignFunction k S) (hC : IsClosedUnder Q (topStates T σ Set.univ))
    (hfree : ∀ t t' p, IsTileCorner (T t') p → ¬ InTileBlock (T t) p)
    (hcross : ∀ a b x, a ≠ b → x ∈ tileU (T a) ×ˢ tileV (T a) → x ∈ tileU (T b) ×ˢ tileV (T b) →
      tileU (T a) ≠ tileU (T b) ∧ tileV (T a) ≠ tileV (T b))
    (hdet : (TileDet.bordered (fun t => tileU (T t)) (fun t => tileV (T t)) (TileCrosses T)
      univ (univ.filter fun t => σ t = 1)).det ≠ 0) :
    ∃ d, ¬ G.IsExactAt k S Q (topStates T σ Set.univ) d := by
  by_contra hex
  obtain ⟨ε, hε⟩ := sum_negOnePow_topStates_eq_det (σ := σ) G hfree hcross
  rw [sum_negOnePow_eq_zero_of_isExactAt hQ hS hC fun d => by_contra fun h => hex ⟨d, h⟩] at hε
  exact mul_ne_zero ε.ne_zero hdet hε.symm

end Diagram

end Grid
