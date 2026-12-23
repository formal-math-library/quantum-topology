/-
Sheets decorated by Schur functions in nFoam•.
-/
import Canon.Lemmas.FoamCategories.PresentedCoarser
import Canon.Lemmas.FoamCategories.Bending.DigonPolynomials

/-!
# Sheets decorated by Schur functions

In `nFoam•` an `a`-facet carries the cohomology of the Grassmannian of `a`-planes in `n`-space: the
Schur functions with a part above `n - a` vanish on it. By the blister relation such a function is a
blister with at least `n` dots on its `1`-facet.

* `FurtherTheory.schurSheet_mem_bulletIdeal`: the vanishing.
-/

universe u

open PresentedBicategory

namespace FurtherTheory

open FoamCat

variable {k : Type u} [CommRing k]

/-- In `nFoam•` an `a`-facet, `a = b + 1`, decorated by the Schur function of a partition with a
part above `n - a` is zero. -/
theorem schurSheet_mem_bulletIdeal {n b : ℕ} (hb : b + 1 ≤ n) (L R : List ℕ)
    (α : Fin (b + 1) → ℕ) (hα : Antitone α) (hpart : n - (b + 1) < α 0) :
    facetDecor k L (b + 1) R (columnSchur k (b + 1) (colLengths α (α 0))) ∈
      ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
        (some (eraseZeros (L ++ [b + 1] ++ R))) [] [] := by
  let d : FoamCell k := pieceCell k (L ++ [b]) (.dot 1 0) R
  let q : FoamCell k := facetDecor k L b (1 :: R) (columnSchur k b (colLengths (Fin.tail α) (α 0)))
  have hv := wordAct_splitWord (n := n) L b 1 R
  have hd : d ∈ foamCells k n (some (eraseZeros (L ++ [b, 1] ++ R))) [] [] := by
    simpa [d] using pieceCell_dot_mem (k := k) (n := n) (L ++ [b]) 1 0 R
  have hq : q ∈ foamCells k n (some (eraseZeros (L ++ [b, 1] ++ R))) [] [] := by
    simpa [q] using facetDecor_mem (k := k) (n := n) L b (1 :: R) _
  have hcup := pieceCell_cup_mem (k := k) L b 1 R hb
  have hcap := pieceCell_cap_mem (k := k) L b 1 R hb
  -- `n` dots in front of the blister vanish
  have hn : d ^ n ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
      (some (eraseZeros (L ++ [b, 1] ++ R))) [] [] :=
    mem_ideal_of_mem (.inr ⟨L ++ [b], R, by simp, rfl, rfl, rfl⟩) (pow_mem_cells hd _)
  have hdots : d ^ (b + α 0) * q ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (bulletFoamRel k n) (some (eraseZeros (L ++ [b, 1] ++ R))) [] [] := by
    rw [← Nat.add_sub_of_le (show n ≤ b + α 0 by omega), pow_add, mul_assoc]
    exact mul_mem_ideal_of_mem_cells hn (mul_mem_cells (pow_mem_cells hd _) hq)
  rw [← hv] at hdots
  have hdigon := whisk_mem_ideal (mergeWord L b 1) (splitWord L b 1) hdots
  simp only [List.append_nil] at hdigon
  have hblister := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hcup hdigon) hcap
  have hrel : FoamEq k n (some (eraseZeros (L ++ [b + 1] ++ R))) [] []
      (facetDecor k L (b + 1) R (columnSchur k (b + 1) (colLengths α (α 0))))
      (pieceCell k L (.cup b 1) R *
        whisk k (mergeWord L b 1) (splitWord L b 1) (d ^ (b + α 0) * q) *
        pieceCell k L (.cap b 1) R) := by
    refine FoamEq.of_rel_sub ?_ (facetDecor_mem L (b + 1) R _)
      (mul_mem_cells (mul_mem_cells hcup (whisk_mem _ _
        (mul_mem_cells (pow_mem_cells hd _) hq) hv (by simp) (by simp))) hcap)
    refine .inl (.inl (.inr (.inl (.inr (.inl ⟨L, b, R, α, hα, rfl, rfl, rfl, ?_⟩)))))
    simp [d, q, placed, facetDecor_X_pow]
  have hrel' : _ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
      (some (eraseZeros (L ++ [b + 1] ++ R))) [] [] :=
    ideal_le_of_rel_subset (R' := bulletFoamRel k n) (fun _ _ _ => Set.subset_union_left) _ _ _
      hrel
  have h := add_mem hrel' hblister
  rwa [sub_add_cancel] at h

end FurtherTheory
