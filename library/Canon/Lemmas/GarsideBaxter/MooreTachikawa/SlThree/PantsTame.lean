/-
The trinion of SL₃ is tame.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Tame
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CapMoment
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellPantsTame
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.IrregularPoint
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.OriginTame
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Pants

/-!
# Tameness of the trinion of `SL₃`

The comoments of the trinion give all coordinates of the moments, these being traceless, and every
point is moved by the symmetries to one with a regular moment, a root vector as moment, a point of
the cell with eigen first rows, or the origin.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.comoment_dualVector`: the coordinates of the moments.
* `GarsideBaxter.MooreTachikawa.SlThree.isTame_pants`: the trinion is tame.
-/

noncomputable section

open Matrix
open SlThree (mat)

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The comoment of a dual vector is the coordinate of the moment. -/
theorem comoment_dualVector (r i j : Fin 3) :
    (pants.action r).comoment (dualVector i j) = coord (.moment r i j) := by
  have htr : ∑ k, coord (.moment r k k) = 0 :=
    (relations_ofCoord (AlgHom.id ℂ PantsFunctions)).1.trace_moment r
  rw [pants_comoment]
  rcases eq_or_ne i j with rfl | hij
  · simp [mat_dualVector, single_apply, one_apply, sub_smul, Finset.sum_sub_distrib, ite_and,
      ← Finset.smul_sum, htr]
    rfl
  · simp [mat_dualVector, single_apply, ite_and, hij]
    rfl

/-- **The trinion is tame.** -/
theorem isTame_pants : IsTame pants := fun χ v hv hcom f hf ↦
  isTamePoint_of_leaves pantsPoisson_coord
    (fun _ ht hu _ hv' hμ _ hf' ↦ eq_zero_of_cell pantsPoisson_coord hv' hμ ht hu hf')
    (fun _ h _ hv' hμ _ hf' ↦ eq_zero_of_origin h hv' hμ hf') χ v hv
    (fun l i j ↦ (congrArg v (comoment_dualVector l i j)).symm.trans (hcom l (dualVector i j))) f
    fun χ' h ↦ hf χ' fun r ξ ↦ by
      have hsum : ∀ ψ : PantsFunctions →ₐ[ℂ] ℂ,
          ψ (∑ i, ∑ j, mat ξ j i • coord (.moment r i j)) =
            ∑ i, ∑ j, mat ξ j i * ψ (coord (.moment r i j)) := fun ψ ↦ by simp
      exact ((congrArg χ' (pants_comoment r ξ)).trans (hsum χ')).trans
        ((Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [h]).trans
          ((congrArg χ (pants_comoment r ξ)).trans (hsum χ)).symm)

end GarsideBaxter.MooreTachikawa.SlThree
