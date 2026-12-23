import Canon.Lemmas.FoamCategories.KRSS.BlockOne
import Canon.Lemmas.Soergel.Yified.ReducedFinite

/-!
# The trefoil in the colour one

For the word `σ ^ 3` on two strands, whose closure is the right-handed trefoil, the coloured
homology in the colour one has three classes, in the tridegrees `(-3, 0, 3)`, `(1, 0, 1)` and
`(-3, 1, 1)`; they are the degrees `a² q⁻²`, `a² q² t²` and `a⁴ t³` of reduced homology.

## Main results

* `FoamCat.finrank_reducedBlockHomology_trefoil`: the three classes.
-/

noncomputable section

namespace FoamCat

open Soergel KnotsQuivers

/-- The coloured homology of the right-handed trefoil in the colour one is finite-dimensional,
with one class in each of three tridegrees and none elsewhere. -/
theorem finrank_reducedBlockHomology_trefoil {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) (a' j b : ℤ) :
    Module.Finite ℚ (ReducedBlockHomology (colouredComplex K 1
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) 1 a' j b) ∧
      Module.finrank ℚ (ReducedBlockHomology (colouredComplex K 1
          (List.replicate 3 ((0 : Fin (2 - 1)), true))) 1 a' j b) =
        if (a', j, b) = (-3, 0, 3) ∨ (a', j, b) = (1, 0, 1) ∨ (a', j, b) = (-3, 1, 1) then 1
        else 0 := by
  set w : List (Fin (2 - 1) × Bool) := List.replicate 3 (0, true)
  have he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum 2 (Braid.BraidGroup.mk 2 (FreeGroup.mk w))) = 3 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]
    rfl
  obtain ⟨e⟩ := nonempty_colouredOne_equiv_reducedPiece hK (Nat.two_pos) w he
    (a := 2 * j + 2) (q := a' + 2 * j + 1) (t := j - b + 3) (a' := a') (j := j) (b := b)
    (by push_cast; ring) (by push_cast; ring) rfl
  have hσ : ∀ i, (Braid.BraidGroup.toPerm 2
      (Braid.BraidGroup.mk 2 (FreeGroup.mk w)))⁻¹.SameCycle 0 i := fun i => by
    rw [Equiv.Perm.sameCycle_inv]
    fin_cases i
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, rfl⟩
  have := moduleFinite_reducedHomology ℚ 2 w ⟨0, Nat.two_pos⟩ hσ
  have : Module.Finite ℚ ↥(reducedPiece ℚ 2 w ⟨0, Nat.two_pos⟩ (2 * j + 2) (a' + 2 * j + 1)
      (j - b + 3)) := FiniteDimensional.finiteDimensional_submodule _
  refine ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans
    ((finrank_reducedPiece_trefoil ℚ _ _ _).trans (if_congr ?_ rfl rfl))⟩
  simp only [Prod.mk.injEq]
  omega

end FoamCat
