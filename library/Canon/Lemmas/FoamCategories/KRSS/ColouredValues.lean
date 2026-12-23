import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Lemmas.FoamCategories.KRSS.ColouredFinite
import Canon.Lemmas.FoamCategories.KRSS.Trefoil

/-!
# The Poincaré polynomial of the trefoil in the colour one

In the colour one the word `σ ^ 3` on two strands gives `a⁻² q² t⁻² + a⁻² q⁻² + a⁻⁴ t⁻³`.

## Main results

* `FoamCat.finsum_colouredMonomial_trefoil`.
* `FoamCat.exists_superpolynomial_rightTrefoil`: the value for the right-handed trefoil.
-/

noncomputable section

namespace FoamCat

open Soergel KnotsQuivers

/-- The Poincaré polynomial of the word `σ ^ 3` in the colour one. -/
theorem finsum_colouredMonomial_trefoil {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) :
    (∑ᶠ x : ℤ × ℤ × ℤ, Module.finrank ℚ (ReducedBlockHomology (colouredComplex K 1
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) 1 x.1 x.2.1 x.2.2) •
          colouredMonomial 2 3 1 x.1 x.2.1 x.2.2) =
      AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (2 : ℤ) * AQTField.t ^ (-2 : ℤ) +
        AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (-2 : ℤ) +
          AQTField.a ^ (-4 : ℤ) * AQTField.t ^ (-3 : ℤ) := by
  classical
  rw [finsum_eq_sum_of_support_subset
    (s := ({(-3, 0, 3), (1, 0, 1), (-3, 1, 1)} : Finset (ℤ × ℤ × ℤ))) _ fun x hx => ?_]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      (finrank_reducedBlockHomology_trefoil hK _ _ _).2,
      (finrank_reducedBlockHomology_trefoil hK _ _ _).2,
      (finrank_reducedBlockHomology_trefoil hK _ _ _).2,
      if_pos (Or.inl rfl), if_pos (Or.inr (Or.inl rfl)), if_pos (Or.inr (Or.inr rfl))]
    simp [colouredMonomial]
    ring
  · by_contra h
    refine hx ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h
    simp only []
    rw [(finrank_reducedBlockHomology_trefoil hK _ _ _).2, if_neg h, zero_smul]

/-- The right-handed trefoil has Poincaré polynomials of coloured homology with the value
`a⁻² q² t⁻² + a⁻² q⁻² + a⁻⁴ t⁻³` in the colour one. -/
theorem exists_superpolynomial_rightTrefoil :
    ∃ P, IsReducedSymmetricSuperpolynomial Knot.rightTrefoil P ∧
      P 1 = AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (2 : ℤ) * AQTField.t ^ (-2 : ℤ) +
        AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (-2 : ℤ) +
          AQTField.a ^ (-4 : ℤ) * AQTField.t ^ (-3 : ℤ) := by
  obtain ⟨S, hS, -⟩ := exists_isSymmetrizerFamily ℚ
  set w : List (Fin (2 - 1) × Bool) := List.replicate 3 (0, true)
  have hL : Braid.IsClosure (Braid.BraidGroup.mk 2 (FreeGroup.mk w)) Knot.rightTrefoil := by
    rw [Braid.BraidGroup.mk_mk_replicate_true]
    exact Braid.ClosedBraid.isClosure_rightTrefoil
  have he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum 2 (Braid.BraidGroup.mk 2 (FreeGroup.mk w))) = 3 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]
    rfl
  refine ⟨fun r => if r = 0 then 1 else ∑ᶠ x : ℤ × ℤ × ℤ,
    Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r w) r x.1 x.2.1 x.2.2) •
      colouredMonomial 2 (Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
        (Braid.BraidGroup.mk 2 (FreeGroup.mk w)))) r x.1 x.2.1 x.2.2,
    isReducedSymmetricSuperpolynomial_of_isClosure hS w hL (if_pos rfl)
      fun r hr => if_neg (by omega), ?_⟩
  simp only [if_neg one_ne_zero, he]
  exact finsum_colouredMonomial_trefoil hS

end FoamCat
