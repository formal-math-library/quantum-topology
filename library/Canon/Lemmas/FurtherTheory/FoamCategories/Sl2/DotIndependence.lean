/-
Independence of the empty sl2 foam, dots and the parameter.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FoamBasis
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Evaluation

/-!
# Independence of dots

The parameter of sl2 foams is not zero. With vanishing parameter the empty foam has no torsion, and
a sheet over an upright labelled `1` and the same sheet with a dot are independent.

* `FurtherTheory.FreeFoam.param_notMem_foamIdeal`: the parameter.
* `FurtherTheory.FreeFoam.eq_zero_of_smul_one_mem_zeroIdeal`: the empty foam.
* `FurtherTheory.FreeFoam.eq_zero_of_dot_mem_zeroIdeal`: the plain and the dotted sheet.
-/

open FoamCat.Sl2 PresentedBicategory

noncomputable section

namespace FurtherTheory.FreeFoam

variable {m : ℕ} {ℓ : Labels m}

/-- The parameter is not zero. -/
theorem param_notMem_foamIdeal : foamCell (some ℓ) [] .param [] ∉ foamIdeal (some ℓ) [] [] := by
  intro h
  rw [← Polynomial.aeval_X (R := ℤ) (foamCell (some ℓ) [] .param [])] at h
  exact Polynomial.X_ne_zero (Colouring.aeval_param_mem_foamIdeal_iff.1 h)

/-- The product of no dots is the empty foam. -/
theorem dotProd_empty : dotProd (some ℓ) (List.finRange m) ∅ = 1 := by
  simp [dotProd]

/-- With vanishing parameter the empty foam has no torsion. -/
theorem eq_zero_of_smul_one_mem_zeroIdeal {a : ℤ}
    (h : a • (1 : Cell m) ∈ zeroIdeal (some ℓ) [] []) : a = 0 := by
  let S : {S : Finset (Fin m) // ∀ j ∈ S, ℓ j = 1} := ⟨∅, by simp⟩
  have e := (isFoamBasis_dotProd ℓ).eq_zero (Pi.single S a) (by
    simpa [Pi.single_apply, ite_smul, S, dotProd_empty] using h)
  simpa using congrFun e S

/-- With vanishing parameter a sheet over an upright labelled `1` and the same sheet with a dot are
independent. -/
theorem eq_zero_of_dot_mem_zeroIdeal {j : Fin m} (hj : ℓ j = 1) {a b : ℤ}
    (h : a • 1 + b • foamCell (some ℓ) [] (.dot j) [] ∈ zeroIdeal (some ℓ) [] []) :
    a = 0 ∧ b = 0 := by
  have h₁ : dotProd (some ℓ) (List.finRange m) {j} = foamCell (some ℓ) [] (.dot j) [] := by
    simp [dotProd, List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange m)]
  let S : {S : Finset (Fin m) // ∀ j ∈ S, ℓ j = 1} := ⟨∅, by simp⟩
  let T : {S : Finset (Fin m) // ∀ j ∈ S, ℓ j = 1} := ⟨{j}, by simpa using hj⟩
  have hST : S ≠ T := fun h => Finset.singleton_ne_empty j (congrArg Subtype.val h).symm
  have e := (isFoamBasis_dotProd ℓ).eq_zero (Pi.single S a + Pi.single T b) (by
    simpa [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, S, T, dotProd_empty,
      h₁] using h)
  exact ⟨by simpa [hST] using congrFun e S, by simpa [hST.symm] using congrFun e T⟩

end FurtherTheory.FreeFoam

end
