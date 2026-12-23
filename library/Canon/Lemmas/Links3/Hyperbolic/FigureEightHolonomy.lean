import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Published3.Hyperbolic.FigureEightHolonomy

/-!
# Matrices of the holonomy of the figure-eight knot complement

The holonomy of the hyperbolic structures on the complement of the figure-eight knot is given by
matrices of determinant one, which are determined up to sign.

## Main results

* `Published3.Links.FigureEight.exists_matrices`: matrices of the three face pairings.
* `Published3.Links.FigureEight.range_figureEightHolonomy`: for two regular tetrahedra the image of
  the holonomy is the figure-eight group.
-/

noncomputable section

open Hyperbolic Matrix
open Published2.FigureEightGroup (a b relator)
open scoped MatrixGroups

namespace Published3.Links.FigureEight

/-- The holonomy is given by two matrices of `SL(2, ℂ)`, which depend on a square root `μ` of
`w (1 - z)`; its inverse `ν` is a square root of `z (1 - w)`.  The matrix of `a b⁻¹ a⁻¹ b` does not
depend on `μ`. -/
theorem exists_matrices {z w : ℂ} (h : z * w * (z - 1) * (w - 1) = 1) :
    ∃ (μ ν : ℂ) (A B : SL(2, ℂ)), μ * ν = 1 ∧ μ ^ 2 = w * (1 - z) ∧ ν ^ 2 = z * (1 - w) ∧
      A.1 = !![μ, z * ν; 0, ν] ∧ B.1 = !![μ + ν, -ν; μ, 0] ∧
      (A * B⁻¹ * A⁻¹ * B).1 = !![w, z ^ 2 * (1 - w); w, z * (1 - w)] ∧
      figureEightHolonomy z w h a = moebius A ∧ figureEightHolonomy z w h b = moebius B := by
  have hμ : Complex.sqrt (w * (1 - z)) ^ 2 = w * (1 - z) := Complex.cpow_ofNat_inv_pow _ _
  have hμ' : Complex.sqrt (w * (1 - z)) ≠ 0 := fun h₀ => by
    rw [h₀] at hμ
    have : (1 : ℂ) = 0 := by linear_combination -h + z * (w - 1) * hμ
    exact one_ne_zero this
  obtain ⟨A, B, hA, hB, ha, hb⟩ : ∃ A B : SL(2, ℂ),
      A.1 = !![Complex.sqrt (w * (1 - z)), z * (Complex.sqrt (w * (1 - z)))⁻¹; 0,
        (Complex.sqrt (w * (1 - z)))⁻¹] ∧
      B.1 = !![Complex.sqrt (w * (1 - z)) + (Complex.sqrt (w * (1 - z)))⁻¹,
        -(Complex.sqrt (w * (1 - z)))⁻¹; Complex.sqrt (w * (1 - z)), 0] ∧
      figureEightHolonomy z w h a = moebius A ∧ figureEightHolonomy z w h b = moebius B :=
    ⟨figureEightPairing z (.mk0 _ hμ') 0, figureEightPairing z (.mk0 _ hμ') 1, rfl, rfl,
      congrArg moebius (PresentedGroup.toGroup.of _),
      congrArg moebius (PresentedGroup.toGroup.of _)⟩
  have hμν := mul_inv_cancel₀ hμ'
  refine ⟨_, _, A, B, hμν, hμ, by grind, hA, hB, ?_, ha, hb⟩
  change A.1 * B.1.adjugate * A.1.adjugate * B.1 = _
  rw [hA, hB]
  generalize Complex.sqrt (w * (1 - z)) = μ at *
  generalize μ⁻¹ = ν at *
  rw [adjugate_fin_two_of, adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

/-- The figure-eight group is the image of the holonomy of two regular tetrahedra. -/
theorem range_figureEightHolonomy {z w : ℂ} (hz : z = regularShape) (hw : w = regularShape)
    (h : z * w * (z - 1) * (w - 1) = 1) : (figureEightHolonomy z w h).range = figureEightGroup := by
  subst hz hw
  obtain ⟨μ, ν, A, B, hμν, hμ, hν, hA, hB, hC, ha, hb⟩ := exists_matrices h
  have e : regularShape * (1 - regularShape) = 1 := by linear_combination -regularShape_sq
  have hneg (D : SL(2, ℂ)) : moebius (-D) = moebius D :=
    IsometryEquiv.ext fun p => UpperHalfSpace.sl_neg_smul D p
  have key {D E : SL(2, ℂ)} (h : D.1 = E.1 ∨ D.1 = -E.1) : moebius D = moebius E := by
    rcases h with h | h
    · exact congrArg moebius (Subtype.ext h)
    · rw [← hneg E]
      exact congrArg moebius (Subtype.ext h)
  rw [e] at hμ
  have hμ' : μ = 1 ∧ ν = 1 ∨ μ = -1 ∧ ν = -1 := by
    rcases mul_eq_zero.1 (show (μ - 1) * (μ + 1) = 0 by linear_combination hμ) with h | h
    · exact Or.inl ⟨by linear_combination h, by linear_combination hμν - ν * h⟩
    · exact Or.inr ⟨by linear_combination h, by linear_combination -hμν + ν * h⟩
  have h₀ : figureEightHolonomy _ _ h (a * b⁻¹ * a⁻¹ * b) =
      moebius ⟨!![regularShape, regularShape; regularShape, 1], by
        rw [det_fin_two_of]; linear_combination -regularShape_sq⟩ := by
    simp only [map_mul, map_inv, ha, hb]
    simp only [← map_mul, ← map_inv]
    refine key (Or.inl ?_)
    rw [hC]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  have h₁ : figureEightHolonomy _ _ h a =
      moebius ⟨!![1, regularShape; 0, 1], by rw [det_fin_two_of]; ring⟩ := by
    refine ha.trans (key ?_)
    rw [hA]
    rcases hμ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    · exact Or.inr (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have h₂ : figureEightHolonomy _ _ h b =
      moebius ⟨!![2, -1; 1, 0], by rw [det_fin_two_of]; ring⟩ := by
    refine hb.trans (key ?_)
    rw [hB]
    rcases hμ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num)
    · exact Or.inr (by ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num)
  refine le_antisymm ?_ ((Subgroup.closure_le _).2 ?_)
  · let f : PresentedGroup {relator} →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
      figureEightHolonomy _ _ h
    change f.range ≤ _
    rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact Subgroup.subset_closure (Or.inr (Or.inl h₁))
    · exact Subgroup.subset_closure (Or.inr (Or.inr h₂))
  · rintro _ (rfl | rfl | rfl)
    exacts [⟨_, h₀⟩, ⟨_, h₁⟩, ⟨_, h₂⟩]

end Published3.Links.FigureEight
