/-
The differential at zero as the maps of colour matrices.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorSpecial
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComparisonChains
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexReduce
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsDegree

/-!
# Steps at zero through colour matrices

The map of state spaces of a foam acts at `x₁ = … = x_N = 0` as the map of its colour matrix on
the classes of rows.  For a step of a diagram the matrix has degree one.

* `GlFoam.isMatrixOfDegree_combinationMatrix`: colour matrices pair to symmetric polynomials.
* `GlFoam.mapAtZero_foamMap`: the map of a foam is that of its matrix.
* `GlFoam.DrawnDiagram.isMatrixOfDegree_stepFoam`: the steps.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- The colour matrix of a combination of one degree pairs to symmetric polynomials. -/
theorem isMatrixOfDegree_combinationMatrix {s : ℤ} {f : FoamBetween Γ Γ' →₀ SymPoly N ℚ}
    (hf : f ∈ foamSpanPart N Γ Γ' s) : IsMatrixOfDegree s (combinationMatrix N f) :=
  fun j u hu e v hv => by
    obtain ⟨w, hw, hwe⟩ := exists_row_comp hu hf
    rw [← hwe]
    exact exists_dotProduct_eq ⟨w, hw, rfl⟩ ⟨v, hv, rfl⟩

/-- The row of a combination followed by a foam. -/
theorem colourRow_lmapDomain_stack (W : FoamBetween Γ Γ')
    (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ) :
    colourRow N (Finsupp.lmapDomain (SymPoly N ℚ) (SymPoly N ℚ) (fun F => F.stack W) u) =
      Matrix.vecMul (colourRow N u) (combinationMatrix N (Finsupp.single W 1)) := by
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero, colourRow_zero, colourRow_zero, Matrix.zero_vecMul]
  | add u u' hu hu' => rw [map_add, colourRow_add, colourRow_add, hu, hu', Matrix.add_vecMul]
  | single F p =>
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, colourRow_single, colourRow_single,
      combinationMatrix_single]
    funext γ'
    simp only [Matrix.vecMul, dotProduct, map_one, one_mul, mul_assoc, ← Finset.mul_sum,
      colourVector_stack]
    rw [map_sum, sum_labelling_eq_sum_colourings]
    · simp only [map_mul]
    · intro γ hγ
      rw [colourVector_eq_zero F fun h => hγ h.isColouring, zero_mul, map_zero]

/-- The class at zero of a combination is the class of its class. -/
theorem specialMk_eq (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ) :
    (Submodule.Quotient.mk (Submodule.Quotient.mk u) : StateSpace.AtZero N ℚ Γ) =
      specialMk N Γ u :=
  rfl

/-- The map of a foam on the class of a combination. -/
theorem foamMap_mk (W : FoamBetween Γ Γ') (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ) :
    StateSpace.foamMap N ℚ W (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk
        (Finsupp.lmapDomain (SymPoly N ℚ) (SymPoly N ℚ) (fun F => F.stack W) u) :=
  Submodule.mapQ_apply _ _ _ u

/-- **The map of a foam at zero is that of its colour matrix.** -/
theorem mapAtZero_foamMap (W : FoamBetween Γ Γ') {s : ℤ}
    (hM : IsMatrixOfDegree s (combinationMatrix N (Finsupp.single W (1 : SymPoly N ℚ))))
    (h : HasDualFamilies N Γ) (h' : HasDualFamilies N Γ') :
    StateSpace.mapAtZero N (StateSpace.foamMap N ℚ W) = specialMatrixMap hM h h' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [StateSpace.mapAtZero_mk, foamMap_mk, specialMk_eq, specialMk_eq, ← specialClass_colourRow,
    ← specialClass_colourRow, specialMatrixMap_specialClass]
  exact congrArg _ (Subtype.ext (colourRow_lmapDomain_stack W u))

namespace DrawnDiagram

variable (D : DrawnDiagram) {c : Fin D.numCrossings} {r r' : D.State}

/-- The colour matrix of a step has degree one. -/
theorem isMatrixOfDegree_stepFoam (N : ℕ) (h : D.IsStepAt c r r') :
    IsMatrixOfDegree 1 (combinationMatrix N (Finsupp.single (D.stepFoam h) (1 : SymPoly N ℚ))) := by
  classical
  obtain ⟨P, hs, hP, hc, he⟩ : ∃ (P : Fin 4 → ℝ × ℝ)
      (hs : IsSquareStep (D.resolution r) (D.resolution r') P),
      (P = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
        P = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5]) ∧
      ((r' c : ℕ) = r c + 1 ∨ (r c : ℕ) = r' c + 1) ∧
      D.stepFoam h = FoamBetween.membrane hs := by
    unfold stepFoam
    split_ifs with hp
    · exact ⟨_, D.isSquareStep_resolution_symm (fun d hd => (h.1 d hd).symm)
        ((if_pos hp).mp h.2), Or.inr rfl, Or.inr ((if_pos hp).mp h.2), rfl⟩
    · exact ⟨_, D.isSquareStep_resolution h.1 ((if_neg hp).mp h.2),
        Or.inl rfl, Or.inl ((if_neg hp).mp h.2), rfl⟩
  rw [he]
  by_cases hf : ∃ cW : Colouring N (membraneFoam hs),
      FoamBetween.IsFillable ((FoamBetween.membrane hs).bottomPigments cW) ∧
        FoamBetween.IsFillable ((FoamBetween.membrane hs).topPigments cW)
  · obtain ⟨cW, hb, ht⟩ := hf
    refine isMatrixOfDegree_combinationMatrix (Submodule.subset_span
      ⟨1, 0, _, MvPolynomial.isHomogeneous_one _ _, isHomogeneous_membrane hs, ?_, rfl⟩)
    rw [D.degree_membrane_resolution hs hP hc cW hb ht]
    rfl
  · intro j u _ e v _
    refine ⟨0, IsSymDegree.zero _, ?_⟩
    rw [map_zero, combinationMatrix_single, FoamBetween.colourMatrix_eq_zero_of_not_fillable _
      fun cW hcW => hf ⟨cW, hcW⟩]
    simp [Matrix.vecMul, dotProduct]

end DrawnDiagram

end GlFoam
