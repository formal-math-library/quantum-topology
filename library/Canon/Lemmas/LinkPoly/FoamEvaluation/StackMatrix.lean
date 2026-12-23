/-
Colour matrices of stacks of foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexReduce
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamComposite

/-!
# The colour matrix of a stack

The colour matrix of a stack of two foams between webs is the product of their colour matrices.

* `GlFoam.FoamBetween.transferWeight_stack`, `GlFoam.FoamBetween.colourMatrix_stack`.
-/

namespace GlFoam.FoamBetween

set_option maxSynthPendingDepth 3

open Triangulation

variable {N : ℕ} {Γ Γ' Γ'' : PlaneWeb}

/-- A transfer weight between colourings that are not both fillable is zero. -/
theorem transferWeight_eq_zero (W : FoamBetween Γ Γ') (c : Colouring N W.toFoam)
    (h : ¬ (IsFillable (W.bottomPigments c) ∧ IsFillable (W.topPigments c))) :
    transferWeight W c = 0 := by
  unfold transferWeight
  split_ifs with ht
  · refine div_eq_zero_iff.2 (Or.inl (not_not.1 fun hne => h ⟨?_, ht⟩))
    have := (upperWeight_ne_zero_iff _ _).1 hne
    rwa [bottomPigments_stack, (restrict_glueColouring W _ _ _ _).1] at this
  · rfl

/-- **Transfer weights multiply.** -/
theorem transferWeight_stack (W : FoamBetween Γ Γ') (W' : FoamBetween Γ' Γ'')
    (c : Colouring N (W.stack W').toFoam) :
    transferWeight (W.stack W') c =
      transferWeight W (W.lowerColouring W' c) * transferWeight W' (W.upperColouring W' c) := by
  have hb := W.bottomPigments_stack W' c
  have ht := W.topPigments_stack W' c
  by_cases h : IsFillable (W.bottomPigments (W.lowerColouring W' c)) ∧
      IsFillable (W'.topPigments (W.upperColouring W' c))
  · have hm := IsFillable.of_foams W W' _ _ (W.topPigments_lowerColouring W' c) h.1 h.2
    rw [← SlabFoam.transferWeight_toSlab _ c (hb ▸ h.1) (ht ▸ h.2),
      ← SlabFoam.transferWeight_toSlab _ _ h.1 hm, ← SlabFoam.transferWeight_toSlab _ _
        (W.topPigments_lowerColouring W' c ▸ hm) h.2]
    exact SlabFoam.transferWeight_stack W.toSlab W'.toSlab c hm
  · rw [transferWeight_eq_zero _ _ (by rwa [hb, ht])]
    rcases not_and_or.1 h with h | h
    · rw [transferWeight_eq_zero W _ fun q => h q.1, zero_mul]
    · rw [transferWeight_eq_zero W' _ fun q => h q.2, mul_zero]

/-- Entries at colourings that are not both fillable are zero. -/
theorem colourMatrix_eq_zero (W : FoamBetween Γ Γ') {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} (h : ¬ (IsFillable γ ∧ IsFillable γ')) :
    colourMatrix N W γ γ' = 0 :=
  Finset.sum_eq_zero fun c hc => by
    obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 hc).2
    rw [transferWeight_eq_zero W c h, mul_zero]

/-- **The colour matrix of a stack.** -/
theorem colourMatrix_stack (W : FoamBetween Γ Γ') (W' : FoamBetween Γ' Γ'') :
    colourMatrix N (W.stack W') = colourMatrix N W * colourMatrix N W' := by
  classical
  ext γ γ''
  rw [colourMatrix_mul_apply]
  refine Finset.sum_equiv (W.stackColouringEquiv W') (fun c => ?_) fun c _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, bottomPigments_stack,
      topPigments_stack]
    rfl
  · rw [transferWeight_stack, numerator_stack, map_mul]
    exact mul_mul_mul_comm _ _ _ _

end GlFoam.FoamBetween
