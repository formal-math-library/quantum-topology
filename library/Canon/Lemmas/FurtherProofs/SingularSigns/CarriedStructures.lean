/-
Complex linear operators over the cylinder of an orbifold in other coordinates.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingGiven
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ValueTerms

/-!
# Complex structures in other coordinates

## Main results

* `FurtherProofs.Orbifold.carry`: the endomorphism `J` in other coordinates.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.line_sub_comp_jetStructure`: multiples of the
  identity are complex linear.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction Topology
open Set SingularInstanton Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction IsMultiple carried complexSigns complexSigns_carried
  corner_carried isInvertible_carried)

set_option maxSynthPendingDepth 3

section Carried

variable {E F P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {a : E ≃L[ℝ] P} {b : F ≃L[ℝ] Q} {L L₁ j : E →L[ℝ] F} {K : P →L[ℝ] Q}
  {J : E →L[ℝ] E} {J' : F →L[ℝ] F}

/-- The endomorphism `J` in other coordinates. -/
abbrev carry (a : E ≃L[ℝ] P) (J : E →L[ℝ] E) : P →L[ℝ] P :=
  a.toContinuousLinearMap ∘L J ∘L a.symm.toContinuousLinearMap

theorem carry_comp_self (hJ : J ∘L J = -.id ℝ E) : carry a J ∘L carry a J = -.id ℝ P := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 (x : E) : J (J x) = -x := DFunLike.congr_fun hJ x
  simp [h1]

theorem comp_carry (hL : L ∘L J = J' ∘L L) (hK : ∀ x, K (a x) = b (L x)) :
    K ∘L carry a J = carry b J' ∘L K := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := a.surjective x
  have h1 (x : E) : L (J x) = J' (L x) := DFunLike.congr_fun hL x
  simp [hK, h1]

private theorem comp_of_eq_add_smul {ε : ℝ} (h : L₁ = L + ε • j) (hL : L ∘L J = J' ∘L L)
    (hj : ∀ x, j (J x) = J' (j x)) : L₁ ∘L J = J' ∘L L₁ := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 (x : E) : L (J x) = J' (L x) := DFunLike.congr_fun hL x
  simp [h, h1, hj]

theorem isMultiple_carry [CompleteSpace E] [CompleteSpace F] [CompleteSpace P]
    [CompleteSpace Q] {σ : BorderFunction E F} (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (hL : L ∘L J = J' ∘L L) (hK : ∀ x, K (a x) = b (L x))
    (hσ : IsMultiple 1 {L} σ (complexSigns J J')) :
    IsMultiple 1 {K} (complexSigns (carry a J) (carry b J')) (σ.carried a b) := by
  intro p q S hS i
  have h1 : b.symm.toContinuousLinearMap ∘L K ∘L a.toContinuousLinearMap = L :=
    ContinuousLinearMap.ext fun x => (congrArg b.symm (hK x)).trans (b.symm_apply_apply _)
  have h2 := complexSigns_carried a b hJ hJ' (𝒟 := {K}) (fun T hT => ?_) S hS i
  · have h3 := hσ (carried a.symm b.symm S) ((corner_carried S).trans (hS ▸ h1))
      (isInvertible_carried i)
    rw [h2, one_mul, one_mul]
    exact (h3.trans (one_mul _)).symm
  · rw [hT, h1, PropertyP.IsAlmostComplex, hL, sub_self]
    exact zero_mem _

end Carried

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {c : ℝ →ᵇ N.ZeroTerm} {ε : ℝ}

private theorem line_sub (c : ℝ →ᵇ N.ZeroTerm) (ε : ℝ) : N.line (c - .const ℝ (ε • .id ℝ _)) =
    N.line c + (-ε) • N.bundle.cylinder.imaginaryForms.jetValue := by
  have h1 : N.valueTerm ((-ε) • 1) = (-ε) • .id ℝ _ :=
    (SliceDatum.valueTerm_smul (-ε) 1).trans (congrArg ((-ε) • ·) SliceDatum.valueTerm_one)
  have h2 : c - .const ℝ (ε • .id ℝ _) = c + (-ε) • 1 := by
    ext t x
    simp [sub_eq_add_neg]
  exact (congrArg N.line h2).trans ((SliceDatum.line_add c ((-ε) • 1)).trans
    (congrArg (fun T => N.line c + T ∘L N.bundle.cylinder.imaginaryForms.jetValue) h1))

variable (v) in
/-- Multiples of the identity are complex linear. -/
theorem SliceDatum.UnitForm.line_sub_comp_jetStructure
    (hc : N.line c ∘L v.jetStructure = v.lpStructure ∘L N.line c) :
    N.line (c - .const ℝ (ε • .id ℝ _)) ∘L v.jetStructure =
      v.lpStructure ∘L N.line (c - .const ℝ (ε • .id ℝ _)) :=
  comp_of_eq_add_smul (line_sub c ε) hc v.jetValue_jetStructure

end FurtherProofs.Orbifold
