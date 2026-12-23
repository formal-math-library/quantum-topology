/-
Potentials and orientations of rectangles under the double turn.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.Sign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Correspondence
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleSections
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Potential

/-!
# Doubly turned potentials

For the structure `i` a potential turned twice is the potential at the doubly turned points times
the conjugate of the derivative of the double turn.  It is a potential of the same height whose
ends are turned twice, and it makes the two operators correspond.
So it pulls an orientation of the normal forms with one set of ends back to one with the other.

## Main definitions

* `FloerTheory.RectangleSigns.doublePotential`: the potential turned twice.
* `FloerTheory.RectangleSigns.doubleTarget`: the double turn on the right-hand sides.

## Main results

* `FloerTheory.RectangleSigns.isRectanglePotential_doublePotential`: **it is a potential**.
* `FloerTheory.RectangleSigns.rectangleModelMap_doublePotential`: **the operators correspond**.
* `FloerTheory.RectangleSigns.IsRectangleModelSign.doubleTurned`: **orientations pulled back**.
-/

open scoped ComplexConjugate
open MeasureTheory Set Filter Topology SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Orientation Complex
open FloerAnalysis.Gauge (mulI mulI_apply)
open HeegaardFloer (strip)
open scoped Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {H : ℝ} {φ : Fin 4 → Fin d → ℝ}
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The ends turned twice. -/
theorem turnedEnds_turnedEnds (φ : Fin 4 → Fin d → ℝ) :
    turnedEnds (turnedEnds φ) = ![φ 2, -φ 3, φ 0, -φ 1] := by
  funext i
  fin_cases i <;> simp [turnedEnds]

/-- The term of order zero at the doubly turned points, for the structure `i`. -/
def doublePotential (H : ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  turnedTerm (doubleTurn H) (doubleDeriv H) (fun _ => mulI d) B

/-- It is the term at the doubly turned point times the conjugate of the derivative. -/
theorem doublePotential_apply (H : ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    doublePotential H B x =
      conj (doubleDeriv H (equivRealProdCLM.symm x)) • B (holoMap (doubleTurn H) x) := by
  ext v i
  simp [doublePotential, turnedTerm, Complex.ext_iff, sub_eq_add_neg]

/-- **It is the potential turned twice.** -/
theorem doublePotential_eq_turned (H : ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    doublePotential H B = turnedPotential H (turnedPotential (dualHeight H) B) := by
  funext x
  rw [doublePotential_apply, turnedPotential_apply, turnedPotential_apply, smul_smul, ← map_mul,
    holoMap_doubleTurn, doubleDeriv, mul_comm]
  simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]

/-- **A potential turned twice is a potential** of the same height with the ends turned twice. -/
theorem isRectanglePotential_doublePotential (hH : 0 < H) (hB : IsRectanglePotential H φ B) :
    IsRectanglePotential H (turnedEnds (turnedEnds φ)) (doublePotential H B) := by
  rw [doublePotential_eq_turned]
  refine isRectanglePotential_turned hH (isRectanglePotential_turned (dualHeight_pos hH) ?_)
  rwa [dualHeight_dualHeight hH]

/-- The double turn on the right-hand sides for the structure `i`. -/
def doubleTarget (hH : 0 < H) : RectangleE d H ≃L[ℝ] RectangleE d H :=
  doubleFields hH (A := fun _ => mulI d) (A' := fun _ => mulI d) (mulI_field_props d).1
    (mulI_field_props d).1 (mulI_field_props d).2 (mulI_field_props d).2 fun _ _ => rfl

/-- On the right-hand sides it is its own inverse. -/
theorem doubleTarget_symm (hH : 0 < H) :
    (doubleTarget hH : RectangleE d H ≃L[ℝ] RectangleE d H).symm = doubleTarget hH :=
  ContinuousLinearEquiv.ext rfl

/-- On the sections it is its own inverse. -/
theorem doubleSections_symm (hh : 1 / 5 ≤ H) :
    (doubleSections hh : RectangleW d hh ≃L[ℝ] RectangleW d hh).symm = doubleSections hh :=
  ContinuousLinearEquiv.ext rfl

/-- **The operators of a potential and of the one turned twice correspond.** -/
theorem rectangleModelMap_doublePotential {hh : 1 / 5 ≤ H} (hB : IsRectanglePotential H φ B)
    (ξ : RectangleW d hh) :
    rectangleModelMap hh (doublePotential H B) (doubleSections hh ξ) =
      doubleTarget (pos_of_fifth_le hh) (rectangleModelMap hh B ξ) := by
  have hB' := isRectanglePotential_doublePotential (pos_of_fifth_le hh) hB
  rw [← rectangleFieldMap_mulI hh _ (hB'.isPuncturedTerm hh),
    ← rectangleFieldMap_mulI hh B (hB.isPuncturedTerm hh)]
  exact rectangleFieldMap_doubleTurn _ _ _ _ _ (hB.isPuncturedTerm hh) (hB'.isPuncturedTerm hh) ξ

/-- Carried borders frame the operator of the potential turned twice. -/
theorem isRectangleFraming_doubleTurned {hh : 1 / 5 ≤ H} (hB : IsRectanglePotential H φ B)
    {f : RectangleBorder d hh} :
    IsRectangleFraming
        ((operatorEquiv (doubleSections hh) (doubleTarget (pos_of_fifth_le hh))).push f)
        (rectangleModelMap hh (doublePotential H B)) ↔
      IsRectangleFraming f (rectangleModelMap hh B) :=
  (operatorEquiv (doubleSections hh) (doubleTarget (pos_of_fifth_le hh))).isFraming_push_iff
    (fun u => rectangleModelMap_doublePotential hB u) f

/-- **Orientations are pulled back** by isomorphisms that make the operators of two families of
potentials correspond. -/
theorem IsRectangleModelSign.pullback {h : ℝ} {hh : 1 / 5 ≤ h} {hH : 1 / 5 ≤ H}
    {ψ : Fin 4 → Fin d → ℝ}
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}
    (hs : IsRectangleModelSign hH ψ sgn)
    (G : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (P : RectangleW d hh ≃L[ℝ] RectangleW d hH) (Q : RectangleE d h ≃L[ℝ] RectangleE d H)
    (hG : ∀ B, IsRectanglePotential h φ B → IsRectanglePotential H ψ (G B))
    (hcomm : ∀ B, IsRectanglePotential h φ B → ∀ u,
      rectangleModelMap hH (G B) (P u) = Q (rectangleModelMap hh B u)) :
    IsRectangleModelSign hh φ fun B f => sgn (G B) ((operatorEquiv P Q).push f) := by
  set C := operatorEquiv P Q with hC
  have hiff : ∀ {B} {f : RectangleBorder d hh}, IsRectanglePotential h φ B →
      (IsRectangleFraming (C.push f) (rectangleModelMap hH (G B)) ↔
        IsRectangleFraming f (rectangleModelMap hh B)) := fun {B f} hB =>
    C.isFraming_push_iff (fun u => hcomm B hB u) f
  refine ⟨fun B f hB hf => hs.eq_one_or _ _ (hG B hB) ((hiff hB).2 hf),
    fun B f g hB hf hg => ?_, fun B f g σ hB hc hf hg hσ => ?_⟩
  · rw [hs.mul_relSign _ _ _ (hG B hB) ((hiff hB).2 hf) ((hiff hB).2 hg)]
    congr 1
    exact C.relSign_push (fun u => hcomm B hB u) (fun _ _ _ _ => Submodule.mem_top)
      Submodule.mem_top f g
  have he : ∀ τ ∈ Icc (0 : ℝ) 1, rectangleModelMap hH (G (B τ)) =
      (Q : RectangleE d h →L[ℝ] RectangleE d H).comp ((rectangleModelMap hh (B τ)).comp
        (P.symm : RectangleW d hH →L[ℝ] RectangleW d hh)) := fun τ hτ =>
    ContinuousLinearMap.ext fun u => by simpa using hcomm (B τ) (hB τ hτ) (P.symm u)
  refine hs.transport _ _ _ σ (fun τ hτ => hG _ (hB τ hτ))
    (((continuousOn_const).clm_comp (hc.clm_comp continuousOn_const)).congr he)
    ((hiff (hB 0 (left_mem_Icc.2 zero_le_one))).2 hf)
    ((hiff (hB 1 (right_mem_Icc.2 zero_le_one))).2 hg) ?_
  refine transportSign_congr ?_ (C.transportSign_push
    (D' := fun τ u => C.rhs (rectangleModelMap hh (B τ) (C.unknown.symm u)))
    (fun _ _ _ _ => Submodule.mem_top) Submodule.mem_top (fun τ u => by simp) hσ)
  intro τ hτ u _
  simp only [hC, operatorEquiv, he τ hτ]
  rfl

/-- **The double turn pulls orientations back.** -/
theorem IsRectangleModelSign.doubleTurned {hh : 1 / 5 ≤ H}
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    (hs : IsRectangleModelSign hh (turnedEnds (turnedEnds φ)) sgn) :
    IsRectangleModelSign hh φ fun B f => sgn (doublePotential H B)
      ((operatorEquiv (doubleSections hh) (doubleTarget (pos_of_fifth_le hh))).push f) :=
  hs.pullback (doublePotential H) _ _
    (fun _ => isRectanglePotential_doublePotential (pos_of_fifth_le hh))
    fun _ hB u => rectangleModelMap_doublePotential hB u

end FloerTheory.RectangleSigns

end
