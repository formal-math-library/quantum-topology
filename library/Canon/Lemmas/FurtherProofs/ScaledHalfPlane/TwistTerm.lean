/-
The terms of paths of frames under changes of coordinates and for a further constant variable.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.EndIndex
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Multiplier

/-!
# The terms of paths of frames

## Main results

* `ScaledHalfPlane.twistTerm_conj`: constant changes of coordinates.
* `ScaledHalfPlane.twistTerm_consTerm`: a further variable with a constant frame.
-/

open Set

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ}

theorem consTerm_apply (c : ℝ) (T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (θ : ℝ)
    (v : Fin (d + 1) → ℂ) : consTerm c T θ v = Fin.cons (c • v 0) (T θ (Fin.tail v)) := by
  refine funext fun i => Fin.cases ?_ (fun k => ?_) i
  · simp [consTerm]
  · rfl

/-- The vectors whose first entry is zero. -/
def consZero (d : ℕ) : (Fin d → ℂ) →L[ℝ] Fin (d + 1) → ℂ :=
  .pi (Fin.cons 0 fun k => .proj k)

theorem consZero_apply (v : Fin d → ℂ) : consZero d v = Fin.cons 0 v := by
  refine funext fun i => Fin.cases ?_ (fun k => ?_) i
  · simp [consZero]
  · rfl

/-- The entries but the first one. -/
def tailMap (d : ℕ) : (Fin (d + 1) → ℂ) →L[ℝ] Fin d → ℂ :=
  .pi fun k => .proj k.succ

/-- A further variable with a constant frame adds nothing to the term. -/
theorem twistTerm_consTerm {E : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {θ : ℝ}
    (hθ : θ ∈ Icc 0 Real.pi) (hE : DifferentiableWithinAt ℝ E (Icc 0 Real.pi) θ)
    (hi : (E θ).IsInvertible) : twistTerm (consTerm 1 E) θ = consTerm 0 (twistTerm E) θ := by
  have h₀ : consTerm 1 E = fun s =>
      consTerm 1 0 0 + (consZero d).comp ((E s).comp (tailMap d)) := by
    refine funext fun s => ContinuousLinearMap.ext fun v => ?_
    have h : (consZero d).comp ((E s).comp (tailMap d)) v = Fin.cons 0 (E s (Fin.tail v)) :=
      consZero_apply _
    rw [add_apply, consTerm_apply, consTerm_apply, h]
    refine funext fun i => Fin.cases ?_ (fun k => ?_) i <;> simp
  have hd : derivWithin (consTerm 1 E) (Icc 0 Real.pi) θ =
      (consZero d).comp ((derivWithin E (Icc 0 Real.pi) θ).comp (tailMap d)) := by
    have h := (hasDerivWithinAt_const θ (Icc 0 Real.pi) (consZero d)).clm_comp
      (hE.hasDerivWithinAt.clm_comp (hasDerivWithinAt_const θ (Icc 0 Real.pi) (tailMap d)))
    rw [h₀]
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Icc Real.pi_pos θ hθ)
    simpa using h.const_add (consTerm 1 0 0)
  have hinv : (consTerm 1 E θ).IsInvertible := by
    refine .of_inverse (g := consTerm 1 (fun s => (E s).inverse) θ) ?_ ?_ <;>
    · refine ContinuousLinearMap.ext fun v => ?_
      simp only [ContinuousLinearMap.comp_apply, consTerm_apply, Fin.tail_cons, Fin.cons_zero,
        one_smul, hi.self_apply_inverse, hi.inverse_apply_self, Fin.cons_self_tail,
        ContinuousLinearMap.id_apply]
  refine ContinuousLinearMap.ext fun v => ?_
  have h : (consTerm 1 E θ).inverse (derivWithin (consTerm 1 E) (Icc 0 Real.pi) θ v) =
      Fin.cons 0 ((E θ).inverse (derivWithin E (Icc 0 Real.pi) θ (Fin.tail v))) := by
    rw [hinv.inverse_apply_eq, hd, consTerm_apply, Fin.tail_cons, hi.self_apply_inverse,
      Fin.cons_zero, smul_zero]
    exact consZero_apply _
  refine (congrArg (Complex.I • ·) h).trans ?_
  rw [consTerm_apply]
  refine funext fun i => Fin.cases ?_ (fun k => ?_) i <;> simp [twistTerm]

/-- Constant changes of coordinates. -/
theorem twistTerm_conj {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ → (Fin d → ℂ) →L[ℝ] W} {R : W →L[ℝ] Fin d → ℂ} (hR : R.IsInvertible)
    {P Q : (Fin d → ℂ) →L[ℂ] Fin d → ℂ} (hPQ : ∀ v, P (Q v) = v) (hQP : ∀ v, Q (P v) = v) {θ : ℝ}
    (hθ : θ ∈ Icc 0 Real.pi) (hF : DifferentiableWithinAt ℝ F (Icc 0 Real.pi) θ)
    (hi : (F θ).IsInvertible) :
    twistTerm F θ = (P.restrictScalars ℝ).comp
      ((twistTerm (fun s => R.comp ((F s).comp (P.restrictScalars ℝ))) θ).comp
        (Q.restrictScalars ℝ)) := by
  have hd : derivWithin (fun s => R.comp ((F s).comp (P.restrictScalars ℝ))) (Icc 0 Real.pi) θ =
      R.comp ((derivWithin F (Icc 0 Real.pi) θ).comp (P.restrictScalars ℝ)) := by
    have h := (hasDerivWithinAt_const θ (Icc 0 Real.pi) R).clm_comp (hF.hasDerivWithinAt.clm_comp
      (hasDerivWithinAt_const θ (Icc 0 Real.pi) (P.restrictScalars ℝ)))
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Icc Real.pi_pos θ hθ)
    simpa using h
  have hP : (P.restrictScalars ℝ).IsInvertible := .of_inverse (g := Q.restrictScalars ℝ)
    (ContinuousLinearMap.ext hPQ) (ContinuousLinearMap.ext hQP)
  refine ContinuousLinearMap.ext fun v => ?_
  have h : (R.comp ((F θ).comp (P.restrictScalars ℝ))).inverse
      (R (derivWithin F (Icc 0 Real.pi) θ v)) =
        Q ((F θ).inverse (derivWithin F (Icc 0 Real.pi) θ v)) := by
    rw [(hR.comp (hi.comp hP)).inverse_apply_eq]
    simp [hPQ, hi.self_apply_inverse]
  simp only [twistTerm, hd]
  simp [hPQ, h]

end ScaledHalfPlane

end
