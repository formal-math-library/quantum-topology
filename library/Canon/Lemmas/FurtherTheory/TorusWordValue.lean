/-
The values of words at symmetric polynomials depend only on the torus knot.
-/
import Canon.DAHA.TypeA.JonesPolynomial
import Canon.Lemmas.DAHA.TypeA.EvaluationSymmetry
import Canon.Lemmas.DAHA.TypeA.Stable.SymmetricWords

/-!
# The value of a word at a symmetric polynomial

For symmetric `f` the value `{ĝ(f(X))}` depends only on the first column of the matrix of the word
`ĝ`, up to the order of its entries and a common sign.

## Main results

* `FurtherTheory.TorusWordValue.evaluation_reflectHom_all`: the evaluation does not see the
  reflection, for every value of the parameters.
* `FurtherTheory.TorusWordValue.evaluation_word_eq`: all words of one torus knot have one value.
* `FurtherTheory.TorusWordValue.evaluation_word_swap`: the knots `(a, b)` and `(b, a)` have one
  value.
-/

noncomputable section

open DAHA.TypeA

namespace FurtherTheory.TorusWordValue

variable {K : Type*} [Field K] {n : ℕ} {q e v c : Kˣ}

/-- The evaluation does not see the reflection, for every value of the parameters. -/
theorem evaluation_reflectHom_all (a : ScaledAlgebra n q e v) :
    scaledEvaluation n q e v (reflectHom a) = scaledEvaluation n q e v a := by
  obtain ⟨hx, hp, ht⟩ := reflectHom_apply (n := n) (q := q) (e := e) (v := v)
  have hdown : ∀ k ≤ n, ∀ a, scaledEvaluation n q e v
      ((Words.down tUnit k : (ScaledAlgebra n q e v)ˣ) * a) =
        ((v ^ k : Kˣ) : K) * scaledEvaluation n q e v a := fun k => by
    induction k with
    | zero => intro _ a; simp [Words.down]
    | succ k ih =>
      intro hk a
      rw [Words.down, Units.val_mul, mul_assoc, evaluation_tUnit_mul_all hk, ih (by omega),
        pow_succ', Units.val_mul, mul_assoc]
  refine LinearMap.congr_fun
    (eq_evaluation (scaledEvaluation n q e v ∘ₗ (reflectHom (n := n)).toLinearMap) ?_
      (fun a i hi => ?_) (fun a => ?_) (fun a i hi => ?_) (fun a => ?_)) a
    <;> simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, map_mul]
  · exact evaluation_one
  · rw [show reflectHom (n := n) (tUnit i : (ScaledAlgebra n q e v)ˣ) =
        ((tUnit (n - 1 - i) : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) from
      congrArg Units.val ((ht i).trans (if_pos hi)), evaluation_tUnit_mul_all (by omega)]
  · rw [show reflectHom (n := n) (xUnit : (ScaledAlgebra n q e v)ˣ) =
        ((↑(x n : (ScaledAlgebra n q e v)ˣ)⁻¹) : ScaledAlgebra n q e v) from congrArg Units.val hx,
      evaluation_inv_mul (s := v ^ (n : ℤ)) fun a => by
        rw [x, Words.lift, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc, hdown n le_rfl,
          evaluation_xUnit_mul, evaluation_word_mul_all le_rfl, ← mul_assoc, ← mul_assoc,
          ← Units.val_mul, ← Units.val_mul]
        congr 3
        rw [← zpow_natCast, ← zpow_add, ← zpow_add]
        congr 1
        ring]
    simp
  · rw [show reflectHom (n := n) (tUnit i : (ScaledAlgebra n q e v)ˣ) =
        ((tUnit (n - 1 - i) : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) from
      congrArg Units.val ((ht i).trans (if_pos hi)), evaluation_mul_tUnit _ (by omega)]
  · rw [show reflectHom (n := n) (piUnit : (ScaledAlgebra n q e v)ˣ) =
        ((↑(piUnit : (ScaledAlgebra n q e v)ˣ)⁻¹) : ScaledAlgebra n q e v) from congrArg Units.val hp,
      evaluation_mul_inv (s := 1) (fun a => by simp [evaluation_mul_piUnit])]
    simp

/-- A word has one value at `f(X)` and at `f(X⁻¹)`, for symmetric `f`. -/
theorem evaluation_word_invertVars (hq : c * c * e = q) {f : Laurent K n}
    (hf : ∀ i : Fin n, simpleSwap i f = f) (g : FreeGroup (Fin 2)) :
    scaledEvaluation n q e v (scalarTauWord n q e v c g (scaledOfLaurent (invertVars f))) =
      scaledEvaluation n q e v (scalarTauWord n q e v c g (scaledOfLaurent f)) := by
  rw [← reflectHom_ofLaurent hf, scalarTauWord_reflectHom hq, evaluation_reflectHom_all]

/-- All words of one torus knot have one value at a symmetric polynomial. -/
theorem evaluation_word_eq (hq : c * c * e = q) {f : Laurent K n}
    (hf : ∀ i : Fin n, simpleSwap i f = f) {a b : ℤ} {g h : FreeGroup (Fin 2)}
    (hg : IsTorusKnotWord a b g) (hh : IsTorusKnotWord a b h) :
    scaledEvaluation n q e v (scalarTauWord n q e v c g (scaledOfLaurent f)) =
      scaledEvaluation n q e v (scalarTauWord n q e v c h (scaledOfLaurent f)) := by
  suffices H : (modularImage g).1 0 0 = (modularImage h).1 0 0 ∧
      (modularImage g).1 1 0 = (modularImage h).1 1 0 ∨
      (modularImage g).1 0 0 = -(modularImage h).1 0 0 ∧
        (modularImage g).1 1 0 = -(modularImage h).1 1 0 by
    rcases H with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [scalarTauWord_ofLaurent_eq hq hf h0 h1]
    · rw [scalarTauWord_ofLaurent_eq hq hf (h := h * (sigmaWord * sigmaWord))
        (h0.trans (modularImage_mul_column h 0).2.symm)
        (h1.trans (modularImage_mul_column h 1).2.symm), map_mul, AlgEquiv.mul_apply,
        scalarTauWord_sigma_sq_ofLaurent hq hf, evaluation_word_invertVars hq hf]
  unfold IsTorusKnotWord at hg hh
  omega

/-- The torus knots `(a, b)` and `(b, a)` have one value at a symmetric polynomial. -/
theorem evaluation_word_swap (hq : c * c * e = q) {f : Laurent K n}
    (hf : ∀ i : Fin n, simpleSwap i f = f) {a b : ℤ} {g h : FreeGroup (Fin 2)}
    (hg : IsTorusKnotWord a b g) (hh : IsTorusKnotWord b a h) :
    scaledEvaluation n q e v (scalarTauWord n q e v c g (scaledOfLaurent f)) =
      scaledEvaluation n q e v (scalarTauWord n q e v c h (scaledOfLaurent f)) := by
  have hw : IsTorusKnotWord b a (swapLetters g * sigmaWord) := by
    have h0 := modularImage_swapLetters_mul g
    unfold IsTorusKnotWord at hg ⊢
    omega
  rw [← evaluation_word_eq hq hf hw hh, map_mul, AlgEquiv.mul_apply,
    scalarTauWord_sigma_ofLaurent hq, ← reverseHom_ofLaurent, ← reverseHom_scalarTauWord,
    evaluation_reverseHom_all]

end FurtherTheory.TorusWordValue
