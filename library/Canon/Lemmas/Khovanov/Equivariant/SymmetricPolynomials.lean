/-
The universal rank two algebra as the ring of polynomials in two variables.
-/
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The universal quadratic algebra and symmetric polynomials

The algebra `ℤ[h, t][X]/(X² - hX - t)` is the polynomial ring on `X` and `Y = h - X`, and its
ground ring is the ring of symmetric polynomials in them, with `h` and `-t` the elementary ones.

## Main results

* `KhovanovB.exists_polynomial_ringEquiv_universal`.
-/

open MvPolynomial
open scoped QuadraticAlgebra

namespace KhovanovB

/-- The evaluation of a polynomial at `X` and `h - X`. -/
noncomputable def rootEval : MvPolynomial (Fin 2) ℤ →+*
    QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) (MvPolynomial.X 0) :=
  eval₂Hom (Int.castRingHom _) ![ω, algebraMap (MvPolynomial (Fin 2) ℤ) _ (X 0) - ω]

/-- The value at the first variable. -/
theorem rootEval_X_zero : rootEval (X 0) = ω :=
  eval₂Hom_X' _ _ _

/-- The value at the second variable. -/
theorem rootEval_X_one :
    rootEval (X 1) = algebraMap (MvPolynomial (Fin 2) ℤ) _ (X 0) - ω :=
  eval₂Hom_X' _ _ _

/-- `h` and `t` as symmetric polynomials in the two roots of `X² - hX - t`. -/
noncomputable def rootsSubst : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
  eval₂Hom (Int.castRingHom _) ![X 0 + X 1, -(X 0 * X 1)]

/-- `h` is the sum of the roots. -/
theorem rootsSubst_X_zero : rootsSubst (X 0) = X 0 + X 1 :=
  eval₂Hom_X' _ _ _

/-- `t` is minus the product of the roots. -/
theorem rootsSubst_X_one : rootsSubst (X 1) = -(X 0 * X 1) :=
  eval₂Hom_X' _ _ _

/-- Both roots satisfy the equation. -/
theorem rootEval_rootsSubst (u : MvPolynomial (Fin 2) ℤ) :
    rootEval (rootsSubst u) = algebraMap (MvPolynomial (Fin 2) ℤ) _ u := by
  have e : rootEval.comp rootsSubst = algebraMap (MvPolynomial (Fin 2) ℤ) _ := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) fun i => ?_
    · simp
    · fin_cases i
      · show rootEval (rootsSubst (X 0)) = _
        rw [rootsSubst_X_zero, map_add, rootEval_X_zero, rootEval_X_one, add_sub_cancel]
        rfl
      · show rootEval (rootsSubst (X 1)) = _
        rw [rootsSubst_X_one, map_neg, map_mul, rootEval_X_zero, rootEval_X_one]
        ext <;> simp
  exact RingHom.congr_fun e u

/-- A symmetric function of the roots is symmetric. -/
theorem isSymmetric_rootsSubst (u : MvPolynomial (Fin 2) ℤ) : (rootsSubst u).IsSymmetric := by
  intro e
  have he : (rename e).toRingHom.comp rootsSubst = rootsSubst := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) fun i => ?_
    have h : e 0 = 0 ∧ e 1 = 1 ∨ e 0 = 1 ∧ e 1 = 0 := by
      have := e.injective.ne (a₁ := 0) (a₂ := 1) (by decide)
      omega
    fin_cases i
    · show rename e (rootsSubst (X 0)) = rootsSubst (X 0)
      rw [rootsSubst_X_zero, map_add, rename_X, rename_X]
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      exact add_comm _ _
    · show rename e (rootsSubst (X 1)) = rootsSubst (X 1)
      rw [rootsSubst_X_one, map_neg, map_mul, rename_X, rename_X]
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      rw [mul_comm]
  exact RingHom.congr_fun he u

/-- The coordinates of an element as a polynomial in the roots. -/
noncomputable def rootInverse :
    QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) (MvPolynomial.X 0) →+*
      MvPolynomial (Fin 2) ℤ where
  toFun a := rootsSubst a.re + rootsSubst a.im * X 0
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
    ring
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
      rootsSubst_X_zero, rootsSubst_X_one]
    ring

/-- The value of the inverse at an element. -/
theorem rootInverse_apply
    (a : QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) (MvPolynomial.X 0)) :
    rootInverse a = rootsSubst a.re + rootsSubst a.im * X 0 := by
  simp [rootInverse]

/-- The polynomial ring on `X` and `h - X`, and its symmetric part. -/
theorem exists_polynomial_ringEquiv_universal :
    ∃ P : MvPolynomial (Fin 2) ℤ ≃+*
        QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) (MvPolynomial.X 0),
      P (X 0) = ω ∧ P (X 1) = algebraMap (MvPolynomial (Fin 2) ℤ) _ (X 0) - ω ∧
      P (esymm (Fin 2) ℤ 1) = algebraMap (MvPolynomial (Fin 2) ℤ) _ (X 0) ∧
      P (esymm (Fin 2) ℤ 2) = -algebraMap (MvPolynomial (Fin 2) ℤ) _ (X 1) ∧
      ∀ s, s.IsSymmetric ↔ ∃ r, P s = algebraMap (MvPolynomial (Fin 2) ℤ) _ r := by
  have hqp : ∀ s, rootInverse (rootEval s) = s := fun s => by
    have e : rootInverse.comp rootEval = RingHom.id _ := by
      refine MvPolynomial.ringHom_ext (fun n => by simp) fun i => ?_
      fin_cases i
      · show rootInverse (rootEval (X 0)) = X 0
        rw [rootEval_X_zero]
        simp [rootInverse]
      · show rootInverse (rootEval (X 1)) = X 1
        rw [rootEval_X_one]
        simp [rootInverse, rootsSubst_X_zero]
    exact RingHom.congr_fun e s
  have hpq : ∀ a, rootEval (rootInverse a) = a := fun a => by
    rw [rootInverse_apply, map_add, map_mul, rootEval_rootsSubst, rootEval_rootsSubst,
      rootEval_X_zero]
    ext <;> simp
  let P := RingEquiv.ofRingHom rootEval rootInverse (RingHom.ext hpq) (RingHom.ext hqp)
  have hP : ∀ s, P s = rootEval s := fun _ => rfl
  refine ⟨P, rootEval_X_zero, rootEval_X_one, ?_, ?_, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · rw [hP, esymm_one, Fin.sum_univ_two, map_add, rootEval_X_zero, rootEval_X_one, add_sub_cancel]
  · rw [hP]
    have e2 : esymm (Fin 2) ℤ 2 = -rootsSubst (X 1) := by
      rw [rootsSubst_X_one, neg_neg, esymm,
        show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} from rfl,
        Finset.sum_singleton, Fin.prod_univ_two]
    rw [e2, map_neg, rootEval_rootsSubst]
  · -- `s = u + v * X 0` with `u`, `v` symmetric is symmetric only if `v = 0`
    have hs' : rootsSubst (rootEval s).re + rootsSubst (rootEval s).im * X 0 = s :=
      (rootInverse_apply _).symm.trans (hqp s)
    have hw := congrArg (rename (Equiv.swap (0 : Fin 2) 1)) hs'
    rw [map_add, map_mul, isSymmetric_rootsSubst, isSymmetric_rootsSubst, rename_X,
      Equiv.swap_apply_left, hs] at hw
    have hv : rootsSubst (rootEval s).im = 0 :=
      (mul_eq_zero.1 (show rootsSubst (rootEval s).im * (X 0 - X 1) = 0 by
        linear_combination hs' - hw)).resolve_right
        (sub_ne_zero.2 fun e => absurd (X_injective e) (by decide))
    have him : (rootEval s).im = 0 := by
      have := congrArg QuadraticAlgebra.re (rootEval_rootsSubst (rootEval s).im)
      rw [hv, map_zero] at this
      simpa using this.symm
    refine ⟨(rootEval s).re, ?_⟩
    rw [hP]
    ext <;> simp [him]
  · rintro ⟨r, hr⟩
    rw [show s = rootsSubst r from P.injective (hr.trans (rootEval_rootsSubst r).symm)]
    exact isSymmetric_rootsSubst r

end KhovanovB
