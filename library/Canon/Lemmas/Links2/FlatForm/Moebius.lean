/-
A one-form on the circle with values in the Möbius bundle.
-/
import Canon.Lemmas.Links2.FlatForm.Line
import Canon.Published2.FlatForm.Equivariant

/-!
# The Möbius bundle over the circle

The integers act on the line by translations, with the circle as quotient.  The flat line bundle
over the circle that belongs to the character `n ↦ (-1) ^ n` of the integers is the Möbius bundle.
The one-form `cos (π x) dx` on the line is equivariant for this character, so that it is a one-form
on the circle with values in the Möbius bundle.
-/

noncomputable section

namespace Published2.FlatForm

open scoped Manifold

/-- The integers act on the line by translations. -/
abbrev translations : MulAction (Multiplicative ℤ) ℝ :=
  .compHom ℝ (Int.castAddHom ℝ).toMultiplicative

attribute [local instance] translations

/-- The character `n ↦ (-1) ^ n` of the integers. -/
def parity : Multiplicative ℤ →* ℝ →L[ℝ] ℝ :=
  scaling.comp (zpowersHom ℝˣ (-1))

/-- No translation by an integer other than zero fixes a point. -/
theorem translation_ne {n : ℤ} (hn : n ≠ 0) (x : ℝ) : Multiplicative.ofAdd n • x ≠ x := fun h =>
  hn (Int.cast_eq_zero.mp (add_eq_right.mp h))

/-- The function `cos (π x)` under a translation by an integer. -/
theorem cos_translation (n : Multiplicative ℤ) (x : ℝ) :
    Real.cos (Real.pi * n • x) = parity n (Real.cos (Real.pi * x)) := by
  have h : n • x = x + n.toAdd := add_comm _ _
  rw [h, mul_add, mul_comm Real.pi n.toAdd, Real.cos_add_int_mul_pi]
  simp [parity, scaling]

/-- The one-form `cos (π x) dx` on the line is equivariant for the translations by integers and the
character `n ↦ (-1) ^ n`. -/
theorem isEquivariant_cos :
    IsEquivariant 𝓘(ℝ) parity fun x : ℝ =>
      Real.cos (Real.pi * x) • DifferentialForm.differential 𝓘(ℝ) (id : ℝ → ℝ) x := by
  intro n x
  have h : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : ℝ => n • y) x = ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id x).const_add (n.toAdd : ℝ)).fderiv
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 := dx_apply (n • x) fun i => mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : ℝ => n • y) x (v i)
  refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) (cos_translation n x)
    (h1.trans (DFunLike.congr_fun h (v 0)))).trans ?_
  refine Eq.trans ?_ (congrArg (fun t : ℝ => parity n (Real.cos (Real.pi * x) * t))
    (dx_apply x v).symm)
  exact mul_assoc _ _ _

end Published2.FlatForm

end
