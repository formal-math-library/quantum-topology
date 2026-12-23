/-
Complex points of algebras over the rationals.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.InvSubmonoid

/-!
# Complex points of algebras of finite type over `ℚ`

## Main statements

* `FockGoncharov.exists_algHom_complex_ne_zero`: an element that is not nilpotent does not vanish at
  some complex point.
-/

namespace FockGoncharov

private theorem nonempty_algHom_complex (K : Type*) [Field K] [Algebra ℚ K]
    [Algebra.FiniteType ℚ K] : Nonempty (K →ₐ[ℚ] ℂ) :=
  have : Module.Finite ℚ K := finite_of_finite_type_of_isJacobsonRing ℚ K
  ⟨IsAlgClosed.lift⟩

/-- An element of an algebra of finite type over `ℚ` that is not nilpotent does not vanish at some
complex point. -/
theorem exists_algHom_complex_ne_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] {t : R} (ht : ¬ IsNilpotent t) : ∃ f : R →ₐ[ℚ] ℂ, f t ≠ 0 := by
  have : Nontrivial (Localization.Away t) := not_subsingleton_iff_nontrivial.1 fun h =>
    ht ((IsLocalization.subsingleton_iff (M := .powers t)).1 h)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (Localization.Away t)
  let _ : Field (Localization.Away t ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType R (Localization.Away t) :=
    IsLocalization.finiteType_of_monoid_fg (.powers t) _
  have : Algebra.FiniteType ℚ (Localization.Away t) := .trans (S := R) ‹_› ‹_›
  obtain ⟨f⟩ := nonempty_algHom_complex (Localization.Away t ⧸ M)
  exact ⟨(f.comp (Ideal.Quotient.mkₐ ℚ M)).comp (IsScalarTower.toAlgHom ℚ R _),
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).map
      (f.comp (Ideal.Quotient.mkₐ ℚ M))).ne_zero⟩

end FockGoncharov
