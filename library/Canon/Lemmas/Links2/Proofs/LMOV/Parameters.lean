import Canon.Lemmas.LMOV.Configuration.Basic
import Canon.Published2.HomflyNormalisation

/-!
# The parameters of the HOMFLY polynomial

`LMOV.Configuration.Setting.IsStandard` states the relations between the circle, the parameter of
the Ocneanu trace and the two variables in a list of parameters.  They are the official parameters
of the HOMFLY polynomial.
-/

open LMOV.Congruence

namespace Published2.Links.LMOV

/-- **The relations agree.**  The relations between the parameters of a setting hold exactly if its
circle and its trace parameter are the parameters of the HOMFLY polynomial in its two variables. -/
theorem isStandard_iff {R : Type*} [CommRing R] (P : LMOV.Configuration.Setting R) :
    P.IsStandard ↔ HomflyNormalisation.IsHomflyParameter P.s P.v P.circle P.param := by
  have h : (P.s : R) * skeinZ P.s = -(1 - (P.s : R) ^ 2) := by
    rw [skeinZ, mul_sub, Units.mul_inv]
    ring
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(mul_comm _ _).trans h1, (mul_comm _ _).trans (h2.trans h), h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(mul_comm _ _).trans h1, (mul_comm _ _).trans (h2.trans h.symm), h3⟩

end Published2.Links.LMOV
