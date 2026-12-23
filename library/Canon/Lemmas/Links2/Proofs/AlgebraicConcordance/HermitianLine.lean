import Canon.Lemmas.AlgebraicConcordance.Invariant
import Canon.Lemmas.Links2.AlgebraicConcordance.HermitianLine

/-!
# Rank one hermitian forms over number fields

The proofs on the concordance of knots use rational forms that come from rank one hermitian forms
over number fields. These are the official rank one hermitian forms over the rational numbers, with
the same Seifert forms and the same signatures.

## Main definitions

* `Published2.Links.AlgebraicConcordance.atomEquiv`: the rank one hermitian forms of the proofs are
  the official ones.

## Main results

* `Published2.Links.AlgebraicConcordance.seifertForm_atomEquiv`: their Seifert forms agree.
* `Published2.Links.AlgebraicConcordance.signature_atomEquiv`: their signatures agree.
-/

open Polynomial

-- one `ℚ`-algebra structure on the fields of atoms
attribute [local instance 10000] AdjoinRoot.instAlgebra

noncomputable section

namespace Published2.Links.AlgebraicConcordance

open Published2.AlgebraicConcordance

/-- A monic irreducible polynomial other than `X` is even if it divides its reflection. -/
theorem comp_neg_X_eq {p : ℚ[X]} (hp : Irreducible p) (hm : p.Monic) (hX : p ≠ X)
    (h : p ∣ p.comp (-X)) : p.comp (-X) = p := by
  obtain ⟨q, hq⟩ := h
  have h1 : (p.comp (-X)).comp (-X) = p := by simp [comp_assoc]
  have hq0 : q ≠ 0 := fun h ↦ hp.ne_zero (by rw [← h1, hq, h, mul_zero, zero_comp])
  have hd : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, natDegree_mul hp.ne_zero hq0] at this
    omega
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hd
  have hc : c * c = 1 := by
    rw [hq, mul_comp, C_comp, hq] at h1
    have := congrArg leadingCoeff h1
    simpa only [leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, one_mul] using this
  rcases mul_self_eq_one_iff.1 hc with rfl | rfl
  · rw [hq, map_one, mul_one]
  · have h0 := congrArg (eval 0) hq
    rw [eval_comp, eval_neg, eval_X, neg_zero, eval_mul, eval_C] at h0
    have h1 : X ∣ p := X_dvd_iff.2 (by rw [coeff_zero_eq_eval_zero]; linarith)
    exact absurd (eq_of_monic_of_associated hm monic_X
      (irreducible_X.associated_of_dvd hp h1).symm) hX

/-- **The rank one hermitian forms over number fields of the proofs are the official ones** over the
rational numbers, with the same polynomial and the same coefficient. -/
def atomEquiv : AlgConc.Atom ≃ HermitianLine ℚ where
  toFun a :=
    { poly := a.p
      monic := a.monic
      irreducible := a.irreducible
      even := comp_neg_X_eq a.irreducible a.monic a.ne_X a.dvd_comp
      coeff := a.c
      coeff_ne_zero := a.c_ne
      involution_coeff := a.c_fix }
  invFun a :=
    { p := a.poly
      irreducible := a.irreducible
      monic := a.monic
      ne_X := fun h ↦ a.root_ne_zero (AdjoinRoot.mk_eq_zero.2 h.dvd)
      dvd_comp := a.even.symm.dvd
      c := a.coeff
      c_ne := a.coeff_ne_zero
      c_fix := a.involution_coeff }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The Seifert forms agree.** -/
theorem seifertForm_atomEquiv (a : AlgConc.Atom) : (atomEquiv a).seifertForm = a.form :=
  rfl

/-- **The signatures agree**, at every complex number. -/
theorem signature_atomEquiv (a : AlgConc.Atom) (z : ℂ) :
    (atomEquiv a).signature z = a.weight z := by
  by_cases h : aeval z a.p = 0 ∧ z.re = 0
  · rw [(atomEquiv a).signature_of_isRoot h.2 h.1, AlgConc.Atom.weight, dif_pos h]
    have h0 : (a.eval z h.1 a.c).re ≠ 0 :=
      AlgConc.re_ne_zero (a.isImaginary_eval h.1 h.2) a.c_fix a.c_ne
    change (SignType.sign (a.eval z h.1 a.c).re : ℤ) = _
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · rw [sign_neg h1, if_neg h1.not_gt]
      rfl
    · rw [sign_pos h1, if_pos h1]
      rfl
  · rw [(atomEquiv a).signature_eq_zero fun h' ↦ h h'.symm, AlgConc.Atom.weight, dif_neg h]

end Published2.Links.AlgebraicConcordance
