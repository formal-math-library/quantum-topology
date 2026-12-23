/-
The coefficients of the equivariant Euler classes of curve bundles.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerMap
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.VertexIntegrals

/-!
# The coefficients of equivariant Euler classes

The coefficient of `X ^ j` in the equivariant Euler class of a curve bundle of rank `r` has degree
`2 (r - j)`, and the leading coefficient is the product of the weights.

## Main results

* `GromovWitten.CurveBundle.isPureDegree_coeff_eulerPolynomial`.
* `GromovWitten.CurveBundle.coeff_eulerPolynomial_card`, the leading coefficient.
-/

open Set Topology StableMappingClass StableMappingClass.Moduli Polynomial

noncomputable section

namespace GromovWitten

namespace CurveBundle

open StableNodalCurve (Moduli)

variable {g n : ℕ} {ι : Type} [Fintype ι] {w : ι → ℕ} (V : CurveBundle g n w) (hw : ∀ i, 0 < w i)
  (hg : 2 < 2 * g + n)

/-- The degree of the Euler class is at most the rank. -/
theorem natDegree_eulerPolynomial_le :
    (V.eulerPolynomial hw hg).natDegree ≤ Fintype.card ι := by
  have := nonempty_moduli hg
  have : Nonempty (SmallModuli g n) := (toSmallModuli g n).symm.nonempty
  match h : Fintype.card ι with
  | 0 =>
    have := Fintype.card_eq_zero_iff.1 h
    rw [eulerPolynomial_of_isEmpty, natDegree_one]
  | m + 1 =>
    rw [eulerPolynomial_eq (Fintype.equivFinOfCardEq h).symm]
    exact natDegree_map_le.trans (Orbibundle.natDegree_eulerPolynomial_le _)

/-- **The leading coefficient** is the product of the weights. -/
theorem coeff_eulerPolynomial_card :
    (V.eulerPolynomial hw hg).coeff (Fintype.card ι) = (∏ i, (w i : ℂ)) • 1 := by
  have := nonempty_moduli hg
  have : Nonempty (SmallModuli g n) := (toSmallModuli g n).symm.nonempty
  match h : Fintype.card ι with
  | 0 =>
    have := Fintype.card_eq_zero_iff.1 h
    rw [eulerPolynomial_of_isEmpty]
    simp
  | m + 1 =>
    let e := (Fintype.equivFinOfCardEq h).symm
    rw [eulerPolynomial_eq e, coeff_map, Orbibundle.coeff_eulerPolynomial,
      ← e.prod_comp fun i => (w i : ℂ)]
    simp

/-- **The coefficients are homogeneous.** -/
theorem isPureDegree_coeff_eulerPolynomial (j : ℕ) :
    IsPureDegree (2 * (Fintype.card ι - j)) ((V.eulerPolynomial hw hg).coeff j) := by
  have := nonempty_moduli hg
  have : Nonempty (SmallModuli g n) := (toSmallModuli g n).symm.nonempty
  match h : Fintype.card ι with
  | 0 =>
    have := Fintype.card_eq_zero_iff.1 h
    rw [eulerPolynomial_of_isEmpty, coeff_one, Nat.zero_sub]
    split_ifs
    · exact isPureDegree_one
    · exact ⟨0, (map_zero _).symm⟩
  | m + 1 =>
    rw [eulerPolynomial_eq (Fintype.equivFinOfCardEq h).symm, coeff_map]
    obtain ⟨a, ha⟩ := Orbibundle.isPureDegree_coeff_eulerPolynomial
      ((V.reindex (Fintype.equivFinOfCardEq h).symm).smallOrbibundle (fun _ => hw _) hg) j
    exact ⟨_, (congrArg _ ha).trans (cohomologyRingTransport_of _ _ a)⟩

end CurveBundle

end GromovWitten
