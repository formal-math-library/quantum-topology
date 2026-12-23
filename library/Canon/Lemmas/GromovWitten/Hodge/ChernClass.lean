/-
The Chern classes of the Hodge bundle.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerCoeff
import Canon.Lemmas.GromovWitten.Hodge.Bundle
import Canon.Lemmas.GromovWitten.Mumford.EvenRing

/-!
# The Chern classes of the Hodge bundle

The Chern classes `λ_j` of the Hodge bundle are the coefficients of its equivariant Euler class
`X ^ g + λ_1 X ^ (g - 1) + … + λ_g`.

## Main definitions

* `GromovWitten.hodgeClass g n j`: the class `λ_j` on the moduli space.

## Main results

* `GromovWitten.coe_hodgeClass`: the classes as coefficients.
-/

open StableMappingClass.Moduli StableMappingClass.Recon Polynomial

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

variable {g n : ℕ}

/-- **The Chern class `λ_j` of the Hodge bundle**, a class of even degree.  It is zero for `j > g`,
and where there are no stable curves. -/
def hodgeClass (g n j : ℕ) : evenRing (Moduli g n) :=
  if h : 2 < 2 * g + n ∧ j ≤ g then
    ⟨((hodgeBundle g n).eulerPolynomial (fun _ => one_pos) h.1).coeff (g - j),
      isEvenClass_of_isPureDegree (even_two_mul _)
        ((hodgeBundle g n).isPureDegree_coeff_eulerPolynomial (fun _ => one_pos) h.1 (g - j))⟩
  else 0

/-- **The Chern classes as coefficients** of the equivariant Euler class. -/
theorem coe_hodgeClass (hg : 2 < 2 * g + n) {j : ℕ} (hj : j ≤ g) :
    (hodgeClass g n j : ComplexCohomology (Moduli g n)) =
      ((hodgeBundle g n).eulerPolynomial (fun _ => one_pos) hg).coeff (g - j) := by
  rw [hodgeClass, dif_pos ⟨hg, hj⟩]

/-- The classes above the rank vanish. -/
theorem hodgeClass_eq_zero {j : ℕ} (hj : g < j) : hodgeClass g n j = 0 :=
  dif_neg fun h => absurd h.2 (not_le.2 hj)

/-- The class `λ_0` is one. -/
theorem hodgeClass_zero (hg : 2 < 2 * g + n) : hodgeClass g n 0 = 1 :=
  Subtype.ext ((coe_hodgeClass hg (Nat.zero_le g)).trans (by
    have h := (hodgeBundle g n).coeff_eulerPolynomial_card (fun _ => one_pos) hg
    rw [Fintype.card_fin] at h
    rw [Nat.sub_zero, h]
    simp))

/-- The class `λ_j` has degree `2j`. -/
theorem isPureDegree_hodgeClass (hg : 2 < 2 * g + n) (j : ℕ) :
    IsPureDegree (2 * j) (hodgeClass g n j : ComplexCohomology (Moduli g n)) := by
  rcases le_or_gt j g with hj | hj
  · have h := (hodgeBundle g n).isPureDegree_coeff_eulerPolynomial (fun _ => one_pos) hg (g - j)
    rw [Fintype.card_fin, Nat.sub_sub_self hj] at h
    rwa [coe_hodgeClass hg hj]
  · rw [hodgeClass_eq_zero hj]
    exact ⟨0, (map_zero _).symm⟩

end GromovWitten
