import Canon.Lemmas.Links3.Proofs.Lescop.SurgeryValue
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.Chains

/-!
# Lescop's sum over the sublinks of a link

The proof on rational surgeries works with the sum over the sublinks in Lescop's surgery formula,
without the signature term.  It reads the coefficients of the sublinks from families of symmetrised
Alexander polynomials.  They are the official coefficients, so the value of the official formula on
a framed link is this sum and the signature term.

## Main results

* `Published3.Links.LescopLinkSum.linkSum_eq_sum`: the sum of the proof, for any matrix, by the
  official coefficients.
* `Published3.Links.LescopLinkSum.isFormulaValue_iff`: the official value on a framed link by the
  sum of the proof.
-/

noncomputable section

open Finset FurtherProofs.RationalSurgery.IntegralGamma
open scoped Manifold
open Metric (sphere)

namespace Published3.Links.LescopLinkSum

variable {n : ℕ}

/-- The coefficient of the proof of a link with a component is Lescop's coefficient `ζ`. -/
theorem isZeta_iff_eq_sphereZeta (hn : 0 < n)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : ℚ) :
    Lescop.IsZeta L z ↔ z = sphereZeta L := by
  obtain ⟨L₀, hL⟩ := L.exists_isotopic_toSphere
  rw [Lescop.isZeta_iff hn L L₀ hL, LescopFormula.hasZeta_iff_eq_sphereZeta hn hL]

/-- **Lescop's sum.**  For any matrix `E`, the sum of the proof runs over the non-empty sets `J` of
components.  Its terms are `det E_{N ∖ J} (ζ_J + (-1)^|J| L₈(E_J) / 24)`, with Lescop's coefficients
`ζ_J` of the sublinks. -/
theorem linkSum_eq_sum (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (E : Matrix (Fin n) (Fin n) ℤ) {ζ : Finset (Fin n) → ℚ} (hζ : ∀ J : Finset (Fin n), J.Nonempty →
      Lescop.IsZeta (L.sublink (J.orderEmbOfFin rfl).toEmbedding) (ζ J)) :
    linkSum L E = ∑ J : Finset (Fin n) with J.Nonempty,
      ((E.submatrix (Subtype.val : {i // i ∉ J} → Fin n) Subtype.val).det : ℚ) *
        (ζ J + (-1) ^ J.card * (Lescop.figureEightLinking
          (E.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) : ℚ) / 24) := by
  rw [linkSum, Lescop.formulaSum]
  refine sum_congr rfl fun J hJ => ?_
  have hJ' : J.Nonempty := (mem_filter.1 hJ).2
  have h8 : Lescop.figureEightOn E J =
      Lescop.figureEightLinking (E.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) :=
    Lescop.figureEightOn_eq_figureEightLinking E J (J.orderIsoOfFin rfl).toEquiv
  rw [h8, (isZeta_iff_eq_sphereZeta hJ'.card_pos _ _).1 (hζ J hJ')]

/-- **Lescop's formula.**  The official value of the formula on a framed link is the sum of the
proof, for the linking matrix with the framings on the diagonal, and the signature term. -/
theorem isFormulaValue_iff
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (x : ℚ) :
    Lescop.IsFormulaValue L x ↔
      x = linkSum L.toLink (L.toLink.linkingMatrix L.framing) +
        ((L.toLink.linkingMatrix L.framing).det : ℚ) *
          (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8 := by
  rw [LescopFormula.isFormulaValue_iff, surgeryValue, Lescop.IsLescopInvariant.ofFormulaValue,
    Lescop.IsLescopInvariant.ofFormulaValue, mul_right_inj' (pow_ne_zero _ (by norm_num))]
  rfl

end Published3.Links.LescopLinkSum
