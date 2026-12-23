import Canon.Bridge.Proofs.Lescop.ZetaSphere

/-!
# The official value of Lescop's formula in space

Officially the coefficients of Lescop's formula are read from diagrams of the sublinks.  They are
those of the Alexander–Conway functions of the sublinks in space.  For the value of the proof on
rational surgeries this is
`Published3.Links.LescopFormula.ofFormulaValue_eq_surgeryValue_iff`.

## Main results

* `Published3.Links.LescopFormula.isFormulaValue_iff_hasZeta`
-/

noncomputable section

open scoped Manifold
open Metric (sphere)

namespace Published3.Links.LescopFormula

variable {n : ℕ}

/-- **The official value** of Lescop's formula is that for the coefficients of the Alexander–Conway
functions of the sublinks in space. -/
theorem isFormulaValue_iff_hasZeta
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.toLink.IsotopicB L₀.toSphere)
    (x : ℚ) :
    Lescop.IsFormulaValue L x ↔
      ∃ ζ : Finset (Fin n) → ℚ,
        (∀ J : Finset (Fin n), J.Nonempty → (L₀.toPeriodOne.sublink J).HasZeta (ζ J)) ∧
        x = Lescop.formulaSum (L.toLink.linkingMatrix L.framing) ζ +
          ((L.toLink.linkingMatrix L.framing).det : ℚ) *
            (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8 := by
  rw [Lescop.isFormulaValue_iff_formulaSum]
  refine exists_congr fun ζ => and_congr_left' (forall₂_congr fun J hJ => ?_)
  exact Lescop.isZeta_iff hJ.card_pos _ (L₀.sublink (J.orderEmbOfFin rfl).toEmbedding)
    (hL.sublink (J.orderEmbOfFin rfl).toEmbedding) _

end Published3.Links.LescopFormula
