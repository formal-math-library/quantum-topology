import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Proofs.Raises
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Keep.Proofs.Knot

/-!
# The knot that keeps the order

A negative definite knot that keeps the order of the first homology is blown up at a positive
saddle; the blow-up raises only what the knot raises, and it is cut into two negative definite
knots each of which changes the order.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_keep_of_hasTwoHandles`: the input
  `hkeep` of the bound. -/

open scoped Manifold ContDiff

open FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- **A knot that keeps the order** has its inequality from two knots that change it. -/
theorem exists_keep_of_hasTwoHandles (δ : CorrectionTermFamily)
    (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hW : IsNegativeDefinite W.orientation) (h1 : HasTwoHandles W 1)
    (hord : Manifold3.firstHomologyOrder N.carrier = Manifold3.firstHomologyOrder M.carrier) :
    ∃ (M' : BordismB.ClosedOrientedManifold 3) (U : BordismB M N) (U₁ : BordismB M M')
      (U₂ : BordismB M' N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M'.carrier ∧
      (Raises δ U → Raises δ W) ∧ HasSpinCuts U₁ U₂ U ∧
      IsNegativeDefinite U₁.orientation ∧ HasTwoHandles U₁ 1 ∧
      Manifold3.firstHomologyOrder M'.carrier ≠ Manifold3.firstHomologyOrder M.carrier ∧
      IsNegativeDefinite U₂.orientation ∧ HasTwoHandles U₂ 1 ∧
      Manifold3.firstHomologyOrder N.carrier ≠ Manifold3.firstHomologyOrder M'.carrier := by
  obtain ⟨S, hpos⟩ := exists_positive_saddle h1
  obtain ⟨U, π, c₁, c₂, hπ, hs, hi, ho, hinj, hld, h₁, h₁', h₂, h₂', hm₁, hm₂, hr, hneg, hraise⟩ :=
    BlowUp.exists_blowUp W hM hN S.isLocalDiffeomorph_chart S.injective_chart hpos
  have h : IsBlowUp S U π c₁ c₂ := ⟨hπ, hs, hi, ho, hinj, hld, h₁, h₁', h₂, h₂', hm₁, hm₂, hr⟩
  obtain ⟨M', U₁, U₂, hM', hrest⟩ := h.exists_keep hM hN (hneg hW) hord
  exact ⟨M', U, U₁, U₂, hM', hraise δ, hrest⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
