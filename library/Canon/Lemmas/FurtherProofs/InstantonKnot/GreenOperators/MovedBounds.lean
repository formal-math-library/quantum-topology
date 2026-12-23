/-
Partners among coupled operators with bounded inverses.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BoundedPartners
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedPaths

/-!
# Coupled operators with bounded inverses are partners

Two copies of coupled static operators have bounded inverses, also while they become complex linear
beside each other.  Then the limits of both copies are partners.  This is so, too, if the terms of
the second operators move first, as long as these operators are invertible.

## Main results

* `FurtherProofs.InstantonKnot.AreBoundedEnds.arePartnerPaths_path`: **they are partners.**
* `FurtherProofs.InstantonKnot.AreBoundedEnds.arePartnerPaths_moved`: the same for terms which
  move first.
-/

open ContinuousLinearMap (adjoint)

open private isBelow_greenOperator isBelow_withoutBorder linearised_const from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallEnds
open private isInvertible_path from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BoundedPartners

noncomputable section

namespace FurtherProofs.InstantonKnot

universe u

variable {H S H' S' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [CompleteSpace S'] {K κ : ℝ} {R₁ : PathOperator H} {R₂ : PathOperator S} {R₁' : PathOperator H'}
  {R₂' : PathOperator S'} {J C : Copies H S H' S' →L[ℝ] Copies H S H' S'}

namespace AreBoundedEnds

/-- **Ends with bounded inverses** are partners. -/
theorem arePartnerPaths_path {s : CoupledEnd H S} {s' : CoupledEnd H' S'}
    (h : AreBoundedEnds K R₁ (adjoint R₂) R₁' (adjoint R₂') J C κ s s')
    (hJ : IsComplexFor (copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂')) J C)
    (h₁ : (greenOperator R₁ (.const ℝ s.β₁)).IsInvertible)
    (h₂ : (greenOperator R₂ (.const ℝ s.β₂)).IsInvertible)
    (h₁' : (greenOperator R₁' (.const ℝ s'.β₁)).IsInvertible)
    (h₂' : (greenOperator R₂' (.const ℝ s'.β₂)).IsInvertible) :
    ArePartnerPaths (greenSum R₁ (adjoint R₂)) (greenSum R₁' (adjoint R₂')) J C (s.path κ)
      (s'.path κ) where
  continuous_fst := continuous_const.add
    ((continuous_subtype_val.mul continuous_const).smul continuous_const)
  continuous_snd := continuous_const.add
    ((continuous_subtype_val.mul continuous_const).smul continuous_const)
  isInvertible_fst := isInvertible_path h₁ h₂ h.norm_le_fst
  isInvertible_snd := isInvertible_path h₁' h₂' h.norm_le_snd
  isLinearBeside z := by
    rw [greenTogether_withoutBorder, linearised_const hJ]
    exact isBelow_withoutBorder (isBelow_greenOperator (h.norm_le_linearTerm z))

private theorem isInvertible_adjoint {R : PathOperator S} {β : S →L[ℝ] S}
    (h : (greenOperator R (.const ℝ β)).IsInvertible) :
    (greenOperator (adjoint R) (.const ℝ (adjoint β))).IsInvertible := by
  have h1 := isInvertible_greenOperator_adjoint h
  rwa [adjointTerm_const] at h1

/-- **Ends with bounded inverses whose terms move first** are partners. -/
theorem arePartnerPaths_moved {s : MovedEnd H S} {s' : MovedEnd H' S'}
    (h : AreBoundedEnds K R₁ (adjoint R₂) R₁' (adjoint R₂') J C κ s.toCoupledEnd s'.toCoupledEnd)
    (hJ : IsComplexFor (copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂')) J C)
    (h₁ : (greenOperator R₁ (.const ℝ s.β₁)).IsInvertible)
    (h₂ : ∀ z, (greenOperator R₂ (.const ℝ (s.terms z))).IsInvertible)
    (h₁' : (greenOperator R₁' (.const ℝ s'.β₁)).IsInvertible)
    (h₂' : ∀ z, (greenOperator R₂' (.const ℝ (s'.terms z))).IsInvertible) :
    ArePartnerPaths (greenSum R₁ (adjoint R₂)) (greenSum R₁' (adjoint R₂')) J C (s.path κ)
      (s'.path κ) :=
  (h.arePartnerPaths_path hJ h₁ (by simpa using h₂ 1) h₁' (by simpa using h₂' 1)).moved h₁
    (fun z => isInvertible_adjoint (h₂ z)) h₁' fun z => isInvertible_adjoint (h₂' z)

end AreBoundedEnds

end FurtherProofs.InstantonKnot
