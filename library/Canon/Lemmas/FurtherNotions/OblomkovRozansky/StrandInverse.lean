/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.InverseRelation
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandWord

/-!
# The two crossings of neighbouring strands

The crossing of `σ_i⁻¹` is the crossing of `σ_i` with another action of the two copies of `B`, and
it is inverse to it.

## Main results

* `FurtherTheory.strandCrossing_twist_inverse`.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization OblomkovRozansky
open FurtherNotions.OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ}

/-- **The crossing of `σ_i⁻¹` is the twist of the crossing of `σ_i` by `⟨-χ_i, χ_{i+1}⟩`, and the
two are inverse to each other** for the convolution, on both sides. -/
theorem strandCrossing_twist_inverse (i : Fin (n - 1)) :
    Nonempty ((homotopyClass n).obj (strandCrossing i false) ≅ (homotopyClass n).obj
      ((characterTwist ((copyEntry _ 0 (leftStrand i))⁻¹ * copyEntry _ 1 (rightStrand i))
        (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))).obj (strandCrossing i true))) ∧
    ∀ s, Nonempty ((homotopyClass n).obj (convolutionObj (strandCrossing i s)
      (strandCrossing i (!s))) ≅ (homotopyClass n).obj (unitMatrixFactorization n)) := by
  constructor
  · let ξ : TwistCharacter (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 := twistCharacter
      ((copyEntry _ 0 (leftStrand i))⁻¹ * copyEntry _ 1 (rightStrand i))
        (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))
    have hχ : (fun g => (((copyEntry Unit 0 0)⁻¹ * copyEntry Unit 1 1 :
        EquivGroup Unit 2 2 →* ℂˣ) g : ℂ)) ∈ equivGroupRing unitFunctions 2 2 :=
      mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _)
    obtain ⟨a⟩ := nonempty_strandImage_twist i reducedCrossing hχ (ξ := ξ) fun _ => rfl
    have h := twist_comm (strandImage i reducedCrossing) ξ (scalingCharacter _ n 2 (-1) (-1))
    have key (s : Bool) : strandCrossing i s = (strandImage i (if s then reducedCrossing else
        (characterTwist ((copyEntry _ 0 0)⁻¹ * copyEntry _ 1 1)
          (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))).obj reducedCrossing)).twist
            (scalingCharacter _ n 2 (-1) (-1)) := by
      rw [strandCrossing, strandImage, degreeShift_obj, degreeShift_obj, twist_twist, neg_zero,
        add_zero, neg_add_rev]
    rw [key, key]
    exact ⟨twistIso (-1) (-1) a ≪≫ eqToIso (congrArg (homotopyClass n).obj h)⟩
  · have hU := isUnitFactorization_unitMatrixFactorization n
    have hP := isPositiveCrossing_positiveCrossingFactorization i
    have hN := isNegativeCrossing_negativeCrossingFactorization i
    obtain ⟨a⟩ : Nonempty ((homotopyClass n).obj (strandCrossing i true) ≅
      (homotopyClass n).obj (positiveCrossingFactorization i)) :=
        nonempty_strandCrossing_iso (i, true)
    obtain ⟨b⟩ : Nonempty ((homotopyClass n).obj (strandCrossing i false) ≅
      (homotopyClass n).obj (negativeCrossingFactorization i)) :=
        nonempty_strandCrossing_iso (i, false)
    rintro (_ | _)
    · obtain ⟨u⟩ := nonempty_iso_convolutionObj_negative_positive hU hP hN
      exact ⟨(convolution n).mapIso (b.prod a) ≪≫ u⟩
    · obtain ⟨u⟩ := nonempty_iso_convolutionObj_positive_negative hU hP hN
      exact ⟨(convolution n).mapIso (a.prod b) ≪≫ u⟩

end FurtherTheory

end
