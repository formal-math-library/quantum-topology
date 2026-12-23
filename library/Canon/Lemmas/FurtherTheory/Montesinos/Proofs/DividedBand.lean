/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Alternating
import Canon.Lemmas.Diagram.Montesinos.Prime
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.FurtherTheory.Montesinos.TwistReduced
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.AdequateSphere
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.BigonChains
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.NoComplexDiscs

/-!
# Montesinos diagrams with a divided band

In a reduced Montesinos diagram all crossings of a band are on one side of what is inside the band.
The upper polyhedron of such a diagram with tangles of positive slopes needs no complex disc.  It
may need one if the crossings of a vertical band are partly on top and partly at the bottom.

## Main results

* `FurtherTheory.complexDiscNumber_dividedBand`
-/

open Diagram Equiv Equiv.Perm CombinatorialMapB SkeinStructure.Guts

namespace FurtherTheory

local instance {D : Type*} [Fintype D] [DecidableEq D] (f : Perm D) :
    DecidableEq (Quotient (SameCycle.setoid f)) :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel f.SameCycle))

/-- **A band may not be divided.**  A reduced Montesinos diagram with tangles of positive slopes
needs no complex disc.  The diagram of tangles with the slopes `7/5`, `1/2`, `1/2` in which one of
the two vertical crossings of `7/5 = [1, 2, 2]` is on top and one at the bottom needs some, and it
is no reduced Montesinos diagram with these slopes. -/
theorem complexDiscNumber_dividedBand :
    (∀ (P : PD) (r : List ℚ), IsReducedMontesinos P r → (∀ q ∈ r, 0 < q) →
      complexDiscNumber P = 0) ∧
    ∃ P : PD, P = numerator (tangleSum
        (leftTwist true (bottomTwist true (vTwist true (bandTangle true [(2, true)]))))
        (tangleSum (bandTangle true [(0, true), (2, true)])
          (tangleSum (bandTangle true [(0, true), (2, true)]) zeroTangle))) ∧
      complexDiscNumber P ≠ 0 ∧ ¬ IsReducedMontesinos P [7 / 5, 1 / 2, 1 / 2] := by
  have key (P : PD) (r : List ℚ) (h : IsReducedMontesinos P r) (hr : ∀ q ∈ r, 0 < q) :
      complexDiscNumber P = 0 := by
    obtain ⟨o⟩ := P.nonempty_orientation
    have hcount : r.countP (fun q => 0 < q) = r.length :=
      List.countP_eq_length.2 fun q hq => decide_eq_true (hr q hq)
    exact complexDiscNumber_eq_zero (P.toLinkDiagram_isPlanar o)
      ((P.isAAdequate_toLinkDiagram_iff o).2
        (h.isAAdequate (by have := h.three_le_length; omega)))
      (StateMap.hasJoinedStrips_of_isAlternating o (h.isAlternating_iff.2 (.inl hr))
        (h.isPrime hr) (h.twoEdgeLoopsInTwistRegions hr))
  refine ⟨key, _, rfl, ?_⟩
  change let P : PD := _; complexDiscNumber P ≠ 0 ∧ ¬ IsReducedMontesinos P [7 / 5, 1 / 2, 1 / 2]
  intro P
  have h : complexDiscNumber P ≠ 0 := by
    set w := regionWalk P
    have hw : IsWhiteFaceWalk P w := isWhiteFaceWalk_regionWalk (by decide +kernel)
    have hA : P.IsAAdequate := by decide +kernel
    have hne := not_sameCycle_alongStrand hA hw
    have htop := sup_alongStrand_eq_top (by decide +kernel) hA hw
    have hcard := numComplexEdges_mapOfWalk (alongStrand_alongStrand P) (alongStrand_ne P) hne htop
      (by decide +kernel)
    rw [← complexDiscNumber_eq hw hne htop, ← Set.image_univ, ← Finset.coe_univ,
      ← Finset.coe_image, Set.ncard_coe_finset] at hcard
    have hpairs : (Finset.univ.image fun d =>
        s(Quotient.mk (SameCycle.setoid (alongStrand P * w)) d,
          Quotient.mk (SameCycle.setoid (alongStrand P * w)) (alongStrand P d))).card = 6 := by
      decide +kernel
    have h₁ := two_mul_card_cycles_involution (alongStrand_alongStrand P)
    have : IsEmpty {d // alongStrand P d = d} := ⟨fun d => alongStrand_ne P d.1 d.2⟩
    rw [Nat.card_of_isEmpty (α := {d // alongStrand P d = d})] at h₁
    have h₂ := two_mul_card_cycles_involution (bigonSwap_bigonSwap (w := w))
    have h₃ : Nat.card {e // bigonSwap w e = e} = 14 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun e => w (w e) ≠ e ∨ w e = e) fun e => by
        by_cases h : w (w e) = e
        · simp [bigonSwap_of_eq h, h]
        · simp [bigonSwap_of_ne h, h]), Nat.card_eq_fintype_card]
      decide +kernel
    omega
  exact ⟨h, fun hP => h (key P _ hP (by norm_num))⟩

end FurtherTheory
