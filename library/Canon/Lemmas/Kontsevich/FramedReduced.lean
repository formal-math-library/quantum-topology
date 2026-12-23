/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedHump
import Canon.Lemmas.Kontsevich.Link.Final
import Canon.Lemmas.Kontsevich.MorseExtension
import Canon.Lemmas.Kontsevich.Rationality.Final
import Canon.Lemmas.StrandChord.KZAssociatorAxioms
import Canon.Lemmas.StrandChord.RationalPart
import Canon.Lemmas.Knot.MorsePosition

/-!
# The final framed integral among unframed chord diagrams, and rationality

The framed Kontsevich integral is built from the Kontsevich integral by the section of the
projection onto unframed chord diagrams and by the series `exp (z Θ)`, all of whose terms of
positive degree have an isolated chord.  Hence the projection onto unframed chord diagrams
carries the framed integral back to the Kontsevich integral, and the final framed integral of a
Morse link to its final integral.

The rationality of the integrals of Morse links (`Kontsevich.isRational_of_isAssociator`) rests
on two facts about associators, which are theorems: the Knizhnik–Zamolodchikov associator is an
associator and there is a rational associator.  With them the final framed integral of a Morse
link is rational, and so is the final integral of every link, which is an isotopy invariant and
may be computed on a Morse link.

## Main statements

* `Kontsevich.toReduced_framedIntegral`: the framed integral lifts the Kontsevich integral.
* `Kontsevich.toReduced_finalFramedIntegral_of_isMorse`: the final framed integral of a Morse
  link lifts its final integral.
* `Kontsevich.isRational_finalFramedIntegral_of_isMorse`: the final framed integral of a Morse
  link is rational.
* `Kontsevich.isRational_finalIntegral_link`: the final integral of every link is rational.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram StrandChord

variable {n : ℕ}

/-! ### The projection onto unframed chord diagrams -/

/-- Among unframed chord diagrams the series `exp (z Θ)` is the unit: the positive powers of the
diagram `Θ` with one chord have an isolated chord. -/
theorem framedIntegral.toReduced_expTheta (z : ℂ) :
    Space.Completed.toReduced ℂ 1 (framedIntegral.expTheta z) = 1 := by
  funext d
  refine Subtype.ext ?_
  rw [Space.Completed.toReduced_apply, Completed.one_apply]
  change Space.toReduced ℂ 1
    ((z ^ d / (d.factorial : ℂ)) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d) = _
  rw [map_smul]
  split_ifs with hd
  · rw [hd, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
      Space.toReduced_one]
  · rw [Space.toReduced_theta_pow ℂ hd, smul_zero]

/-- The lift of a series of unframed chord diagrams by the section that the deframing operator
induces is carried back to the series by the projection onto unframed chord diagrams. -/
theorem framedIntegral.toReduced_toFramed (x : Completed ℂ n) :
    Space.Completed.toReduced ℂ n (framedIntegral.toFramed x) = x := by
  funext d
  exact Subtype.ext (toReduced_unframedSection ℂ (x d : ReducedSpace ℂ n))

/-- **The framed integral lifts the Kontsevich integral**: forgetting the diagrams with an
isolated chord gives the Kontsevich integral back, for every framing. -/
theorem toReduced_framedIntegral
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : Fin n → ℤ) :
    Space.Completed.toReduced ℂ n (framedIntegral L w) = integral L := by
  unfold framedIntegral
  rw [Space.Completed.toReduced_foldr_connectedSum, framedIntegral.toReduced_toFramed]
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, ih, framedIntegral.toReduced_expTheta, Completed.connectedSum_one]

/-- The final framed integral of a Morse link lifts its final Kontsevich integral: forgetting the
diagrams with an isolated chord gives the final integral, for every framing. -/
theorem toReduced_finalFramedIntegral_of_isMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) (w : Fin n → ℤ) :
    Space.Completed.toReduced ℂ n (finalFramedIntegral L w) = finalIntegral L := by
  rw [finalIntegral_of_isMorse hL]
  unfold finalFramedIntegral finalIntegral.ofMorse
  rw [Space.Completed.toReduced_foldr_connectedSum, toReduced_framedIntegral]
  congr 1
  funext i y
  rw [Space.Completed.toReduced_pow,
    Space.Completed.toReduced_ringInverse isUnit_framedIntegral_hump, toReduced_framedIntegral]

/-! ### Rationality -/

/-- The final framed Kontsevich integral of a Morse link is rational, for every framing. -/
theorem isRational_finalFramedIntegral_of_isMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) (w : Fin n → ℤ) : (finalFramedIntegral L w).IsRational :=
  (isRational_of_isAssociator IsAssociator.kzAssociator
    (exists_rational_associator_of_isAssociator IsAssociator.kzAssociator) L hL).2.2.2 w

/-- The final Kontsevich integral of every link is rational. -/
theorem isRational_finalIntegral_link
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (finalIntegral L).IsRational := by
  obtain ⟨L', h, hL'⟩ := L.exists_isotopic_isMorse
  rw [LinkInvariance.finalIntegral_eq_of_isotopic h]
  exact (isRational_of_isAssociator IsAssociator.kzAssociator
    (exists_rational_associator_of_isAssociator IsAssociator.kzAssociator) L' hL').2.1

end Kontsevich

end
