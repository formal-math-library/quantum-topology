/-
The framed integral of a string link as a product with an exponential of isolated chords.
-/
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.StrandAction
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.Kontsevich.PushOff.Exponential

/-!
# The framing factor of the integral of a string link

The framed integral of a string link is the integral without framing, multiplied on each strand by
the exponential of half the framing number times the isolated chord. All these factors together are
one exponential series of isolated chords.

## Main results

* `Kontsevich.PushOff.seriesOnStrand_expTheta`: the exponential series on one strand.
* `Kontsevich.PushOff.mk_framedTerm`: the framed integral as a product.
-/

noncomputable section

namespace Kontsevich.PushOff

open Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace ChordDiagram
open FurtherTheory.StringLinkIntegral stringLinkIntegral

variable {m : ℕ}

/-- The circle with one chord, put on a strand, is the isolated chord on this strand. -/
theorem onStrand_theta (i : Fin m) (h : IsCode (![[0, 0]] : Fin 1 → List ℕ)) :
    onStrand i (ofChordSpace ℂ (Space.of ℂ (OnCircles.mk ![[0, 0]] h))) =
      ((chordCenter ℂ i : Centre m) : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) := by
  rw [ofChordSpace_of_mk, onStrand_of, coe_chordCenter]
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := SmallDiagram.strandChord i i)
    (E := (chordTangle [0, 0] (count_eq_two_of_isCode h)).placeAt i)
    (Equiv.equivOfIsEmpty Empty (Fin 0)) (Equiv.refl (Fin 2)) (fun x => ?_) fun s => ?_)
  · rcases x with ⟨v, _⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · refine SiteKind.SameLegs.of_eq _ ?_
    by_cases hs : s = i
    · subst hs
      rw [placeAt_legs_self]
      simp [SmallDiagram.strandChord]
      rfl
    · rw [placeAt_legs_of_ne i _ hs]
      simp [SmallDiagram.strandChord, hs]

/-- The exponential series of a multiple of the chord, put on a strand. -/
theorem seriesOnStrand_expTheta (i : Fin m) (z : ℂ) :
    seriesOnStrand i (framedIntegral.expTheta z) = expSeries (z • chordCenter ℂ i) := by
  have h : ∀ n : ℕ, onStrand i (ofChordSpace ℂ
      (Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ n)) =
      ((chordCenter ℂ i ^ n : Centre m) : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, ofChordSpace_one]
      exact TangleSpace.connSum_empty_left ℂ _ i (Or.inl rfl) _
    | succ n ih =>
      rw [pow_succ, ofChordSpace_mul, onStrand_mul, ih, onStrand_theta, pow_succ]
      rfl
  ext n
  rw [seriesOnStrand, expSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, expTerm, smul_pow,
    smul_smul]
  change onStrand i (ofChordSpace ℂ ((z ^ n / (n.factorial : ℂ)) • _)) = _
  rw [map_smul, map_smul, h, div_eq_inv_mul]
  rfl

/-- **The framing factor of the integral of a string link.** -/
theorem mk_framedTerm (T : TangleB m 0) (w : Fin m → ℤ) :
    PowerSeries.mk (framedTerm T w) =
      expSeries (∑ i, ((w i : ℂ) / 2) • chordCenter ℂ i) * PowerSeries.mk (unframedTerm T) := by
  have key : ∀ l : List (Fin m), PowerSeries.mk (l.foldr (fun i y => frame i (w i) y)
      (unframedTerm T)) = expSeries (l.map fun i => ((w i : ℂ) / 2) • chordCenter ℂ i).sum *
        PowerSeries.mk (unframedTerm T) := by
    intro l
    induction l with
    | nil => rw [List.foldr_nil, List.map_nil, List.sum_nil, expSeries_zero, one_mul]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons, expSeries_add, mul_assoc, ← ih,
        ← seriesOnStrand_expTheta]
      exact mk_joinAt i _ _
  rw [framedTerm, key, Fin.sum_univ_def]

end Kontsevich.PushOff

end
