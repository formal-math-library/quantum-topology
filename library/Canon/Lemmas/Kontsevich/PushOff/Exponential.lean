/-
A series of words of chords is the product of an exponential of isolated chords and its deframing.
-/
import Canon.Lemmas.Kontsevich.PushOff.Character
import Canon.Lemmas.Kontsevich.PushOff.Letters

/-!
# The framing factor of a series of words

Let every pair of edges of a string picture have an integrable function of the height, and let every
word of pairs of edges have the iterated integral of these functions as its coefficient. Then the
series of the diagrams of the words is the product of its deframing and the exponential of a
combination of isolated chords, whose coefficients are the integrals of the letters with both feet
on one strand.

## Main results

* `Kontsevich.PushOff.expTerm`: the terms of the exponential series.
* `Kontsevich.PushOff.wordsTerm`: the series of the words.
* `Kontsevich.PushOff.mk_wordsTerm`: it is an exponential times its deframing.
-/

noncomputable section

namespace Kontsevich.PushOff

open MeasureTheory
open Jacobi Jacobi.TangleSpace
open FurtherTheory.StringLinkIntegral Milnor stringLinkIntegral

variable {m : ℕ} {M : StringPicture m}

/-- The term of degree `n` of the exponential series of an element of a commutative algebra. -/
def expTerm {C : Type*} [CommRing C] [Algebra ℂ C] (x : C) (n : ℕ) : C :=
  ((n.factorial : ℂ)⁻¹) • x ^ n

/-- The exponential of a sum. -/
theorem sum_expTerm_mul_expTerm {C : Type*} [CommRing C] [Algebra ℂ C] (x y : C) (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, expTerm x p.1 * expTerm y p.2 =
      expTerm (x + y) n := by
  unfold expTerm
  rw [(Commute.all x y).add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have h1 : (p.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.1.factorial_ne_zero
  have h2 : (p.2.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.factorial_ne_zero
  have h3 : ((p.1 + p.2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (p.1 + p.2).factorial_ne_zero
  have h4 : ((p.1 + p.2).choose p.1 : ℂ) * p.1.factorial * p.2.factorial =
      (p.1 + p.2).factorial := by
    exact_mod_cast Nat.choose_symm_add (a := p.1) (b := p.2) ▸
      Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
  rw [eq_inv_mul_iff_mul_eq₀ h3, ← h4]
  field_simp

/-- The exponential series of a central diagram, as a series of diagrams. -/
def expSeries (x : Centre m) : PowerSeries (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :=
  PowerSeries.mk fun n =>
    ((expTerm x n : Centre m) : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))

theorem expSeries_add (x y : Centre m) : expSeries (x + y) = expSeries x * expSeries y := by
  ext n
  simp only [expSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  rw [← sum_expTerm_mul_expTerm]
  simp

theorem expSeries_zero : expSeries (0 : Centre m) = 1 := by
  ext n
  rw [expSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases n with _ | n
  · simp [expTerm]
  · simp [expTerm]

variable {φ : Fin M.c × Fin M.c → ℝ → ℂ}

/-- The part of degree `d` of the series of the words of pairs of edges with the iterated integrals
of the functions `φ`. -/
def wordsTerm (M : StringPicture m) (φ : Fin M.c × Fin M.c → ℝ → ℂ) (d : ℕ) :
    TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  ∑ w : Fin d → Fin M.c × Fin M.c, letterIntegral φ w • ofFeet (M.wordFeet w)

/-- The combination of isolated chords whose coefficients are the integrals of the letters with both
feet on one strand. -/
def framingChord (M : StringPicture m) (φ : Fin M.c × Fin M.c → ℝ → ℂ) : Centre m :=
  -∑ x, (∫ t, φ x t) • letterValue M x

/-- The deframing of the series of the words is its product with the exponential of minus the
combination of isolated chords. -/
theorem deframe_wordsTerm (hφ : ∀ x, Integrable (φ x)) (d : ℕ) :
    deframe ℂ Set.univ (wordsTerm M φ d) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        ((expTerm (-framingChord M φ) p.1 : Centre m) :
            TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) *
          wordsTerm M φ p.2 := by
  classical
  unfold wordsTerm
  simp only [map_sum, map_smul, deframe_wordFeet, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hneg : -framingChord M φ = ∑ x, (∫ t, φ x t) • letterValue M x := neg_neg _
  rw [expTerm, hneg, ← sum_letterIntegral_smul_prod hφ, Finset.sum_comm,
    Finset.sum_congr rfl fun e _ => ((shuffleWord e).sum_comp _).symm, Finset.sum_comm,
    Fintype.sum_prod_type]
  simp only [shuffleWord_leftPlaces, shuffleWord_rightPlaces, ← Finset.sum_smul,
    sum_letterIntegral_shuffles hφ hd]
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Subalgebra.coe_smul, smul_mul_smul_comm]

/-- **The framing factor.** The series of the words is the product of the exponential of the
combination of isolated chords and its deframing. -/
theorem mk_wordsTerm (hφ : ∀ x, Integrable (φ x)) :
    PowerSeries.mk (wordsTerm M φ) = expSeries (framingChord M φ) *
      PowerSeries.mk fun d => deframe ℂ Set.univ (wordsTerm M φ d) := by
  have h : PowerSeries.mk (fun d => deframe ℂ Set.univ (wordsTerm M φ d)) =
      expSeries (-framingChord M φ) * PowerSeries.mk (wordsTerm M φ) := by
    ext d
    simp only [expSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    exact deframe_wordsTerm hφ d
  rw [h, ← mul_assoc, ← expSeries_add, add_neg_cancel, expSeries_zero, one_mul]

end Kontsevich.PushOff

end
