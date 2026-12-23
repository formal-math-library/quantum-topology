/-
The scalar iterated integrals of a word of forms are the official iterated integrals.
-/
import Canon.KZ.Holonomy
import Canon.Lemmas.Analysis.FlatTransport.Algebra

/-!
# Iterated integrals of a word of forms

`FlatTransport.wordInt η c a k w t` is the iterated integral of the forms `η (w 0), …` along a
curve `c`.  The official `KZ.iteratedIntegral k f a t` is the iterated integral of functions
`f 0, …, f (k - 1)` on the line.  The two agree when the functions are the pull-backs of the forms
along the curve, and so do the terms of the series built from them.

## Main results

* `Published3.Links.wordInt_eq_iteratedIntegral`: for every curve, every word and every interval.
* `Published3.Links.coeff_algSeries_eq_seriesTerm`: the coefficients of the series.
-/

noncomputable section

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : Type*}

/-- **The iterated integral of a word of forms is the official iterated integral** of the
pull-backs of its letters along the curve, for every curve and every interval. -/
theorem wordInt_eq_iteratedIntegral (η : P → E → E →L[ℂ] ℂ) (c : ℝ → E) (a : ℝ) (k : ℕ)
    (w : Fin k → P) (t : ℝ) :
    FlatTransport.wordInt η c a k w t =
      KZ.iteratedIntegral k (fun i s => η (w i) (c s) (deriv c s)) a t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [FlatTransport.wordInt, KZ.iteratedIntegral]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ih]
    rfl

/-- The coefficient of degree `k` of the series of the iterated integrals of `∑ η p T p` along a
curve is the official term of degree `k`, for the pull-backs of the forms along the curve. -/
theorem coeff_algSeries_eq_seriesTerm [Fintype P] {A : Type*} [Ring A] [Algebra ℂ A]
    (η : P → E → E →L[ℂ] ℂ) (T : P → A) (c : ℝ → E) (a t : ℝ) (k : ℕ) :
    PowerSeries.coeff k (FlatTransport.algSeries η T c a t) =
      KZ.seriesTerm (fun p s => η p (c s) (deriv c s)) T a t k := by
  rw [FlatTransport.algSeries, PowerSeries.coeff_mk, KZ.seriesTerm]
  exact Finset.sum_congr rfl fun w _ => by
    rw [wordInt_eq_iteratedIntegral, FlatTransport.wordProd]

end Published3.Links
