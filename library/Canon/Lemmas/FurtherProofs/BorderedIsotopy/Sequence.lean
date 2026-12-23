/-
A twisted diagram and a sequence of twists that tend to its twist.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Setup

/-!
# Sequences of twists

Twisted curves moved up or down are curves for the twist moved with them, which on a bounded part of
the strip does not change any more once it has been moved far.  So a sequence of twisted curves that
is followed near one height goes with a sequence of twists of one diagram that agree with a limit
on growing parts of the strip.

## Main definitions

* `BorderedFloer.Isotopy.TwistedSequence`: a twisted diagram with such a sequence.
* `BorderedFloer.Isotopy.TwistedSequence.late`: the diagram with the `n`-th twist.
* `BorderedFloer.Isotopy.TwistedSequence.comp`: a subsequence.
* `BorderedFloer.Isotopy.TwistedDiagram.const`: the constant sequence.
* `BorderedFloer.Isotopy.TwistedDiagram.rising`, `BorderedFloer.Isotopy.TwistedDiagram.sinking`: the
  twist moved up and the twist moved down.
-/

open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

/-- A twisted diagram and a sequence of twists of the same diagram that agree with its twist on
growing parts of the strip. -/
structure TwistedSequence {k : ℕ} (Z : PointedMatchedCircle k) : Type 1 extends
    TwistedDiagram Z where
  /-- The twists. -/
  twists : ℕ → Twist toAnalyticBorderedDiagram
  /-- The complements of the two sets of curves and of the supports are connected. -/
  connected_supports : ∀ n,
    IsConnected (toAnalyticBorderedDiagram.alphaSet ∪ (twists n).support)ᶜ ∧
      IsConnected ({puncture} ∪ toAnalyticBorderedDiagram.betaSet ∪ (twists n).support)ᶜ
  /-- The crossings of the circles moved far down lie off the supports. -/
  frees_below : ∀ n, ∀ a ∈ toAnalyticBorderedDiagram.alphaSet,
    a ∈ (twists n).bot 0 '' toAnalyticBorderedDiagram.betaSet → a ∉ (twists n).support
  /-- On a bounded part of the strip the late twists are the limit. -/
  eventually_eq : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z : ℂ, |z.im| ≤ R → ∀ a, twists n z a = twist z a

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The diagram with the `n`-th twist of a sequence. -/
abbrev TwistedSequence.late (H : TwistedSequence Z) (n : ℕ) : TwistedDiagram Z where
  toAnalyticBorderedDiagram := H.toAnalyticBorderedDiagram
  twist := H.twists n
  connected_support := H.connected_supports n
  free_below := H.frees_below n

/-- A subsequence. -/
abbrev TwistedSequence.comp (H : TwistedSequence Z) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TwistedSequence Z where
  toTwistedDiagram := H.toTwistedDiagram
  twists n := H.twists (φ n)
  connected_supports n := H.connected_supports (φ n)
  frees_below n := H.frees_below (φ n)
  eventually_eq R := hφ.eventually (H.eventually_eq R)

/-- The constant sequence. -/
abbrev TwistedDiagram.const (H : TwistedDiagram Z) : TwistedSequence Z where
  toTwistedDiagram := H
  twists _ := H.twist
  connected_supports _ := H.connected_support
  frees_below _ := H.free_below
  eventually_eq _ := .of_forall fun _ _ _ _ => rfl

/-- The twist moved up, ever further: the limit is the twist far down. -/
abbrev TwistedDiagram.rising (H : TwistedDiagram Z) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    TwistedSequence Z where
  toTwistedDiagram := H.bot
  twists n := (H.shift (r n)).twist
  connected_supports n := (H.shift (r n)).connected_support
  frees_below n := (H.shift (r n)).free_below
  eventually_eq R := by
    filter_upwards [hr.eventually_ge_atTop (R + H.twist.height)] with n hn z hz a
    have hle : (z - r n * Complex.I).im ≤ -H.twist.height := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      linarith [le_abs_self z.im]
    have h := congrFun (H.twist.apply_eq_bot hle) a
    refine h.trans ?_
    show H.twist _ a = H.twist _ a
    simp

/-- The twist moved down, ever further: if it does nothing far up, the limit does nothing. -/
abbrev TwistedDiagram.sinking (H : TwistedDiagram Z) (hH : ∀ z a, H.twist.top z a = a)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atBot) : TwistedSequence Z where
  toTwistedDiagram := H.top
  twists n := (H.shift (r n)).twist
  connected_supports n := (H.shift (r n)).connected_support
  frees_below n := (H.shift (r n)).free_below
  eventually_eq R := by
    filter_upwards [hr.eventually_le_atBot (-R - H.twist.height)] with n hn z hz a
    have hle : H.twist.height ≤ (z - r n * Complex.I).im := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      linarith [neg_abs_le z.im]
    exact (congrFun (H.twist.apply_eq_top hle) a).trans (hH _ a)

end BorderedFloer.Isotopy
