/-
The twists of two stories and of the curves glued from them.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Setup

/-!
# The twists of two stories

A curve of a moving story breaks into a static story and a moving one.  Conversely two such stories
are glued over a long neck; the glued curve sees the twist of the first story below the neck and
that of the second one above it.  Both orders are said at once: two twists of one diagram and, for
every half length `s` of the neck, a glued twist that is the first one when moved up by `s` and the
second one when moved down by `s`.

## Main definitions

* `BorderedFloer.Isotopy.TwoStories`: the twists of two stories and of the glued curves.
* `BorderedFloer.Isotopy.TwoStories.first`, `BorderedFloer.Isotopy.TwoStories.second`,
  `BorderedFloer.Isotopy.TwoStories.glued`: the twisted diagrams.
* `BorderedFloer.Isotopy.TwistedDiagram.below`: a static story below the moving one.
* `BorderedFloer.Isotopy.TwistedDiagram.above`: a static story above the moving one.

## Main results

* `BorderedFloer.Isotopy.TwoStories.top_eq_bot`: the two twists agree over the neck.
* `BorderedFloer.Isotopy.TwoStories.eventually_ends`: the glued twist far down and far up.
-/

open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The conditions on the twist of a twisted diagram. -/
structure IsFreeTwist (H : AnalyticBorderedDiagram Z) (T : Twist H) : Prop where
  /-- The complements of the two sets of curves and of the support are connected. -/
  connected : IsConnected (H.alphaSet ∪ T.support)ᶜ ∧
    IsConnected ({H.puncture} ∪ H.betaSet ∪ T.support)ᶜ
  /-- The crossings of the circles moved far down lie off the support. -/
  free : ∀ a ∈ H.alphaSet, a ∈ T.bot 0 '' H.betaSet → a ∉ T.support

/-- The twist of a twisted diagram satisfies them. -/
theorem TwistedDiagram.isFreeTwist (H : TwistedDiagram Z) :
    IsFreeTwist H.toAnalyticBorderedDiagram H.twist :=
  ⟨H.connected_support, H.free_below⟩

variable (Z) in
/-- Two twists of a diagram and, for every half length of a neck, one that is the first below the
last quarter of the neck and the second above the first quarter, in coordinates whose origin is the
middle of the neck. -/
structure TwoStories : Type 1 extends AnalyticBorderedDiagram Z where
  /-- The twist of the first story. -/
  firstTwist : Twist toAnalyticBorderedDiagram
  /-- The twist of the second story. -/
  secondTwist : Twist toAnalyticBorderedDiagram
  /-- The twists of the glued curves. -/
  gluedTwist : ℝ → Twist toAnalyticBorderedDiagram
  /-- The first twist is allowed. -/
  free_first : IsFreeTwist toAnalyticBorderedDiagram firstTwist
  /-- So is the second one. -/
  free_second : IsFreeTwist toAnalyticBorderedDiagram secondTwist
  /-- And so are those of the glued curves. -/
  free_glued : ∀ s, IsFreeTwist toAnalyticBorderedDiagram (gluedTwist s)
  /-- Over the lower three quarters of the neck the glued twist is the first one. -/
  eventually_lower : ∀ᶠ s in atTop, ∀ z : ℂ, z.im < 3 / 2 * s → ∀ a,
    gluedTwist s (z - s * Complex.I) a = firstTwist z a
  /-- Over the upper three quarters it is the second one. -/
  eventually_upper : ∀ᶠ s in atTop, ∀ z : ℂ, -(3 / 2 * s) < z.im → ∀ a,
    gluedTwist s (z + s * Complex.I) a = secondTwist z a

namespace TwoStories

variable (S : TwoStories Z)

/-- The diagram of the first story. -/
abbrev first : TwistedDiagram Z where
  toAnalyticBorderedDiagram := S.toAnalyticBorderedDiagram
  twist := S.firstTwist
  connected_support := S.free_first.connected
  free_below := S.free_first.free

/-- The diagram of the second story. -/
abbrev second : TwistedDiagram Z where
  toAnalyticBorderedDiagram := S.toAnalyticBorderedDiagram
  twist := S.secondTwist
  connected_support := S.free_second.connected
  free_below := S.free_second.free

/-- The diagram of the glued curves. -/
abbrev glued (s : ℝ) : TwistedDiagram Z where
  toAnalyticBorderedDiagram := S.toAnalyticBorderedDiagram
  twist := S.gluedTwist s
  connected_support := (S.free_glued s).connected
  free_below := (S.free_glued s).free

/-- Up to a little above the middle of the neck the glued twist is the first one. -/
theorem eventually_first : ∀ᶠ s in atTop, ∀ z : ℂ, z.im < s + 2 → ∀ a,
    S.gluedTwist s (z - s * Complex.I) a = S.firstTwist z a := by
  filter_upwards [S.eventually_lower, eventually_ge_atTop 4] with s h hs z hz a
  exact h z (by linarith) a

/-- Down to a little below the middle of the neck it is the second one. -/
theorem eventually_second : ∀ᶠ s in atTop, ∀ z : ℂ, -(s + 2) < z.im → ∀ a,
    S.gluedTwist s (z + s * Complex.I) a = S.secondTwist z a := by
  filter_upwards [S.eventually_upper, eventually_ge_atTop 4] with s h hs z hz a
  exact h z (by linarith) a

/-- The first twist far up is the second one far down. -/
theorem top_eq_bot (z : ℂ) (a : S.Surface) : S.firstTwist.top z a = S.secondTwist.bot z a := by
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := (S.eventually_first.and (S.eventually_second.and
    ((eventually_ge_atTop S.firstTwist.height).and
      (eventually_ge_atTop (max S.secondTwist.height 0))))).exists
  have hs := max_le_iff.1 h₄
  have e₁ := h₁ (z.re + s * Complex.I) (by simp) a
  have e₂ := h₂ (z.re - s * Complex.I) (by simp) a
  rw [S.firstTwist.apply_eq_top (by simpa using h₃)] at e₁
  rw [S.secondTwist.apply_eq_bot (by simpa using hs.1)] at e₂
  simpa [Twist.top, Twist.bot, Twist.slice] using
    e₁.symm.trans ((congrArg (S.gluedTwist s · a) (by ring)).trans e₂)

/-- Far down the glued twist is the first one there, and far up the second one. -/
theorem eventually_ends : ∀ᶠ s in atTop,
    (∀ z a, (S.gluedTwist s).bot z a = S.firstTwist.bot z a) ∧
      ∀ z a, (S.gluedTwist s).top z a = S.secondTwist.top z a := by
  filter_upwards [S.eventually_first, S.eventually_second] with s h₁ h₂
  have hbound : ∀ r t : ℝ, ∃ M, r ≤ M ∧ t + s ≤ M ∧ 0 ≤ M := fun r t =>
    ⟨max (max r (t + s)) 0, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  refine ⟨fun z a => ?_, fun z a => ?_⟩
  · obtain ⟨M, hM, hM', hM0⟩ := hbound (S.gluedTwist s).height S.firstTwist.height
    have h := h₁ (z.re - (M - s : ℝ) * Complex.I) (by simp; linarith) a
    rw [(S.gluedTwist s).apply_eq_bot (by simpa using hM),
      S.firstTwist.apply_eq_bot (by simp; linarith)] at h
    simpa [Twist.bot, Twist.slice] using h
  · obtain ⟨M, hM, hM', hM0⟩ := hbound (S.gluedTwist s).height S.secondTwist.height
    have h := h₂ (z.re + (M - s : ℝ) * Complex.I) (by simp; linarith) a
    rw [(S.gluedTwist s).apply_eq_top (by simpa using hM),
      S.secondTwist.apply_eq_top (by simp; linarith)] at h
    simpa [Twist.top, Twist.slice] using h

end TwoStories

namespace TwistedDiagram

variable (K : TwistedDiagram Z)

/-- A static story below the moving one. -/
abbrev below : TwoStories Z where
  toAnalyticBorderedDiagram := K.toAnalyticBorderedDiagram
  firstTwist := K.bot.twist
  secondTwist := K.twist
  gluedTwist s := (K.shift s).twist
  free_first := K.bot.isFreeTwist
  free_second := K.isFreeTwist
  free_glued s := (K.shift s).isFreeTwist
  eventually_lower := by
    filter_upwards [eventually_ge_atTop (2 * K.twist.height)] with s hs z hz a
    refine (congrFun (K.twist.apply_eq_bot (z := z - s * Complex.I - s * Complex.I) ?_) a).trans ?_
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      linarith
    · show K.twist _ a = K.twist _ a
      simp
  eventually_upper := .of_forall fun s z _ a =>
    congrArg (K.twist · a) (add_sub_cancel_right z _)

/-- A static story above the moving one, where the twist does nothing. -/
abbrev above (hK : ∀ z a, K.twist.top z a = a) : TwoStories Z where
  toAnalyticBorderedDiagram := K.toAnalyticBorderedDiagram
  firstTwist := K.twist
  secondTwist := K.top.twist
  gluedTwist s := (K.shift (-s)).twist
  free_first := K.isFreeTwist
  free_second := K.top.isFreeTwist
  free_glued s := (K.shift (-s)).isFreeTwist
  eventually_lower := .of_forall fun s z _ a => congrArg (K.twist · a) (by push_cast; ring)
  eventually_upper := by
    filter_upwards [eventually_ge_atTop (2 * K.twist.height)] with s hs z hz a
    refine (congrFun (K.twist.apply_eq_top (z := z + s * Complex.I - (-s : ℝ) * Complex.I) ?_)
      a).trans (hK _ _)
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith

end TwistedDiagram

end BorderedFloer.Isotopy
