/-
The stages of a moving curve.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Birth
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Sequence

/-!
# Stages

Seen from heights that drift away from its moving part, a twisted curve is static: below with the
twist that the diagram has far down, above with the one it has far up, which for births is none.

## Main definitions

* `BorderedFloer.Isotopy.Twist.TendsTo`: a moved twist tends to another one.
* `BorderedFloer.Isotopy.TwistedDiagram.stage`: the diagram at a stage.
* `BorderedFloer.Isotopy.TwistedDiagram.IsStage`: the shifts that reach it.
* `BorderedFloer.Isotopy.TwistedDiagram.drift`: the sequence of the shifted twists.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.isStage_lt`,
  `BorderedFloer.Isotopy.TwistedDiagram.isStage_eq`,
  `BorderedFloer.Isotopy.TwistedDiagram.isStage_gt`: the three stages.
-/

open scoped Topology
open Set Filter

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k}

section Twist

variable {H : AnalyticBorderedDiagram Z}

/-- The twist `T`, moved up by `r n`, tends to `T₀`, near every point uniformly. -/
def Twist.TendsTo (T : Twist H) (r : ℕ → ℝ) (T₀ : Twist H) : Prop :=
  ∀ z a, Tendsto (fun p : ℕ × (ℂ × H.Surface) => T (p.2.1 - r p.1 * Complex.I) p.2.2)
    (atTop ×ˢ 𝓝 (z, a)) (𝓝 (T₀ z a))

variable {T T₀ : Twist H} {r : ℕ → ℝ}

/-- A subsequence tends to the same twist. -/
theorem Twist.TendsTo.comp (h : T.TendsTo r T₀) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    T.TendsTo (fun n => r (ψ n)) T₀ :=
  fun z a => (h z a).comp ((hψ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd)

/-- Vanishing shifts change nothing in the limit. -/
theorem Twist.TendsTo.add (h : T.TendsTo r T₀) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    T.TendsTo (fun n => r n + δ n) T₀ := fun z a => by
  have h1 : Tendsto (fun p : ℕ × (ℂ × H.Surface) => (p.1, (p.2.1 - δ p.1 * Complex.I, p.2.2)))
      (atTop ×ˢ 𝓝 (z, a)) (atTop ×ˢ 𝓝 (z, a)) := by
    refine tendsto_fst.prodMk (Tendsto.prodMk_nhds ?_ ((continuous_snd.tendsto (z, a)).comp
      tendsto_snd))
    have h2 := ((continuous_fst.tendsto (z, a)).comp (tendsto_snd (f := (atTop : Filter ℕ)))).sub
      (((Complex.continuous_ofReal.tendsto 0).comp (hδ.comp
        (tendsto_fst (g := 𝓝 (z, a))))).mul_const Complex.I)
    simpa using h2
  refine ((h z a).comp h1).congr fun p => ?_
  simp only [Function.comp_apply]
  rw [show p.2.1 - δ p.1 * Complex.I - r p.1 * Complex.I =
    p.2.1 - ((r p.1 + δ p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring]

end Twist

/-- Far up the twist of a birth moves nothing. -/
theorem TwistedDiagram.IsBirth.top_apply {H : TwistedDiagram Z} (h : H.IsBirth) (z : ℂ)
    (a : H.Surface) : H.twist.top z a = a := by
  obtain ⟨H₀, D, rfl⟩ := h
  exact D.twist_top z a

namespace TwistedDiagram

variable (H : TwistedDiagram Z)

/-- The diagram at a stage of a moving curve: with the static twist far below its moving part, with
the twist itself at it, and with none far above. -/
@[reducible] def stage (o : Ordering) : TwistedDiagram Z where
  toAnalyticBorderedDiagram := H.toAnalyticBorderedDiagram
  twist := match o with
    | .lt => H.twist.bot
    | .eq => H.twist
    | .gt => Twist.refl _
  connected_support := match o with
    | .lt => H.bot.connected_support
    | .eq => H.connected_support
    | .gt => H.top.connected_support
  free_below := match o with
    | .lt => H.bot.free_below
    | .eq => H.free_below
    | .gt => H.top.free_below

/-- The shifts of the twist by `r n` reach the stage: on every bounded piece of the strip the late
ones are its twist. -/
def IsStage (o : Ordering) (r : ℕ → ℝ) : Prop :=
  ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z : ℂ, |z.im| ≤ R → H.twist.shift (r n) z = (H.stage o).twist z

variable {H} {r : ℕ → ℝ} {o : Ordering}

/-- A subsequence reaches the same stage. -/
theorem IsStage.comp (h : H.IsStage o r) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    H.IsStage o fun n => r (ψ n) :=
  fun R => hψ.tendsto_atTop.eventually (h R)

/-- In particular they tend to it. -/
theorem IsStage.tendsTo (h : H.IsStage o r) : H.twist.TendsTo r (H.stage o).twist := fun z a => by
  refine (((H.stage o).twist.contMDiff_toFun.continuous.tendsto (z, a)).comp
    (tendsto_snd (f := (atTop : Filter ℕ)))).congr' ?_
  filter_upwards [prod_mem_prod (h (|z.im| + 1)) ((continuous_abs.comp
    (Complex.continuous_im.comp continuous_fst)).continuousAt.eventually_lt_const
      (lt_add_one |z.im|))] with p hp
  exact (congrFun (hp.1 p.2.1 (le_of_lt hp.2)) p.2.2).symm

/-- If the moving part drifts up, the twist far down is left. -/
theorem isStage_lt (hr : Tendsto r atTop atTop) : H.IsStage .lt r := fun R => by
  filter_upwards [hr.eventually (eventually_ge_atTop (R + H.twist.height))] with n hn z hz
  have h1 : (z - r n * Complex.I).im ≤ -H.twist.height := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith [le_abs_self z.im]
  refine (H.twist.apply_eq_bot h1).trans ?_
  simp [Twist.bot, Twist.slice]

/-- Without a shift the twist is itself. -/
theorem isStage_eq (hr : ∀ n, r n = 0) : H.IsStage .eq r := fun R =>
  .of_forall fun n z _ => by simp [hr n, Twist.shift]

/-- If the moving part drifts down and far up nothing moves, no twist is left. -/
theorem isStage_gt (h : ∀ z a, H.twist.top z a = a) (hr : Tendsto r atTop atBot) :
    H.IsStage .gt r := fun R => by
  filter_upwards [hr.eventually (eventually_le_atBot (-(R + H.twist.height)))] with n hn z hz
  have h1 : H.twist.height ≤ (z - r n * Complex.I).im := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith [neg_abs_le z.im]
  exact funext fun a => (congrFun (H.twist.apply_eq_top h1) a).trans (h _ a)

/-- At each stage of a birth the twist does nothing far up, or there what it does far down. -/
theorem IsBirth.top_stage (h : H.IsBirth) (o : Ordering) :
    (∀ z a, (H.stage o).twist.top z a = a) ∨
      ∀ z, (H.stage o).twist.top z = (H.stage o).twist.bot z := by
  cases o with
  | lt => exact .inr fun z => by simp [Twist.top, Twist.bot, Twist.slice]
  | eq => exact .inl h.top_apply
  | gt => exact .inl fun _ _ => rfl

/-- The sequence of the shifted twists, with the stage that they reach. -/
abbrev drift (h : H.IsStage o r) : TwistedSequence Z where
  toTwistedDiagram := H.stage o
  twists n := (H.shift (r n)).twist
  connected_supports n := (H.shift (r n)).connected_support
  frees_below n := (H.shift (r n)).free_below
  eventually_eq R := (h R).mono fun _ hn z hz => congrFun (hn z hz)

end TwistedDiagram

end BorderedFloer.Isotopy
