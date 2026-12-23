/-
The functional of the Chern–Simons cocycle as a Wess–Zumino term.
-/
import Canon.Geometry.Manifold.LieGroup.WessZumino
import Canon.Lemmas.FurtherNotions.ChernSimonsLine.Cocycle

/-!
# The functional of the cocycle and the Wess–Zumino term

The form `-⅙ ⟨θ ∧ [θ ∧ θ]⟩` of a compact simply connected group is the Wess–Zumino three-form of
`-8π² ⟨ , ⟩`, so the functional `W_Y` of the Chern–Simons cocycle is the Wess–Zumino term of level
one of that form.

## Main results

* `FurtherNotions.ChernSimonsLine.wessZumino_eq_simplyConnectedWessZuminoTerm`: the two functionals
  agree.
-/

open Manifold LieGroup FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.ChernSimonsLine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The form `-⅙ ⟨θ ∧ [θ ∧ θ]⟩` is the Wess–Zumino three-form of `-8π² ⟨ , ⟩`. -/
theorem form_eq_wessZuminoThreeForm (P : InvariantQuadraticForm I G) :
    form P = (-(8 * Real.pi ^ 2) • P).wessZuminoThreeForm := by
  have h : (-(8 * Real.pi ^ 2) • P).trCLM = -(8 * Real.pi ^ 2) • P.trCLM := rfl
  rw [form, InvariantQuadraticForm.wessZuminoThreeForm, InvariantQuadraticForm.wessZuminoThreeForm,
    h, smul_comm]
  exact congrArg (_ • ·) (funext fun g => (Gauge.wedgeOne_smul_bilin _ _ _ _ g).symm)

/-- **The functional is the Wess–Zumino term** of level one of the form `-8π² ⟨ , ⟩`. -/
theorem wessZumino_eq_simplyConnectedWessZuminoTerm [T2Space G] [CompactSpace G]
    [SimplyConnectedSpace G] {P : InvariantQuadraticForm I G}
    (hP : HasIntegralPeriods I (-(8 * Real.pi ^ 2) • P).wessZuminoThreeForm)
    {Y : BordismB.ClosedOrientedManifold 2} (g : C^∞⟮𝓡 2, Y.carrier; I, G⟯) :
    wessZumino P g = simplyConnectedWessZuminoTerm _ hP 1 Y.orientation g.contMDiff := by
  have : Fact (HasIntegralPeriods I (form P)) := ⟨form_eq_wessZuminoThreeForm P ▸ hP⟩
  let W := (WessZuminoFilling.nonempty_of_simplyConnected Y.orientation g.contMDiff).some
  rw [wessZumino_eq (y := ⟨W.cycle, W.isFundamentalCycle⟩)
    (W.boundary_chain.trans (one_nsmul _)), simplyConnectedWessZuminoTerm,
    ← form_eq_wessZuminoThreeForm, Int.cast_one, one_mul]

end FurtherNotions.ChernSimonsLine
