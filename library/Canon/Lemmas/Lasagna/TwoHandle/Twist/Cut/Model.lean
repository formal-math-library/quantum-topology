/-
The model of a tube between two flat sheets in the unit ball.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Fields
import Canon.Lemmas.Lasagna.TwoHandle.Twist.NeckProfiles
import Canon.Lemmas.Lasagna.TwoHandle.Value

/-!
# The model of the cut

In the unit ball, with coordinates `(x, w, h)`, the zeros of `1 - R (4x) - τ f(w)` at height
`h = 0`, with `f = 1 - 4‖w‖²` near the middle, are the flat discs `x = ±3/8` joined by a tube
when `R` is the tube profile and `τ = 1`, and these discs alone when `τ = 0`.  The field has given
constant values on the two sides, away from the tube; near the unit sphere it is shifted along the
sheet so as to be tangent to the sphere where the sheet meets it.

## Main definitions

* `Lasagna.TwistModel.modelFn R τ`, `Lasagna.TwistModel.modelField θ v`: sheet and field.
* `Lasagna.TwistModel.rimShift v`: the field plus this shift is tangent to the sphere at the rim.
* `Lasagna.TwistModel.ModelCut A`: the value of the tube is a combination of values of the two
  discs with a ball on each.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna.TwistModel

universe v w

open LevelSheet

/-- The coordinates of `ℝ⁴` in the model: the plane `w` and the line with the height. -/
def modelCoord : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight (EuclideanSpace.single 0 1) +
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight (EuclideanSpace.single 1 1) +
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight (EuclideanSpace.single 2 1) +
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight (EuclideanSpace.single 3 1)

/-- The function of the model. -/
def modelFn (R : ℝ → ℝ) (τ : ℝ) (q : Slice) : ℝ :=
  1 - R (4 * q.2) - τ * capFun (1 - 4 * ‖q.1‖ ^ 2)

/-- The part of the sheet in the unit ball, as a set of the slice. -/
def modelWindow (R : ℝ → ℝ) (τ : ℝ) : Set Slice :=
  {q | modelFn R τ q = 0 ∧ ‖modelCoord (lift q)‖ ≤ 1}

/-- The sheet in the unit ball. -/
def modelSheet (R : ℝ → ℝ) (τ : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  modelCoord '' (lift '' modelWindow R τ)

/-- Its positive bases. -/
def modelFrames (R : ℝ → ℝ) (τ : ℝ) :
    Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) modelCoord)
    (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) modelCoord) '' levelFrames (modelFn R τ) (modelWindow R τ)

/-- The angle along the tube: `θ false` at `x = -3/8`, `θ true` at `x = 3/8`. -/
def modelAngle (θ : Bool → ℝ) (q : Slice) : ℝ :=
  (1 / 2 + 4 / 3 * q.2) * θ true + (1 / 2 - 4 / 3 * q.2) * θ false

/-- The values of the two sides, continued to all `x`. -/
def sideVec (v : Bool → ℂ) (x : ℝ) : ℂ :=
  (1 / 2 + 4 / 3 * x) • v true + (1 / 2 - 4 / 3 * x) • v false

/-- The field: of the given angle on the tube, and the given values on the sides from
`‖w‖² = 3/10` on. -/
def modelField (θ : Bool → ℝ) (v : Bool → ℂ) (q : Slice) : ℂ × ℂ :=
  (1 - rise (1 / 4) (1 / 20) (‖q.1‖ ^ 2)) •
      turnVector (modelFn tubeProfile 1) (modelAngle θ) q +
    rise (1 / 4) (1 / 20) (‖q.1‖ ^ 2) • ((0 : ℂ), sideVec v q.2)

/-- The correction along the sheet which makes the values of the sides tangent to the unit sphere
at the rim `‖w‖² = 55/64`, none up to `‖w‖² = 3/10`. -/
def rimShift (v : Bool → ℂ) (q : Slice) : ℂ × ℂ :=
  ((-(64 / 55 * rise (3 / 10) (1 / 2) (‖q.1‖ ^ 2) * q.2 * (sideVec v q.2).re)) • q.1, (0 : ℂ))

/-- The vectors `v` have the angles `θ` on the two sides. -/
def HasSideAngles (θ : Bool → ℝ) (v : Bool → ℂ) : Prop :=
  ∀ b : Bool, ∃ c : ℝ, 0 < c ∧
    (⟨(if b then -8 else 8) * (v b).re, (v b).im⟩ : ℂ) = c • angleDir (θ b)

/-- **The cut of the model**: for values of given angles on the sides, the tube is a diagram
without balls whose value is a combination of the values of one diagram of the two discs, each
with a ball meeting it in a flat disc along the round unknot. -/
def ModelCut {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) : Prop :=
  ∀ (θ : Bool → ℝ) (v : Bool → ℂ), HasSideAngles θ v →
    ∃ (K : SphereLink) (W : Diagram (fun e : Empty => (e.elim : SphereLink)) K)
      (P : Diagram (fun _ : Bool => roundUnknot) K),
      W.surface.carrier = modelSheet tubeProfile 1 ∧
      W.surface.frames = modelFrames tubeProfile 1 ∧
      W.surface.normal = (fun q => (⟨modelCoord (lift q),
        modelCoord (modelField θ v q + rimShift v q)⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' modelWindow tubeProfile 1 ∧
      (∀ b, (P.ball b).image ⊆ {y | if b then 0 < y 0 else y 0 < 0}) ∧
      (∀ b, (P.ball b).image ∩ modelSheet capProfile 0 = (P.ball b).toFun '' flatDisc) ∧
      P.surface.carrier =
        modelSheet capProfile 0 \ ⋃ b, (P.ball b).toFun '' Metric.ball 0 1 ∧
      P.surface.frames = {x | x ∈ modelFrames capProfile 0 ∧
        x.1.proj ∉ ⋃ b, (P.ball b).toFun '' Metric.ball 0 1} ∧
      P.surface.normal = {x | x ∈ (fun q : Slice => (⟨modelCoord (lift q),
        modelCoord (((0 : ℂ), v (decide (0 < q.2))) + rimShift v q)⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' modelWindow capProfile 0 ∧
        x.proj ∉ ⋃ b, (P.ball b).toFun '' Metric.ball 0 1} ∧
      ∃ (n : ℕ) (c : Fin n → R) (d : Fin n → Bool → ℤ × ℤ)
        (z : ∀ i b, A.space roundUnknot (d i b)),
        DirectSum.of (fun p => A.space K p) (W.surface.degree N fun e : Empty => e.elim)
            (A.evaluate W (fun e : Empty => e.elim) fun e => e.elim) =
          ∑ i, c i • DirectSum.of (fun p => A.space K p) (P.surface.degree N (d i))
            (A.evaluate P (d i) (z i))

end Lasagna.TwistModel

end
