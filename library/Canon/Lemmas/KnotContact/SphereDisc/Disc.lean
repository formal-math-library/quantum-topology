/-
Holomorphic discs in the cotangent bundle of the sphere.
-/
import Canon.Lemmas.KnotContact.SphereDisc.Basic
import Canon.Lemmas.KnotContact.SphereDisc.Glue

/-!
# Discs in the cotangent bundle of the sphere

A disc has its boundary on the image of the unit conormal lift of a knot or a link, and the boundary
lifts to it.  At the punctures it tends to double points of the image, that is, to Reeb chords.

## Main definitions

* `KnotContact.IsSphereDisc Λ j x u lift a ℓ`: the discs for the almost complex structure `j` with
  boundary on the image of `Λ`.
* `KnotContact.SphereDisc K j`: those for a knot.
* `KnotContact.SphereDisc.IsRegular`: regular discs.
-/

open Set Filter Topology
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

open Compactness

/-- The map `u` is a holomorphic disc in the cotangent bundle of the sphere, for the almost complex
structure `j`, with the negative punctures `x` and one positive puncture, at infinity.  The boundary
lifts to the continuous map `lift` to `Λ`, and at the end `e` the disc tends exponentially to the
double point under the Reeb chord of length `ℓ e` that begins at `a e`. -/
structure IsSphereDisc (Λ : Set Phase) (j : Phase → Phase →L[ℝ] Phase) {k : ℕ} (x : Fin k → ℝ)
    (u : ℂ → Phase) (lift : ℝ → Phase) (a : Option (Fin k) → Phase) (ℓ : Option (Fin k) → ℝ) :
    Prop where
  strictMono : StrictMono x
  contDiffOn : ContDiffOn ℝ ∞ u (puncturedHalf x)
  mem : ∀ z ∈ puncturedHalf x, u z ∈ cotangentSphere
  holomorphic : ∀ z ∈ puncturedHalf x,
    fderivWithin ℝ u upperHalf z 1 + j (u z) (fderivWithin ℝ u upperHalf z I) = 0
  lift_mem : ∀ s, (∀ i, s ≠ x i) → lift s ∈ Λ
  orientedLine_lift : ∀ s, (∀ i, s ≠ x i) → orientedLine (lift s) = u s
  continuousAt_lift : ∀ s, (∀ i, s ≠ x i) → ContinuousAt lift s
  start_mem : ∀ e, a e ∈ Λ
  finish_mem : ∀ e, reebFlow (ℓ e) (a e) ∈ Λ
  length_pos : ∀ e, 0 < ℓ e
  lift_right : ∀ e : Option (Fin k), Tendsto lift (e.elim atTop fun i => 𝓝[>] x i) (𝓝 (a e))
  lift_left : ∀ e : Option (Fin k), Tendsto lift (e.elim atBot fun i => 𝓝[<] x i)
    (𝓝 (reebFlow (ℓ e) (a e)))
  decay : ∀ e, IsExpDecaying (endSign e) fun w => u (endPoint x e w) - orientedLine (a e)

/-- A holomorphic disc in the cotangent bundle of the sphere, for the almost complex structure `j`,
with one positive puncture, at infinity.  The boundary lifts to a continuous map to the unit
conormal lift of the knot, and at the punctures the disc tends to double points, exponentially. -/
structure SphereDisc (K : SpaceKnot) (j : Phase → Phase →L[ℝ] Phase) where
  /-- The number of negative punctures. -/
  arity : ℕ
  /-- The negative punctures. -/
  puncture : Fin arity → ℝ
  /-- They are listed along the boundary. -/
  puncture_strictMono : StrictMono puncture
  /-- The map. -/
  toFun : ℂ → Phase
  /-- The lift of its boundary values. -/
  lift : ℝ → Phase
  /-- The chord over the double point at the positive puncture. -/
  positive : ReebChord K
  /-- The chords over the double points at the negative punctures. -/
  negative : Fin arity → ReebChord K
  /-- The map is smooth up to the boundary. -/
  contDiffOn : ContDiffOn ℝ ∞ toFun (puncturedHalf puncture)
  /-- Its values are in the cotangent bundle of the sphere. -/
  mem : ∀ z ∈ puncturedHalf puncture, toFun z ∈ cotangentSphere
  /-- It is holomorphic. -/
  holomorphic : ∀ z ∈ puncturedHalf puncture,
    fderivWithin ℝ toFun upperHalf z 1 + j (toFun z) (fderivWithin ℝ toFun upperHalf z I) = 0
  /-- The lift is to the unit conormal lift of the knot. -/
  lift_mem : ∀ s, (∀ i, s ≠ puncture i) → lift s ∈ unitConormal K
  /-- It lifts the boundary values. -/
  orientedLine_lift : ∀ s, (∀ i, s ≠ puncture i) → orientedLine (lift s) = toFun s
  /-- It is continuous. -/
  continuousAt_lift : ∀ s, (∀ i, s ≠ puncture i) → ContinuousAt lift s
  /-- Just before infinity it is near the start of the positive chord. -/
  lift_atTop : Tendsto lift atTop (𝓝 positive.start)
  /-- Just after infinity it is near the end of the positive chord. -/
  lift_atBot : Tendsto lift atBot (𝓝 positive.finish)
  /-- Just after a negative puncture it is near the start of the chord there. -/
  lift_right : ∀ i, Tendsto lift (𝓝[>] puncture i) (𝓝 (negative i).start)
  /-- Just before a negative puncture it is near the end of the chord there. -/
  lift_left : ∀ i, Tendsto lift (𝓝[<] puncture i) (𝓝 (negative i).finish)
  /-- At infinity the map tends exponentially to the double point. -/
  decay_positive : IsExpDecaying 1 fun w => toFun (Complex.exp w) - orientedLine positive.start
  /-- So it does at the negative punctures. -/
  decay_negative : ∀ i, IsExpDecaying (-1) fun w =>
    toFun (puncture i + Complex.exp w) - orientedLine (negative i).start

namespace SphereDisc

variable {K : SpaceKnot} {j : Phase → Phase →L[ℝ] Phase}

/-- A regular disc: its linearised equation is onto. -/
def IsRegular (D : SphereDisc K j) : Prop :=
  IsSphereRegular (fun s => sheetTangent (coneFrame K) (D.lift s)) j D.puncture D.toFun

variable (D : SphereDisc K j)

/-- The chord at an end; `none` is infinity. -/
def chord (e : Option (Fin D.arity)) : ReebChord K :=
  e.elim D.positive D.negative

theorem isSphereDisc : IsSphereDisc (unitConormal K) j D.puncture D.toFun D.lift
    (fun e => (D.chord e).start) fun e => (D.chord e).length where
  strictMono := D.puncture_strictMono
  contDiffOn := D.contDiffOn
  mem := D.mem
  holomorphic := D.holomorphic
  lift_mem := D.lift_mem
  orientedLine_lift := D.orientedLine_lift
  continuousAt_lift := D.continuousAt_lift
  start_mem e := (D.chord e).start_mem
  finish_mem e := (D.chord e).finish_mem
  length_pos e := (D.chord e).length_pos
  lift_right e := by
    cases e
    exacts [D.lift_atTop, D.lift_right _]
  lift_left e := by
    cases e
    exacts [D.lift_atBot, D.lift_left _]
  decay e := by
    cases e with
    | none =>
      rw [endPoint_none]
      exact D.decay_positive
    | some i => exact D.decay_negative i

end SphereDisc

end KnotContact

end
