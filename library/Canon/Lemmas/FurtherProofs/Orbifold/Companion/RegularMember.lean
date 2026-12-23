/-
Solutions for parameters near one with regular solutions, on a four-orbifold with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Along
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Correspondence
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.InnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.StratumExtension

/-!
# Families with a regular member

If the equations of a family are regular for one parameter, on all bundles which are the same near a
closed set, then solutions of small dimension for parameters which tend to this one have limits
without bubbles.

## Main results

* `FurtherProofs.Orbifold.Family.IsRegularBelow.hasDimensionsBelow_singleton`: the dimensions of
  the solutions for one parameter.
* `FurtherProofs.Orbifold.Family.IsRegularBelow.hasInnerLimits`: **limits without bubbles**.
-/

open scoped Manifold
open Set Module

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {C : Set M}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Finite κ] {ε : κ → ℝ}
  {N : κ → SliceDatum J} {W : F.Ends N ε} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {l₀ : Λ} (hr : (P.member l₀).IsRegularBelow W C univ 0)
  (hN : ∀ k, (N k).IsMorse) (hP : P.IsCylindrical W) (hPC : P.IsWithin C)
include hr hN hP hPC

/-- **The dimensions for one parameter** at which the solutions are regular. -/
theorem Family.IsRegularBelow.hasDimensionsBelow_singleton :
    P.HasDimensionsBelow W C {l₀} (finrank ℝ Λ) where
  isClosed := hr.isClosed
  mem := hr.mem
  isWithin := hPC
  hasDimensionsFrom h := by
    have hP' := hP.carry_of_isRelative h hr.isClosed hPC hr.mem
    refine hasDimensionsFrom_of_single hN ⟨fun _ => hP'.isStraight l₀, hP'.isAdapted,
      hP'.exists_isLocalOver⟩ ?_
    rw [sub_self]
    exact (hr.hasDimensionsBelow (by norm_num)).hasDimensionsFrom h

variable [SigmaCompactSpace M] {ν : ℕ}

/-- **Limits without bubbles** for parameters which tend to one with regular solutions. -/
theorem Family.IsRegularBelow.hasInnerLimits (hν : HasIndexStep ν I M)
    (hM : OrbifoldSpace.IsSharp I M) (hM' : ∀ x : M, HasSignChart 4 I x)
    (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hWC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y) :
    P.HasInnerLimits W {l₀} (ν + finrank ℝ Λ) :=
  have (k : κ) := (hN k).connectedSpace
  (hr.hasDimensionsBelow_singleton hN hP hPC).hasRegluedDimensions.hasInnerLimits hν hP
    (fun k => (hN k).isRegular) hM hW
    (fun x hx => W.isEndSystem.hasOuterExtension_of_mem (fun U hU hxU => hWC U hU ⟨x, hxU, hx⟩)
      fun k => (W.endAt k).isIdentification) hI fun x _ => hM' x

end FurtherProofs.Orbifold
