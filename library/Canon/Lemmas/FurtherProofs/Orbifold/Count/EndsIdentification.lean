/-
The ends of a four-orbifold which is identified with another one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.PushedEnds

/-!
# Ends and identifications

An identification of two four-orbifolds with bundles, defined everywhere and onto, carries the ends
of one of them to ends of the other.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.carry`: the ends carried along.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {X₁ : Type*} [TopologicalSpace X₁]
  [OrbifoldSpace I₁ X₁] {T₁ : MetricFrame I₁ X₁ 4} {F₁ : QuaternionBundle T₁}
  {j : OpenPartialHomeomorph X X₁} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The ends of a four-orbifold as ends of another one which is identified with it. -/
def Ends.carry (W : F.Ends N ε) (hj : F.toMetricBundle.IsIdentification F₁.toMetricBundle j)
    (hs : j.source = univ) (ht : j.target = univ) : F₁.Ends N ε where
  endAt k :=
    { map := (W.endAt k).map.trans j
      mem_source_map p := (and_iff_left (hs.symm ▸ mem_univ _)).trans ((W.endAt k).mem_source_map p)
      isIdentification := (W.endAt k).isIdentification.trans hj }
  sign_mul_self := W.sign_mul_self
  time := W.time ∘ j.symm
  isEndSystem := W.isEndSystem.push hj.toIsIdentification hs ht

end FurtherProofs.Orbifold.QuaternionBundle
