/-
Diagrams whose two systems of circles agree but for one pair that crosses once.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Systems

/-!
# Crossed systems

A connected sum of copies of `S² × S¹` has a diagram whose upper circles are the lower ones, except
for one pair of circles, which is that of the diagram of genus one of the three-sphere and crosses
once.

## Main definitions

* `FurtherNotions.KnotFloer.CrossesOnceAt i γ γ'`: two families that agree but for a pair of circles
  which crosses once.
* `FurtherNotions.KnotFloer.HasCrossedSystems D`: isotopies and handleslides lead from the circles of
  the diagram to two such systems.
-/

open Set FloerAnalysis FloerAnalysis.MOV
open HeegaardFloer (velocity)

namespace FurtherNotions.KnotFloer

/-- The families `γ` and `γ'` agree but for the circles of the index `i`, which cross in one
point. -/
structure CrossesOnceAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ} (i : Fin n)
    (γ γ' : Fin n → Circle → X) : Prop where
  eq_of_ne : ∀ j, j ≠ i → γ' j = γ j
  exists_inter_eq : ∃ p, range (γ i) ∩ range (γ' i) = {p}
  transverse : ∀ s t, γ i s = γ' i t →
    ((starRingEnd ℂ) (velocity (γ i) s) * velocity (γ' i) t).im ≠ 0

/-- Isotopies and handleslides off the basepoints lead from the lower and the upper circles of the
diagram to two systems that agree but for a pair of circles which crosses once. -/
def HasCrossedSystems (D : PointedDiagram) : Prop :=
  ∃ (γ γ' : Fin D.d → Circle → D.Surface) (i : Fin D.d), SystemsJoined (range D.w) D.lower γ ∧
    SystemsJoined (range D.w) D.upper γ' ∧ CrossesOnceAt i γ γ'

end FurtherNotions.KnotFloer
