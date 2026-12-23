/-
The steps with triangle maps between the diagrams of a table of systems.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.OneSurface.SystemTable
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StepVectors

/-!
# Steps of a table

A change of the lower or the upper system of a pair in a table is a step with a triangle map, if the
two systems are equivalent and the triple is admissible for the pairings of a `Spin^c` structure.

## Main definitions

* `OneSurface.SystemTable.upperStep`, `OneSurface.SystemTable.lowerStep`: the steps.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality.OneSurface.SystemTable

variable {X : BasedThreeManifold} {N : ℕ} {T : SystemTable X N}
  (Δ : MultiAnalyticData T.multiDiagram) {i j l : Fin N} {f : Flavour} {s : X.SpinClass}

/-- **The step of a change of the upper system.** -/
abbrev upperStep (hi : T.IsLower i) (hj : ¬T.IsLower j) (hl : ¬T.IsLower l) (hjl : j ≠ l)
    (heq : AreEquivalentFamilies T.basepoint (T.curve j) (T.curve l))
    (hadm : IsAdmissibleForPairings (T.lowerBody ∩ T.upperBody) (T.circles i) (T.circles j)
      (T.circles l) (T.inclusion T.basepoint) (T.pairing s i j) (fun _ k => k = 0)
      (T.pairing s i l) f)
    {J J' : T.multiDiagram.PathOn}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J)
    (hJ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J') :
    UpperTriangleStep f s (record Δ hi hj) J (record Δ hi hl) J' where
  toTripleData := triangleData Δ hi hj (ne_of_isLower hi hl) hjl
  surfaceEquiv := Homeomorph.refl _
  holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
  bodies_eq := ⟨rfl, rfl⟩
  inclusion_eq := ⟨rfl, rfl⟩
  lower_eq := rfl
  upper_eq := rfl
  isEquivalent := heq
  isAdmissible := TripleData.exists_isAdmissible_upper _ heq
    (T.isDiagram i l hi hl).isPointed hadm
  output := J'
  intertwines := intertwinesPaths_id J'
  isNearlySymmetric := ⟨hJ, hJ'⟩

/-- **The step of a change of the lower system.** -/
abbrev lowerStep (hi : T.IsLower i) (hl : T.IsLower l) (hj : ¬T.IsLower j) (hil : i ≠ l)
    (heq : AreEquivalentFamilies T.basepoint (T.curve i) (T.curve l))
    (hadm : IsAdmissibleForPairings (T.lowerBody ∩ T.upperBody) (T.circles l) (T.circles i)
      (T.circles j) (T.inclusion T.basepoint) (fun _ k => k = 0) (T.pairing s i j)
      (T.pairing s l j) f)
    {J J' : T.multiDiagram.PathOn}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J)
    (hJ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J') :
    LowerTriangleStep f s (record Δ hi hj) J (record Δ hl hj) J' where
  toTripleData := triangleData Δ hi hj hil (ne_of_isLower hl hj).symm
  surfaceEquiv := Homeomorph.refl _
  holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
  bodies_eq := ⟨rfl, rfl⟩
  inclusion_eq := ⟨rfl, rfl⟩
  lower_eq := rfl
  upper_eq := rfl
  isEquivalent := heq
  isAdmissible := TripleData.exists_isAdmissible_lower _ heq
    (T.isDiagram l j hl hj).isPointed hadm
  output := J'
  intertwines := intertwinesPaths_id J'
  isNearlySymmetric := ⟨hJ, hJ'⟩

end FurtherTheory.FloerNaturality.OneSurface.SystemTable

end
