/-
Curves over larger algebraically closed fields.
-/
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Curves over larger fields

A smooth projective curve over an algebraically closed field is one over each larger algebraically
closed field.

## Main results

* `FurtherNotions.SemistableBundles.isSmoothProjectiveCurve_snd`
-/

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands AlgebraicSet

namespace FurtherNotions.SemistableBundles

variable {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

/-- The curve `X` over a larger algebraically closed field. -/
instance isSmoothProjectiveCurve_snd (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) :
    IsSmoothProjectiveCurve (snd X (Over.mk b)).left := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective b
  let := ψ.hom.toAlgebra
  have := CurveBridge.isIntegral X.hom
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  obtain ⟨t, ht⟩ := CurveField.exists_transcendental (k := k) (K := X.left.functionField)
  obtain ⟨C, -⟩ := Picard.exists_twoChartCover X.hom ht
  exact C.isSmoothProjectiveCurve_snd K

instance [Algebra k K] : IsSmoothProjectiveCurve
    (snd X ((Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of k)))).left :=
  isSmoothProjectiveCurve_snd X (Spec (CommRingCat.of K) ↘ Spec (CommRingCat.of k))

end FurtherNotions.SemistableBundles
