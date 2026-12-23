/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.Overlap
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Point
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists

/-!
# The points of a chart of a curve

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.infinite_point`: the first chart has infinitely many
  points.
-/

universe u

open CategoryTheory AlgebraicGeometry

/-- The first chart of a curve has infinitely many points. -/
theorem ClassicalLanglands.Picard.TwoChartCover.infinite_point {k : Type u} [Field k]
    [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (C : TwoChartCover X.hom) : Infinite (C.toTwoChartCurve.A₀ →ₐ[k] k) := by
  let D := C.toTwoChartCurve.swap
  let := D.i₁.toRingHom.toAlgebra
  have := D.isLocalization₁
  have : IsScalarTower k D.A₁ D.A := .of_algebraMap_eq fun c ↦ (D.i₁.commutes c).symm
  have := D.infinite_point
  exact .of_injective (fun e : D.A →ₐ[k] k ↦ e.comp D.i₁) fun e e' h ↦
    IsLocalization.algHom_ext (.powers D.s) h
