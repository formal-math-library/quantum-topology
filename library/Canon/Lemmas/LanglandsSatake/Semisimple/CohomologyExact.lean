/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyLevel
import Canon.Lemmas.LanglandsSatake.Semisimple.PointPushforwardExact

/-!
# Cohomology on the Satake category is exact and faithful

For fundamental classes cohomology on the Satake category is finite dimensional, faithful and
exact: it is the total pushforward to the point at the levels, which is so on Satake modules by
the splitting into weights. Semisimplicity is not used.

## Main results

* `LanglandsSatake.finite_cohomology`, `LanglandsSatake.faithful_cohomology`,
  `LanglandsSatake.exact_cohomology`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
include hG hγ

/-- **Cohomology is finite dimensional.** -/
theorem finite_cohomology (A : ρ.SatakeCategory P) :
    _root_.Module.Finite k ((ρ.cohomology P γ).obj A) :=
  finite_cohomology_of_levels P ρ γ hγ
    (fun n _ hM => finite_totalPointPushforward hG P ρ n hM) A

/-- **Cohomology is faithful.** -/
theorem faithful_cohomology : (ρ.cohomology P γ).Faithful :=
  faithful_cohomology_of_levels P ρ γ hγ
    fun n _ _ f hM hN h => eq_zero_of_totalPointPushforward_map hG P ρ n hM hN f h

/-- **Cohomology is exact.** -/
theorem exact_cohomology :
    PreservesFiniteLimits (ρ.cohomology P γ) ∧ PreservesFiniteColimits (ρ.cohomology P γ) :=
  exact_cohomology_of_levels P ρ γ hγ hG fun n _ hS h₁ h₂ h₃ =>
    ⟨injective_totalPointPushforward hG P ρ n hS h₁ h₂ h₃,
      exact_totalPointPushforward ρ n hS,
      surjective_totalPointPushforward hG P ρ n hS h₁ h₂ h₃⟩

end LanglandsSatake

end
