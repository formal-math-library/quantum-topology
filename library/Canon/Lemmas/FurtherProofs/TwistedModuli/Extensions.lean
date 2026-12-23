/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Curve
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Extensions of a line bundle by a trivial bundle

Vector bundles on a curve in two charts are glued by invertible matrices over the overlap.  Those
glued by the identity with another last column are the extensions of a line bundle by a trivial
bundle.

## Main definitions

* `TwistedModuli.IsEquivalent`: matrices that glue isomorphic bundles.
* `TwistedModuli.globalSections`, `TwistedModuli.IsGenerated`: the sections of a bundle.
* `TwistedModuli.familyMatrix`: the extensions of a line bundle, as a family over a vector space.
-/

open Matrix ClassicalLanglands.Picard

namespace TwistedModuli

universe u

section

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The gluing matrix of an extension of a line bundle by a trivial bundle: the identity but for the
last column, which consists of the class `c` of the extension and the gluing function `τ` of the
line bundle. -/
def extensionMatrix (τ : R) (c : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R).updateCol (Fin.last m) (Fin.snoc c τ)

theorem det_extensionMatrix (τ : R) (c : Fin m → R) : (extensionMatrix τ c).det = τ := by
  rw [extensionMatrix, ← cramer_apply, cramer_one]
  simp

end

variable {k : Type u} [Field k] {C : TwoChartCurve k} {m N : ℕ}

/-- Two matrices glue isomorphic bundles. -/
def IsEquivalent (M M' : Matrix (Fin m) (Fin m) C.A) : Prop :=
  ∃ (u₀ : GL (Fin m) C.A₀) (u₁ : GL (Fin m) C.A₁), M * u₁.1.map C.i₁ = u₀.1.map C.i₀ * M'

/-- The global sections of the bundle glued by `M`. -/
def globalSections (M : Matrix (Fin m) (Fin m) C.A) :
    Submodule k ((Fin m → C.A₀) × (Fin m → C.A₁)) :=
  LinearMap.ker ((C.i₀.toLinearMap.compLeft (Fin m)).comp (LinearMap.fst k _ _) -
    (M.mulVecLin.restrictScalars k).comp
      ((C.i₁.toLinearMap.compLeft (Fin m)).comp (LinearMap.snd k _ _)))

theorem mem_globalSections {M : Matrix (Fin m) (Fin m) C.A}
    {s : (Fin m → C.A₀) × (Fin m → C.A₁)} :
    s ∈ globalSections M ↔ C.i₀ ∘ s.1 = M *ᵥ (C.i₁ ∘ s.2) := by
  rw [globalSections, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- The global sections generate the bundle glued by `M` at every point. -/
def IsGenerated (M : Matrix (Fin m) (Fin m) C.A) : Prop :=
  (∀ (x : C.A₀ →ₐ[k] k) (u : Fin m → k), ∃ s ∈ globalSections M, x ∘ s.1 = u) ∧
    ∀ (x : C.A₁ →ₐ[k] k) (u : Fin m → k), ∃ s ∈ globalSections M, x ∘ s.2 = u

/-- The functions `w` are a basis of a complement of the functions that come from the charts, for
the bundle glued by `τ⁻¹`. -/
def IsComplementBasis (τ : C.A) (w : Fin N → C.A) : Prop :=
  ∀ a : C.A, ∃! x : Fin N → k, ∃ a₀ a₁, a = ∑ i, x i • w i + C.i₁ a₁ + τ * C.i₀ a₀

/-- The gluing matrix of the extension with the coordinates `v`. -/
def familyMatrix (τ : C.A) (w : Fin N → C.A) (v : Fin m × Fin N → k) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) C.A :=
  extensionMatrix τ fun i => ∑ l, v (i, l) • w l

end TwistedModuli
