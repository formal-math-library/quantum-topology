/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LineFactor
import Canon.Lemmas.KTheory.Banach.TensorAssoc

/-!
# Exterior products with classes of scalar functions

A class of scalar functions on the one-point compactification of a space multiplies the classes
over an algebra `R` to classes over the functions with values in `R`.  As products of three
classes are associative, on a product of the line of a character with a space the exterior
product with the class of an extended symbol is multiplication by the Bott element after the
exterior product with the class of the symbol.

## Main results

* `KTheory.exteriorMul`: the exterior product with classes of scalar functions.
* `KTheory.IsProperSymbol.exteriorMul_lineSymbol`: the exterior product with an extended symbol.
-/

open Filter Matrix Topology
open scoped OnePoint Kronecker

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

section Exterior

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (σ : G →* (R →ₐ[ℂ] R))
  (hσ : ∀ g, Continuous (σ g))

variable (X) in
omit [TopologicalSpace G] in
/-- Functions with scalar values and constants form a commuting pair. -/
theorem isCommutingPair_scalarFun :
    IsCommutingPair (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ
      (onePointAction X σ hσ) (scalarFun R X) (constAlgHom (X := X)) where
  commute _ _ := ContinuousMap.ext fun _ => Algebra.commutes _ _
  equivariant_left g _ := ContinuousMap.ext fun _ => ((σ g).commutes _).symm
  equivariant_right g r := const_onePointAction σ hσ g r

variable (X) in
/-- The exterior product with classes of scalar functions. -/
noncomputable def exteriorMul :
    equivariantK0 (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) →+
      equivariantK0 σ →+ equivariantK0 (onePointAction X σ hσ) :=
  k0Product (isCommutingPair_scalarFun X σ hσ)

end Exterior

section Line

variable (χ : G →ₜ* Circle) {X : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X] [LocallyCompactSpace X] {R : Type*} [NormedRing R]
  [NormedAlgebra ℂ R] (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g)) {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ}
  {π : G →* Matrix κ κ ℂ} {m : X → Matrix κ ι ℂ} {q : X → ℝ}

/-- The exterior product with the class of an extended symbol, pulled back to functions of two
variables, is the product with the Bott element of the exterior product with the class of the
symbol. -/
theorem IsProperSymbol.exteriorMul_lineSymbol (hm : IsProperSymbol ρ π m q) (hρ : Continuous ρ)
    (hπ : Continuous π) (y : equivariantK0 σ) :
    equivariantK0.map (collapseCurry (WeightLine χ) X)
        (collapseCurry_onePointAction (WeightLine χ) X σ hσ)
        (exteriorMul (WeightLine χ × X) σ hσ ((hm.lineSymbol χ).symbolClass
          (continuous_blockRep hρ (continuous_charTwist χ hπ))
          (continuous_blockRep (continuous_charTwist χ hρ) hπ)) y) =
      bottMul χ (onePointAction X σ hσ) (continuous_onePointAction X σ hσ)
        (exteriorMul X σ hσ (hm.symbolClass hρ hπ) y) := by
  set s₀ : G →* (C(OnePoint X, ℂ) →ₐ[ℂ] C(OnePoint X, ℂ)) :=
    onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  set hs₀ : ∀ g, Continuous (s₀ g) :=
    continuous_onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  set f : C(OnePoint (WeightLine χ), C(OnePoint X, ℂ)) →ₐ[ℂ]
      C(OnePoint (WeightLine χ), C(OnePoint X, R)) :=
    (scalarFun R X).compLeftContinuous ℂ (ContinuousMap.continuous_postcomp _)
  set g : R →ₐ[ℂ] C(OnePoint (WeightLine χ), C(OnePoint X, R)) :=
    (constAlgHom (X := WeightLine χ)).comp (constAlgHom (X := X))
  have h₂ : IsCommutingPair (lineValuesAction χ s₀ hs₀) σ
      (lineValuesAction χ (onePointAction X σ hσ) (continuous_onePointAction X σ hσ)) f g := by
    refine ⟨fun _ _ => ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => Algebra.commutes _ _,
      fun x _ => ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => ((σ x).commutes _).symm,
      fun x r => ?_⟩
    ext a b
    simp [g]
  have hq := collapseCurry_onePointAction (WeightLine χ) X σ hσ
  have h' : IsCommutingPair
      (onePointAction (WeightLine χ × X) (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ
      (lineValuesAction χ (onePointAction X σ hσ) (continuous_onePointAction X σ hσ))
      ((collapseCurry (WeightLine χ) X).comp (scalarFun R (WeightLine χ × X)))
      ((collapseCurry (WeightLine χ) X).comp (constAlgHom (X := WeightLine χ × X))) :=
    ⟨fun a b => ((isCommutingPair_scalarFun _ σ hσ).commute a b).map (collapseCurry _ _),
      fun x a => (congrArg _ ((isCommutingPair_scalarFun _ σ hσ).equivariant_left x a)).trans
        (hq x _),
      fun x b => (congrArg _ ((isCommutingPair_scalarFun _ σ hσ).equivariant_right x b)).trans
        (hq x _)⟩
  have hf : (collapseCurry (WeightLine χ) X).comp (scalarFun R (WeightLine χ × X)) =
      f.comp (collapseCurry (WeightLine χ) X) :=
    AlgHom.ext fun _ => ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl
  have hg : (collapseCurry (WeightLine χ) X).comp (constAlgHom (X := WeightLine χ × X)) =
      g.comp (AlgHom.id ℂ R) :=
    AlgHom.ext fun _ => ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl
  have h'' : IsCommutingPair
      (onePointAction (WeightLine χ × X) (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ
      (lineValuesAction χ (onePointAction X σ hσ) (continuous_onePointAction X σ hσ))
      (f.comp (collapseCurry (WeightLine χ) X)) (g.comp (AlgHom.id ℂ R)) := by
    rw [← hf, ← hg]
    exact h'
  rw [exteriorMul, map_k0Product (isCommutingPair_scalarFun _ σ hσ) _ hq h',
    k0Product_congr hf hg h' h'',
    ← k0Product_map h₂ _ (collapseCurry_onePointAction (WeightLine χ) X
      (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) (AlgHom.id ℂ R) (fun _ _ => rfl) h'',
    hm.map_symbolClass_lineSymbol χ hρ hπ, k0_map_id (σ := σ) fun _ _ => rfl, bottMul, bottMul, exteriorMul]
  exact k0Product_assoc (isCommutingPair_line χ s₀ hs₀) (isCommutingPair_scalarFun X σ hσ) h₂
    (isCommutingPair_line χ (onePointAction X σ hσ) (continuous_onePointAction X σ hσ))
    (fun a => ContinuousMap.ext fun z => ContinuousMap.ext fun w => rfl)
    (fun b => ContinuousMap.ext fun z => ContinuousMap.ext fun w => rfl)
    (fun c => rfl) _ _ y

end Line

end KTheory
