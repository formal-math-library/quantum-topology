/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.BottElement
import Canon.Lemmas.KTheory.Banach.SpaceAction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Exchanging two copies of the line of a character

On the functions of two variables in the line of a character the exchange of the variables is
homotopic to the identity through equivariant maps: with the half sum fixed, the half difference
is turned by the circle, and the turn by `-1` is the exchange.

## Main results

* `KTheory.AlgAction.exchangeHom`: the exchange of the two variables.
* `KTheory.AlgAction.k0Map_exchangeHom`: it induces the identity on equivariant `K_0`.
-/

open Filter
open scoped ZeroAtInfty Topology

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle)

/-- Half sums and half differences: the first is fixed by the circle and the second turned. -/
noncomputable def meanDifference :
    WeightLine χ × WeightLine χ ≃ₜ
      WeightLine (1 : Circle →ₜ* Circle) × WeightLine (ContinuousMonoidHom.id Circle) where
  toFun z :=
    ((WeightLine.toComplex _).symm ((WeightLine.toComplex χ z.1 + WeightLine.toComplex χ z.2) / 2),
      (WeightLine.toComplex _).symm
        ((WeightLine.toComplex χ z.1 - WeightLine.toComplex χ z.2) / 2))
  invFun w :=
    ((WeightLine.toComplex χ).symm (WeightLine.toComplex _ w.1 + WeightLine.toComplex _ w.2),
      (WeightLine.toComplex χ).symm (WeightLine.toComplex _ w.1 - WeightLine.toComplex _ w.2))
  left_inv z := Prod.ext ((WeightLine.toComplex χ).injective (by simp; ring))
    ((WeightLine.toComplex χ).injective (by simp; ring))
  right_inv w := Prod.ext ((WeightLine.toComplex _).injective (by simp))
    ((WeightLine.toComplex _).injective (by simp))
  continuous_toFun :=
    ((WeightLine.toComplex _).symm.continuous.comp
      ((((WeightLine.toComplex χ).continuous.comp continuous_fst).add
        ((WeightLine.toComplex χ).continuous.comp continuous_snd)).div_const 2)).prodMk
      ((WeightLine.toComplex _).symm.continuous.comp
      ((((WeightLine.toComplex χ).continuous.comp continuous_fst).sub
        ((WeightLine.toComplex χ).continuous.comp continuous_snd)).div_const 2))
  continuous_invFun :=
    ((WeightLine.toComplex χ).symm.continuous.comp
      (((WeightLine.toComplex _).continuous.comp continuous_fst).add
        ((WeightLine.toComplex _).continuous.comp continuous_snd))).prodMk
      ((WeightLine.toComplex χ).symm.continuous.comp
      (((WeightLine.toComplex _).continuous.comp continuous_fst).sub
        ((WeightLine.toComplex _).continuous.comp continuous_snd)))

/-- The turn of the half difference of two points. -/
noncomputable def pairTurn (c : Circle) :
    WeightLine χ × WeightLine χ ≃ₜ WeightLine χ × WeightLine χ :=
  (meanDifference χ).trans
    ((Homeomorph.smul c :
      WeightLine (1 : Circle →ₜ* Circle) × WeightLine (ContinuousMonoidHom.id Circle) ≃ₜ _).trans
        (meanDifference χ).symm)

/-- The turn by `1` is the identity. -/
theorem pairTurn_one (z : WeightLine χ × WeightLine χ) : pairTurn χ 1 z = z := by
  simp [pairTurn]

/-- The turn by `-1` is the exchange. -/
theorem pairTurn_neg_one (z : WeightLine χ × WeightLine χ) : pairTurn χ (-1) z = (z.2, z.1) := by
  refine Prod.ext ((WeightLine.toComplex χ).injective ?_)
    ((WeightLine.toComplex χ).injective ?_) <;>
  · simp [pairTurn, meanDifference]
    ring

/-- The turns commute with the diagonal action. -/
theorem pairTurn_smul (c : Circle) (g : G) (z : WeightLine χ × WeightLine χ) :
    pairTurn χ c (g • z) = g • pairTurn χ c z := by
  refine Prod.ext ((WeightLine.toComplex χ).injective ?_)
    ((WeightLine.toComplex χ).injective ?_) <;>
  · simp [pairTurn, meanDifference]
    ring

namespace AlgAction

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [NormedSpace ℂ A] in
/-- Composition with a proper map does not increase the norm. -/
theorem norm_comp_le (f : C₀(Y, A)) (φ : CocompactMap X Y) : ‖f.comp φ‖ ≤ ‖f‖ :=
  norm_zeroAtInfty_le (norm_nonneg f) fun x => norm_zeroAtInfty_apply_le f (φ x)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- Currying does not increase the norm. -/
theorem norm_curryZeroAtInfty_le (f : C₀(X × Y, A)) : ‖curryZeroAtInfty f‖ ≤ ‖f‖ :=
  norm_zeroAtInfty_le (norm_nonneg f) fun x => norm_zeroAtInfty_le (norm_nonneg f) fun y =>
    norm_zeroAtInfty_apply_le f (x, y)

/-- A turned function of two variables in the line. -/
noncomputable def turnHom (c : Circle) :
    C₀(WeightLine χ, C₀(WeightLine χ, A)) →ₙₐ[ℂ] C₀(WeightLine χ, C₀(WeightLine χ, A)) :=
  curryZeroAtInfty.comp
    ((ZeroAtInftyContinuousMap.compNonUnitalAlgHom (R := ℂ) (pairTurn χ c).toCocompactMap).comp
      uncurryZeroAtInfty)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The values of a turned function. -/
@[simp]
theorem turnHom_apply (c : Circle) (F : C₀(WeightLine χ, C₀(WeightLine χ, A)))
    (u v : WeightLine χ) :
    turnHom χ c F u v = F (pairTurn χ c (u, v)).1 (pairTurn χ c (u, v)).2 := rfl

/-- The exchange of the two variables. -/
noncomputable def exchangeHom :
    C₀(WeightLine χ, C₀(WeightLine χ, A)) →ₙₐ[ℂ] C₀(WeightLine χ, C₀(WeightLine χ, A)) :=
  turnHom χ (-1)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The values of an exchanged function. -/
@[simp]
theorem exchangeHom_apply (F : C₀(WeightLine χ, C₀(WeightLine χ, A))) (u v : WeightLine χ) :
    exchangeHom χ F u v = F v u := by
  simp [exchangeHom, pairTurn_neg_one]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- A turned function depends continuously on the turn. -/
theorem continuous_turnHom (F : C₀(WeightLine χ, C₀(WeightLine χ, A))) :
    Continuous fun c : Circle => turnHom χ c F := by
  set W := WeightLine (1 : Circle →ₜ* Circle) × WeightLine (ContinuousMonoidHom.id Circle)
  set f : C₀(W, A) := (uncurryZeroAtInfty F).comp (meanDifference χ).symm.toCocompactMap
  have h : Continuous fun c : Circle => f.comp (inverseTranslation W c⁻¹) :=
    (continuous_comp_inverseTranslation W).comp (continuous_inv.prodMk continuous_const)
  have hval : ∀ c, turnHom χ c F = curryZeroAtInfty
      ((f.comp (inverseTranslation W c⁻¹)).comp (meanDifference χ).toCocompactMap) := fun c => by
    ext u v
    simp [f, pairTurn]
  simp only [hval]
  let Ψ : C₀(W, A) →ₗ[ℂ] C₀(WeightLine χ, C₀(WeightLine χ, A)) :=
    { toFun := fun k => curryZeroAtInfty (k.comp (meanDifference χ).toCocompactMap)
      map_add' := fun k k' => by ext u v; simp
      map_smul' := fun r k => by ext u v; simp }
  have hΨ : Continuous Ψ := AddMonoidHomClass.continuous_of_bound Ψ 1 fun k => by
    rw [one_mul]
    exact (norm_curryZeroAtInfty_le _).trans (norm_comp_le k _)
  exact hΨ.comp h

variable [IsTopologicalGroup G] (α : AlgAction G A)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The turns are equivariant. -/
theorem isEquivariant_turnHom (c : Circle) :
    ((α.zeroAtInftySpace (WeightLine χ)).zeroAtInftySpace (WeightLine χ)).IsEquivariant
      ((α.zeroAtInftySpace (WeightLine χ)).zeroAtInftySpace (WeightLine χ)) (turnHom χ c) :=
  fun g F => by
  ext u v
  have h := pairTurn_smul χ c g⁻¹ (u, v)
  simp only [Prod.smul_mk] at h
  simp [zeroAtInftySpace, h]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The exchange of the variables is equivariant. -/
theorem isEquivariant_exchangeHom :
    ((α.zeroAtInftySpace (WeightLine χ)).zeroAtInftySpace (WeightLine χ)).IsEquivariant
      ((α.zeroAtInftySpace (WeightLine χ)).zeroAtInftySpace (WeightLine χ)) (exchangeHom χ) :=
  α.isEquivariant_turnHom χ (-1)

/-- The exchange of the variables induces the identity on equivariant `K_0`. -/
theorem k0Map_exchangeHom [CompleteSpace A]
    (x : ((α.zeroAtInftySpace (WeightLine χ)).zeroAtInftySpace (WeightLine χ)).k0) :
    k0Map (exchangeHom χ) (α.isEquivariant_exchangeHom χ) x = x := by
  have h := k0Map_eq_of_homotopy
    (α := (α.zeroAtInftySpace (WeightLine χ)).zeroAtInftySpace (WeightLine χ))
    (β := (α.zeroAtInftySpace (WeightLine χ)).zeroAtInftySpace (WeightLine χ)) (X := Circle)
    (fun c => turnHom (A := A) χ c) (continuous_turnHom (A := A) χ)
    (α.isEquivariant_turnHom χ) (-1) 1
  refine (DFunLike.congr_fun h x).trans (k0Map_eq_id _ (fun F => ?_) x)
  ext u v
  simp [pairTurn_one]

end AlgAction

end KTheory
