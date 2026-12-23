/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.OnePointSections
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Units

/-!
# The collapse of the product of two one-point compactifications

The product of two one-point compactifications collapses to the one-point compactification of
the product, so functions on the latter pull back to functions of two variables, compatibly
with the actions.

## Main results

* `KTheory.onePointCollapse`: the collapse map.
* `KTheory.collapseCurry`: the pull back as functions of the first variable with values in the
  functions of the second.
* `KTheory.isUnit_of_forall_ne_zero`: the units among the functions of two variables.
-/

open Filter Topology
open scoped OnePoint

namespace KTheory

variable (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [LocallyCompactSpace X] [LocallyCompactSpace Y]

/-- The collapse of the product of the compactifications. -/
noncomputable def onePointCollapse : C(OnePoint X × OnePoint Y, OnePoint (X × Y)) where
  toFun p := p.1.elim ∞ fun x => p.2.elim ∞ fun y => (((x, y) : X × Y) : OnePoint (X × Y))
  continuous_toFun := by
    set F : OnePoint X × OnePoint Y → OnePoint (X × Y) :=
      fun p => p.1.elim ∞ fun x => p.2.elim ∞ fun y => (((x, y) : X × Y) : OnePoint (X × Y))
    set e : X × Y → OnePoint X × OnePoint Y := Prod.map (↑) (↑)
    have he : IsOpenEmbedding e := OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe
    refine continuous_def.2 fun s hs => ?_
    rw [OnePoint.isOpen_def] at hs
    by_cases h : (∞ : OnePoint (X × Y)) ∈ s
    · have hpre : F ⁻¹' s = (e '' (((↑) : X × Y → OnePoint (X × Y)) ⁻¹' s)ᶜ)ᶜ := by
        ext ⟨a, b⟩
        induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> simp [F, e, h]
      rw [hpre]
      exact ((hs.1 h).image he.continuous).isClosed.isOpen_compl
    · have hpre : F ⁻¹' s = e '' (((↑) : X × Y → OnePoint (X × Y)) ⁻¹' s) := by
        ext ⟨a, b⟩
        induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> simp [F, e, h]
      rw [hpre]
      exact he.isOpenMap _ hs.2

/-- The collapse at two finite points. -/
@[simp]
theorem onePointCollapse_coe (x : X) (y : Y) :
    onePointCollapse X Y ((x : OnePoint X), (y : OnePoint Y)) = (((x, y) : X × Y) : OnePoint (X × Y)) :=
  rfl

/-- The collapse at infinity in the first variable. -/
@[simp]
theorem onePointCollapse_infty_left (b : OnePoint Y) : onePointCollapse X Y ((∞ : OnePoint X), b) = ∞ := rfl

/-- The collapse at infinity in the second variable. -/
@[simp]
theorem onePointCollapse_infty_right (a : OnePoint X) : onePointCollapse X Y (a, (∞ : OnePoint Y)) = ∞ := by
  induction a using OnePoint.rec <;> rfl

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- Functions on the compactified product as functions of two variables. -/
noncomputable def collapseCurry :
    C(OnePoint (X × Y), R) →ₐ[ℂ] C(OnePoint X, C(OnePoint Y, R)) where
  toFun F := (F.comp (onePointCollapse X Y)).curry
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' _ := by ext; rfl

/-- The values of the pull back. -/
@[simp]
theorem collapseCurry_apply (F : C(OnePoint (X × Y), R)) (a : OnePoint X) (b : OnePoint Y) :
    collapseCurry X Y F a b = F (onePointCollapse X Y (a, b)) := rfl

variable {G : Type*} [Group G] [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X]
  [ContinuousConstSMul G Y]

omit [T2Space X] [T2Space Y] [LocallyCompactSpace Y] in
/-- The action on functions on a compactification is continuous for each element. -/
theorem continuous_onePointAction (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g)) (g : G) :
    Continuous (onePointAction Y σ hσ g) :=
  (ContinuousMap.continuous_postcomp ⟨σ g, hσ g⟩).comp (ContinuousMap.continuous_precomp _)

/-- The pull back commutes with the actions. -/
theorem collapseCurry_onePointAction (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g)) (g : G)
    (F : C(OnePoint (X × Y), R)) :
    collapseCurry X Y (onePointAction (X × Y) σ hσ g F) =
      onePointAction X (onePointAction Y σ hσ) (continuous_onePointAction Y σ hσ) g
        (collapseCurry X Y F) := by
  ext a b
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> simp

omit [T2Space X] [LocallyCompactSpace X] in
/-- A function of two variables without zeros is a unit. -/
theorem isUnit_of_forall_ne_zero {F : C(OnePoint X, C(OnePoint Y, ℂ))} (h : ∀ a b, F a b ≠ 0) :
    IsUnit F := by
  obtain ⟨u, hu⟩ := (ContinuousMap.isUnit_iff_forall_ne_zero (f := F.uncurry)).2 fun p => h p.1 p.2
  refine IsUnit.of_mul_eq_one (u⁻¹ : C(OnePoint X × OnePoint Y, ℂ)ˣ).1.curry ?_
  ext a b
  have := congrArg (fun f : C(OnePoint X × OnePoint Y, ℂ) => f (a, b)) u.mul_inv
  rw [hu] at this
  simpa using this

end KTheory
