/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusLine.Basic
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.ScalarClasses

/-!
# The extension by zero of scalar classes as a pull-back along a collapse

A scalar class of an open subspace of a compact space, extended by zero, is the pull-back of its
class on the one-point compactification along the collapse of the complement.

## Main results

* `KTheory.k0Map_extendFunctions_eq`: the comparison.
-/

noncomputable section

open Topology
open scoped ZeroAtInfty OnePoint

namespace KTheory

open CompactOperatorBundle

section

variable {U X : Type*} [TopologicalSpace U] [TopologicalSpace X] [T2Space X] {e : U → X}

/-- The extension by zero of the functions on an open subspace of a compact space. -/
def extendFunctions (he : IsOpenEmbedding e) : C₀(U, ℂ) →ₙₐ[ℂ] C(X, ℂ) where
  toFun f := (ZeroAtInftyContinuousMap.extendByZero he f).toContinuousMap
  map_smul' c f := by
    rw [map_smul]
    rfl
  map_zero' := by
    rw [map_zero]
    rfl
  map_add' f g := by
    rw [map_add]
    rfl
  map_mul' f g := by
    rw [map_mul]
    rfl

/-- The values on the open subspace. -/
@[simp]
theorem extendFunctions_apply (he : IsOpenEmbedding e) (f : C₀(U, ℂ)) (u : U) :
    extendFunctions he f (e u) = f u :=
  ZeroAtInftyContinuousMap.extendByZero_apply he f u

/-- The values elsewhere. -/
theorem extendFunctions_eq_zero (he : IsOpenEmbedding e) (f : C₀(U, ℂ)) {x : X}
    (hx : x ∉ Set.range e) : extendFunctions he f x = 0 :=
  ZeroAtInftyContinuousMap.extendByZero_eq_zero he f hx

/-- The extension by zero is continuous. -/
theorem continuous_extendFunctions [CompactSpace X] (he : IsOpenEmbedding e) :
    Continuous (extendFunctions he) :=
  AddMonoidHomClass.continuous_of_bound (extendFunctions he) 1 fun f => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x => ?_
    by_cases hx : x ∈ Set.range e
    · obtain ⟨u, rfl⟩ := hx
      rw [extendFunctions_apply]
      exact f.norm_apply_le_norm u
    · rw [extendFunctions_eq_zero he f hx, norm_zero]
      exact norm_nonneg f

end

variable {K U X : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace U] [T2Space (WithTrivialAction K U)]
  [LocallyCompactSpace (WithTrivialAction K U)] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {e : WithTrivialAction K U → X} (he : IsOpenEmbedding e)

/-- The extension by zero of the functions of scalar sections is equivariant. -/
theorem isEquivariant_extendFunctions :
    (trivialTwisting K (WithTrivialAction K U) ℂ).sectionsAction.IsEquivariant
      (AlgAction.trivialAction K C(X, ℂ))
      ((extendFunctions he).comp (trivialTwisting K (WithTrivialAction K U) ℂ).lineFunctions) :=
  fun k s => congrArg (extendFunctions he) (isEquivariant_lineFunctions k s)

/-- **The extension by zero of a scalar class is a pull-back along the collapse.** -/
theorem k0Map_extendFunctions_eq (C : C(X, OnePoint (WithTrivialAction K U)))
    (h₁ : ∀ u, C (e u) = u) (h₂ : ∀ x ∉ Set.range e, C x = ∞)
    (x : (trivialTwisting K (WithTrivialAction K U) ℂ).sectionsAction.k0) :
    AlgAction.k0Map _ (isEquivariant_extendFunctions he) x =
      AlgAction.ofUnital (NonUnitalAlgHom.id ℂ C(X, ℂ)) (AlgAction.apply_trivialAction _)
        (SpaceK.pullCollapse C (equivariantK0.map (scalarValues K (WithTrivialAction K U))
          scalarValues_action x.1)) := by
  let f := (ContinuousMap.compRightAlgHom ℂ ℂ C).comp (scalarValues K (WithTrivialAction K U))
  have hf : ∀ k r, f ((trivialTwisting K (WithTrivialAction K U) ℂ).sectionsAction.unitAction k r) =
      (1 : K →* (C(X, ℂ) →ₐ[ℂ] C(X, ℂ))) k (f r) := fun k r => by
    refine (congrArg (ContinuousMap.compRightAlgHom ℂ ℂ C) (scalarValues_action k r)).trans ?_
    rw [SpaceK.onePointAction_trivial]
    rfl
  refine (AlgAction.k0Map_eq_ofUnital (isEquivariant_extendFunctions he) f hf (fun r => ?_) x).trans
    (congrArg _ (k0_map_map_eq _ _ _ _ f hf (fun _ => rfl) _).symm)
  refine ContinuousMap.ext fun y => ?_
  change scalarValues K (WithTrivialAction K U) r (C y) = r.fst + extendFunctions he _ y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨u, rfl⟩ := hy
    rw [h₁, extendFunctions_apply]
    exact ((trivialTwisting K (WithTrivialAction K U) ℂ).valueAt_apply (unitFrame K u) r).trans
      (congrArg (r.fst + ·) (lineFunctions_eq _ u).symm)
  · rw [h₂ y hy, extendFunctions_eq_zero he _ hy, add_zero]
    exact scalarValues_infty r

end KTheory

end
