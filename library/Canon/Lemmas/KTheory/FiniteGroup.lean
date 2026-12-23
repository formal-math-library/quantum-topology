/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.ScalarTwisting
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Finite groups of matrices and ranks of extensions by zero

A finite group of matrices has no Lie algebra.  A class extended by zero has rank zero outside the
open set on which it was given.

## Main results

* `QuantisationTheory.SurfaceCorrespondence.subsingleton_adjointSpace_of_finite`: a finite group of
  matrices has no Lie algebra.
* `QuantisationTheory.SurfaceCorrespondence.rankAt_pushOpen_of_notMem_range`: the rank of an extension
  by zero outside the open set.
-/

noncomputable section

open Matrix Topology KTheory
open scoped Matrix.Norms.L2Operator

namespace QuantisationTheory.SurfaceCorrespondence

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section rank

variable {G X P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X ℂ P)

/-- A frame off the image of an extension by zero sees the scalar part alone. -/
theorem rankAt_pushOpen_of_notMem_range {Y Z : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
    (a : EquivariantMap G Y X) (b : EquivariantMap G Z X) (j : EquivariantMap G Y Z)
    (hab : ∀ y, b.1 (j.1 y) = a.1 y) (hj : IsOpenEmbedding j.1)
    (x : equivariantK0 (τ.pullback a).action) {q : τ.PullbackFrames b}
    (hq : q.1.1 ∉ Set.range j.1) :
    (τ.pullback b).rankAt q (τ.pushOpen a b j hab hj x) =
      equivariantK0.rankHom (Unitization.fstHom ℂ (τ.pullback a).sectionAlgebra) x := by
  have h : ¬ ∃ r, τ.frameMap a b j hab r = q := fun ⟨r, hr⟩ =>
    hq ⟨r.1.1, congrArg (fun s : τ.PullbackFrames b => s.1.1) hr⟩
  rw [rankAt, pushOpen, equivariantK0.rankHom_map]
  refine DFunLike.congr_fun (congrArg equivariantK0.rankHom ?_) x
  refine Unitization.algHom_ext'' fun s => ?_
  simp [valueAt, extendUnit, extendByZero, Unitization.lift_apply,
    Function.extend_apply' _ _ _ h]

/-- The scalar part of a class of augmentation zero has rank zero. -/
theorem rankHom_fst_eq_zero {x : equivariantK0 τ.action} (h : τ.augmentation x = 0) :
    equivariantK0.rankHom (Unitization.fstHom ℂ τ.sectionAlgebra) x = 0 := by
  have h' := congrArg (equivariantK0.rankHom (AlgHom.id ℂ ℂ)) h
  rwa [augmentation, equivariantK0.rankHom_map, AlgHom.id_comp, map_zero] at h'

end rank

/-- A finite group of matrices has no Lie algebra. -/
theorem subsingleton_adjointSpace_of_finite {n : Type*} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [Finite G] : Subsingleton (AdjointSpace G) := by
  refine subsingleton_of_forall_eq 0 fun A => Subtype.ext ?_
  refine Submodule.span_induction (p := fun B _ => B = 0) ?_ rfl
    (fun B C _ _ hB hC => by rw [hB, hC, add_zero]) (fun c B _ hB => by rw [hB, smul_zero]) A.2
  intro B hB
  let f : ℝ → Matrix n n ℂ := fun t => NormedSpace.exp (t • B.out)
  have hd : ∀ t, HasDerivAt f (f t * B.out) t := fun t =>
    hasDerivAt_exp_smul_const (𝕂 := ℝ) B.out t
  have hf : Set.MapsTo f Set.univ (Set.range (toMatrix G)) := fun t _ => by
    obtain ⟨u, hu, hu'⟩ := Submonoid.mem_map.1 (hB t)
    exact ⟨⟨u, hu⟩, hu'⟩
  have hc : f = fun _ => f 0 := funext fun t =>
    isPreconnected_univ.constant_of_mapsTo (Set.finite_range (toMatrix G)).isDiscrete
      (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).continuousOn hf trivial trivial
  have h := hd 0
  rw [hc] at h
  have h' := h.unique (hasDerivAt_const (0 : ℝ) (f 0))
  have h0 : f 0 = 1 := by simp [f, NormedSpace.exp_zero]
  rw [h0, one_mul] at h'
  exact h'

end QuantisationTheory.SurfaceCorrespondence

end
