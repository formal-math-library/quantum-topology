/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Analysis/Calculus/FDeriv/Equiv.lean
  Copyright (c) 2019 Jeremy Avigad. Authors: Jeremy Avigad, Sébastien Gouëzel, Yury Kudryashov
-/
/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Inward vectors under diffeomorphisms

The differential of a diffeomorphism of manifolds with corners carries the positive tangent cone
of the model domain at a point onto that at the image point, so it carries inward vectors to
inward vectors.

## Main results

* `Diffeomorph.mapsTo_interior_posTangentConeAt`: the differential maps the interior of the cone
  into the interior of the cone.
-/

open scoped Manifold ContDiff Topology
open Set Filter

/-- The image of a positive tangent cone under the differential of a map lies in the positive
tangent cone of every set that contains the image. -/
theorem HasFDerivWithinAt.mapsTo_posTangentConeAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F}
    {s : Set E} {t : Set F} {x : E} (h : HasFDerivWithinAt f f' s x) (hst : MapsTo f s t) :
    MapsTo f' (posTangentConeAt s x) (posTangentConeAt t (f x)) := by
  intro y hy
  rcases exists_fun_of_mem_tangentConeAt hy with ⟨ι, l, hl, c, d, hd₀, hds, hcd⟩
  refine mem_tangentConeAt_of_seq l c (fun n => f (x + d n) - f x) ?_ ?_ ?_
  · rw [tendsto_sub_nhds_zero_iff]
    refine h.continuousWithinAt.tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, hds⟩
    simpa using tendsto_const_nhds.add hd₀
  · exact hds.mono fun n hn => by simpa using hst hn
  · exact h.lim hd₀ hds (c := fun n => ((c n : NNReal) : ℝ)) hcd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- The differential of a differentiable map carries the positive tangent cone of the model
domain at a point into that at its image. -/
theorem MDifferentiableAt.mapsTo_posTangentConeAt {f : M → M'} {x : M}
    (h : MDifferentiableAt I I' f x) :
    MapsTo (mfderiv I I' f x) (posTangentConeAt (range I) (extChartAt I x x))
      (posTangentConeAt (range I') (extChartAt I' (f x) (f x))) := by
  have h1 := h.hasMFDerivAt.2
  have h2 : MapsTo (writtenInExtChartAt I I' x f) (range I) (range I') := fun y _ => by
    simp [writtenInExtChartAt]
  have h3 := h1.mapsTo_posTangentConeAt h2
  have h4 : writtenInExtChartAt I I' x f (extChartAt I x x) = extChartAt I' (f x) (f x) := by
    simp [writtenInExtChartAt]
  rwa [h4] at h3

/-- The differential of a diffeomorphism carries the interior of the positive tangent cone of the
model domain at a point into that at the image point. -/
theorem Diffeomorph.mapsTo_interior_posTangentConeAt (f : M ≃ₘ^∞⟮I, I'⟯ M') (x : M) :
    MapsTo (mfderiv I I' f x) (interior (posTangentConeAt (range I) (extChartAt I x x)))
      (interior (posTangentConeAt (range I') (extChartAt I' (f x) (f x)))) := by
  intro v hv
  let L := f.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
  have hL : ⇑L = mfderiv I I' f x :=
    congrArg DFunLike.coe (f.mfderivToContinuousLinearEquiv_coe (x := x) (by simp))
  have hv' : L v ∈ L '' interior (posTangentConeAt (range I) (extChartAt I x x)) :=
    mem_image_of_mem L hv
  have h1 : L '' interior (posTangentConeAt (range I) (extChartAt I x x)) ⊆
      posTangentConeAt (range I') (extChartAt I' (f x) (f x)) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hL]
    exact (f.mdifferentiable (by simp) x).mapsTo_posTangentConeAt (interior_subset hw)
  have h2 : IsOpen (L '' interior (posTangentConeAt (range I) (extChartAt I x x))) :=
    L.toHomeomorph.isOpenMap _ isOpen_interior
  rw [← hL]
  exact interior_maximal h1 h2 hv'
