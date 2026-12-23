/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.BorelFrames
import Canon.Lemmas.KTheory.Transgression.PhaseTorsor
import Canon.Lemmas.KTheory.Transgression.StrongUnitary
import Canon.FurtherNotions.TwistingClass

/-!
# A twisting has at most one class

## Main results

* `Supplements.IsLiftingClass.unique`: a bundle of frames has at most one lifting class.
* `Supplements.HasTwistingClass.unique`: a twisting has at most one class.
-/

open AlgebraicTopology KTheory TopGSpace

namespace Supplements

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- **A bundle of frames has at most one lifting class.** -/
theorem IsLiftingClass.unique {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y] {q : C(Q, Y)}
    {a : C(Q × StrongUnitary H, Q)} (hq : IsFrameBundle q a) {c c' : singularCohomologyB ℤ Y ℤ 3}
    (h : IsLiftingClass q a c) (h' : IsLiftingClass q a c') : c = c' := by
  obtain ⟨ω, β, α, rfl, hβ, hα, h₁⟩ := h
  obtain ⟨ω', β', α', rfl, hβ', hα', h₁'⟩ := h'
  have := StrongUnitary.pathConnectedSpace (H := H)
  refine singularCohomologyB.mk_eq_mk_iff.2 (hq.mem_singularCoboundaries (β := β - β')
    (α := α - α') ?_ ?_ fun x => ?_)
  · rw [map_sub, map_sub, hβ, hβ']
  · rw [map_sub, map_sub, map_sub, hα, hα']
    abel
  · exact (congrArg₂ (· - ·) (h₁ x) (h₁' x)).trans (sub_self 1)

/-- **A twisting has at most one class.** -/
theorem HasTwistingClass.unique {G X P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G X H P} {EG : TopGSpace G} (hEG : IsUniversalFree G EG)
    {c c' : singularCohomologyB ℤ ((borelConstruction EG).obj (gSpace G X continuous_smul)) ℤ 3}
    (h : HasTwistingClass τ EG c) (h' : HasTwistingClass τ EG c') : c = c' :=
  IsLiftingClass.unique (isFrameBundle_borelProjection τ hEG) h.isLiftingClass h'.isLiftingClass

end Supplements
