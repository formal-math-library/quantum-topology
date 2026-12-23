/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.BorelFrames
import Canon.Lemmas.KTheory.Transgression.FrameCochains
import Canon.FurtherNotions.TwistingClass

/-!
# Every twisting has a class

## Main results

* `Supplements.IsFrameBundle.exists_isLiftingClass`: bundles of frames have a lifting class.
* `Supplements.exists_hasTwistingClass`: twistings have a class.
-/

open KTheory TopGSpace

noncomputable section

namespace Supplements

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- Every bundle of frames has a lifting class. -/
theorem IsFrameBundle.exists_isLiftingClass {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y]
    {q : C(Q, Y)} {a : C(Q × StrongUnitary H, Q)} (h : IsFrameBundle q a) :
    ∃ c, IsLiftingClass q a c :=
  have ⟨ω, β, α, hβ, hα, h₁⟩ := h.exists_cochains
  ⟨_, ω, β, α, rfl, hβ, hα, h₁⟩

/-- **Every twisting has a class.** -/
theorem exists_hasTwistingClass {G X P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
    (τ : CompactOperatorBundle G X H P) {EG : TopGSpace G} (hEG : IsUniversalFree G EG) :
    ∃ c, HasTwistingClass τ EG c :=
  (isFrameBundle_borelProjection τ hEG).exists_isLiftingClass.imp fun _ h => ⟨hEG, h⟩

end Supplements
