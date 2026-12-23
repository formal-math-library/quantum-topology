/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Twisting

/-!
# The action on sections with a unit adjoined

The action of the group on the sections of a twisting with a unit adjoined keeps the scalar part
and translates the section.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (g : G) (x : Unitization ℂ τ.sectionAlgebra)

theorem fst_action : (τ.action g x).fst = x.fst :=
  add_zero _

theorem snd_action : (τ.action g x).snd = τ.translate g x.snd :=
  zero_add _

end KTheory.CompactOperatorBundle
