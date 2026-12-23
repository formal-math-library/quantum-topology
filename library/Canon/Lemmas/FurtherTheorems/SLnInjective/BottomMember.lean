/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillTangle
import Canon.Lemmas.FurtherTheorems.SLnInjective.RefilledStandard

/-!
# Framed tangles over the bottom of a face

Every class of tangles over a face has a member which continues the picture at the bottom.

## Main results

* `FurtherTheorems.SLnInjective.exists_isMember_continuesBottom`: the member.
-/

open CategoryTheory Skein TangleB
open scoped Manifold

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- **Every class of tangles over a face has a member that continues the bottom.** -/
theorem exists_isMember_continuesBottom {n : ℕ} (w : Fin 3 → List Bool) (v : List Bool)
    (f : FT.of (portWord w ++ fans n v) ⟶ FT.of []) :
    ∃ (a c : ℕ) (T : FramedTangleB a c), FT.IsMember f T ∧ IsPlain T ∧ T.topWord = [] ∧
      ContinuesBottom n w (v.map not) T := by
  have key : ∀ u, (standardRow v).map Prod.snd = u →
      ∀ f : FT.of (portWord w ++ fans n u) ⟶ FT.of [], ∃ (a c : ℕ) (T : FramedTangleB a c),
        FT.IsMember f T ∧ IsPlain T ∧ T.topWord = [] ∧ ContinuesBottom n w (v.map not) T := by
    rintro _ rfl f
    obtain ⟨a, c, T, hT, hf, h⟩ := exists_isOver (isVertexRow_standardRow v) f
    refine ⟨a, c, T, hf, hT, hf.1.2, fun x hx => ?_⟩
    have e : !₂[x.1 0 + 1 / 8, x.1 1 + 3, x.1 2] = x.1 + (!₂[1 / 8, 3, 0] : Space) := by
      ext i
      fin_cases i <;> simp
    rw [h x hx, rowPicture_standardRow, e]
    rfl
  exact key v (map_snd_standardRow v) f

end FurtherTheorems.SLnInjective
