/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.LambdaChart
import Canon.Lemmas.Teichmuller.PantsSystemExists
import Canon.Teichmuller.TwistCoordinate.DecoratedForm

/-!
# The Weil–Petersson form in lambda lengths

## Main statements

* `FurtherTheory.isDecoratedWeilPeterssonForm_triangleTwoForm`: Penner's formula.
-/

open Teichmuller

namespace FurtherTheory

variable {S Sbar F E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {g n : ℕ}

/-- **Penner's formula**: in the orientation of the triangulation the Weil–Petersson form on the
decorated space is twice the two-form of the triangulation in the lambda lengths. -/
theorem isDecoratedWeilPeterssonForm_triangleTwoForm [Fintype F] [Fintype E]
    (hS : Surface.IsPuncturedSurface ι g n) (hgn : 2 < 2 * g + n)
    (T : Surface.IdealTriangulation S F E) :
    IsDecoratedWeilPeterssonForm T fun (x : DecoratedSpace ι) v w =>
      2 * triangleTwoForm T (fun e => x.lambdaLength (T.edgeSet e)) v w := by
  obtain ⟨Ψ, hsource, -, hΨ, h⟩ := exists_chart_lambdaLength hS T
  refine ⟨Ψ, hsource, hΨ, exists_isPantsSystem hS hgn, fun m c hc => ⟨(h m c hc).1,
    fun aR aL τ hτ x => ⟨((h m c hc).2 aR aL τ hτ x).1, fun v w => ?_⟩⟩⟩
  rw [((h m c hc).2 aR aL τ hτ x).2]
  simp only [triangleTwoForm, dlogWedge, ← hΨ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl]
  ring

end FurtherTheory
