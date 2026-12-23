/-
Webs without colourings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamiliesFillable
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamiliesTransfer

/-!
# Webs without colourings

A web that no pigments colour has dual families, none of them.

* `GlFoam.hasDualFamilies_of_isEmpty`: a web without colourings has dual families.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- A web without colourings has dual families, none. -/
theorem hasDualFamilies_of_isEmpty (h : ∀ γ, ¬ Γ.IsColouring (N := N) γ) :
    HasDualFamilies N Γ :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0,
    by simp [Matrix.det_isEmpty],
    by
      classical
      simp [PlaneWeb.moyEvaluation, PlaneWeb.colourings, h]⟩

end GlFoam
