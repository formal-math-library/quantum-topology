/-
The mass of operators after an isometry of the values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BesideIdentity
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.UnitaryTurns

/-!
# The mass of turned operators

An operator over a line has a large mass in a part of the values.  Then the operator after an
isometry of the values has the same mass there, if the isometry keeps this part.

## Main results

* `FurtherProofs.InstantonKnot.IsTurn.norm_compLpL_le`: **the mass of a turned operator.**
-/

open MeasureTheory
open FloerAnalysis (fibreMul)
open scoped BoundedContinuousFunction
open private comp_compLpL from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BesideIdentity

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem norm_compLpL_eq {g : H →L[ℝ] H} (hg : ∀ x, ‖g x‖ = ‖x‖) (f : SquarePaths H) :
    ‖g.compLpL 2 volume f‖ = ‖f‖ := by
  have h1 : ∀ᵐ t, ‖g.compLpL 2 volume f t‖ = ‖f t‖ :=
    (g.coeFn_compLpL (p := 2) f).mono fun t h => (congrArg norm h).trans (hg _)
  exact (Lp.norm_le_norm_of_ae_le (h1.mono fun _ => Eq.le)).antisymm
    (Lp.norm_le_norm_of_ae_le (h1.mono fun _ => Eq.ge))

/-- **The mass of a turned operator.**  Isometries of the values which commute with `M` do not
change the mass in the part `M` of the values. -/
theorem IsTurn.norm_compLpL_le [CompleteSpace H] {R : PathOperator H} {g c M β : H →L[ℝ] H}
    (h : IsTurn (-R) (.const ℝ g) (.const ℝ c)) (hg : ∀ x, ‖g x‖ = ‖x‖) (hM : M ∘L g = g ∘L M)
    {ε : ℝ} (hβ : ∀ f, ‖M.compLpL 2 volume (R f)‖ ≤
      ε * (‖M.compLpL 2 volume (greenOperator (-R) (.const ℝ β) f)‖ + ‖R f‖)) (f : SquarePaths H) :
    ‖M.compLpL 2 volume (R f)‖ ≤ ε *
      (‖M.compLpL 2 volume (greenOperator (-R) (.const ℝ (unitaryLimit (g, c) β)) f)‖ + ‖R f‖) := by
  have h1 : -R (turnUnknowns (-R) (.const ℝ g) (.const ℝ c) f) =
      fibreMul volume 2 (.const ℝ g) (-R f) := h.apply_turnUnknowns f
  have h2 : fibreMul volume 2 (.const ℝ g)
        (greenOperator (-R) (.const ℝ (unitaryLimit (g, c) β)) f) =
      greenOperator (-R) (.const ℝ β) (turnUnknowns (-R) (.const ℝ g) (.const ℝ c) f) :=
    DFunLike.congr_fun (h.comp_unitaryTerm (b := .const ℝ β) fun _ => hg) f
  have h3 (f : SquarePaths H) : ‖M.compLpL 2 volume (g.compLpL 2 volume f)‖ =
      ‖M.compLpL 2 volume f‖ := by
    rw [comp_compLpL, hM, ← comp_compLpL, norm_compLpL_eq hg]
  have h4 := hβ (turnUnknowns (-R) (.const ℝ g) (.const ℝ c) f)
  rwa [← h2, neg_inj.1 (h1.trans (map_neg _ _)), fibreMul_const, fibreMul_const, h3, h3,
    norm_compLpL_eq hg] at h4

end FurtherProofs.InstantonKnot
