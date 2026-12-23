/-
The logarithms of the changes of frame along smooth paths of curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.FrameExponent
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Exists
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Family
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection
import Canon.Lemmas.FurtherNotions.Ghost.FrameLogarithm

/-!
# Continuity of the logarithms of the changes of frame

Along a smooth path of pointed curves the logarithm of the change of frame between two Lagrangian
subgroups is continuous, and so is the action of a morphism on a power of the ghost theory.

## Main results

* `FarTopology.ConformalBlocks.continuous_frameLogarithm`,
  `FarTopology.ConformalBlocks.continuous_of_isFrameExponent`,
  `FarTopology.ConformalBlocks.continuous_ghostFactor`.
-/

open AlgebraicTopology BordismB

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S T : MarkedSurface} {m : ℕ}

/-- **The logarithm of two subgroups is continuous** along smooth paths of pointed curves. -/
theorem continuous_frameLogarithm {c : ℝ → PointedCurve S m} (hc : PointedCurve.IsSmoothPath c)
    (A B : LagrangianSubgroup S) : Continuous fun t => frameLogarithm (c t) A B := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨V, ℓ, hV⟩ := PointedCurve.exists_isMotion hc t
  have hex (L : LagrangianSubgroup S) : ∃ σ : PointIndex S m → LaurentSeries ℂ, ∀ i,
      letI := (c t).complexStructure.chartedSpace
      IsProjectiveConnectionSeries S.surface L.1 ((c t).point i) ((c t).insertion.coord i) (σ i) :=
    Classical.axiomOfChoice fun i => exists_isProjectiveConnectionSeries
      (c t).complexStructure L.2 ((c t).insertion.2 i).1 ((c t).insertion.2 i).2.1
      ((c t).insertion.2 i).2.2
  obtain ⟨σ, hσ⟩ := hex A
  obtain ⟨σ', hσ'⟩ := hex B
  exact (hasDerivAt_of_isFrameExponent hc hV A.2 B.2
    (fun τ => isFrameExponent_frameLogarithm (c τ) A B)
    (fun n a γ => exists_isSmoothFormFamilyAt_unit_periods hc t A.2 n a γ) hσ hσ').continuousAt

/-- **The frame exponent is continuous** along smooth paths of pointed curves: its multiples are the
powers of the preferred sections which are taken over Teichmüller space. -/
theorem continuous_of_isFrameExponent {c : ℝ → PointedCurve S m}
    (hc : PointedCurve.IsSmoothPath c) (A B : LagrangianSubgroup S) {Λ : ℝ → ℂ}
    (hΛ : ∀ t, @IsFrameExponent S.surface (c t).complexStructure.chartedSpace A.1 B.1 (Λ t)) :
    Continuous Λ := by
  obtain rfl : Λ = fun t => frameLogarithm (c t) A B :=
    funext fun t => (hΛ t).unique (isFrameExponent_frameLogarithm (c t) A B)
  exact continuous_frameLogarithm hc A B

/-- **The action of a morphism is continuous** along smooth paths of pointed curves. -/
theorem continuous_ghostFactor {c : ℝ → PointedCurve T m} (hc : PointedCurve.IsSmoothPath c)
    (α : ℂ) (f : S.Morphism T) : Continuous fun t => ghostFactor α f (c t) :=
  Complex.continuous_exp.comp
    (continuous_const.mul ((continuous_frameLogarithm hc _ _).sub continuous_const))

end FarTopology.ConformalBlocks

end
