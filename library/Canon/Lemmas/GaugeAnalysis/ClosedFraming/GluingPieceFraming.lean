/-
Pieces for gluing are the framings of moving operators.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingWeight
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GluingPiece

/-!
# Pieces and framings

A border read in one order and one linear weight frames an operator read there exactly when it is
a piece for gluing, and then its solutions are those of the piece.

## Main results

* `FarTopology.InstantonClosed.GluingPiece.isFraming`: pieces are framings.
* `FarTopology.InstantonClosed.GluingPiece.exists_solve`: their solutions.
* `FarTopology.InstantonClosed.exists_gluingPiece`: framings are pieces.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M}

variable {e : OrientedFrame o} {n : ℕ} {d : ℝ} {F : ℝ → OrientedFrame o}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {β : Border (PairPath M) (PairPath M)} {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable [ConnectedSpace M] {D : PairPath M → PairPath M}

/-- **Pieces are framings** of the operators that their terms read. -/
theorem GluingPiece.isFraming (p : GluingPiece e n d F B β P Y)
    (h : IsReadOperator e F n d D B) :
    β.IsFraming D (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := by
  have hR := p.solves.congr p.unknowns p.equations
  rw [p.mat_eq] at hR
  exact h.isFraming p.reading hR

/-- **The solutions of a piece** are those of its operator, for data with the weight. -/
theorem GluingPiece.exists_solve (p : GluingPiece e n d F B β P Y)
    (h : IsReadOperator e F n d D B) (w : smoothPaths M)
    (hw : (w : PairPath M) ∈ orientationSubmodule e)
    (hwd : (w : PairPath M) ∈ weightedPaths e d d) {f : ℝ →ᵇ Completion (PairFields e)}
    (hf : ∀ t, f t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F w t)) (y : Fin β.n → ℝ) :
    ∃ u : smoothPaths M, (u : PairPath M) ∈ orientationSubmodule e ∧
      Border.solve D (orientationSubmodule e : Set (PairPath M)) β.ψ β.Q β.M
        ((w : PairPath M), y) =
          ((u : PairPath M), p.unknowns.symm (p.sol (f, p.equations.symm y)).2) ∧
      ∀ t, (p.sol (f, p.equations.symm y)).1 t = Real.exp (d * t) •
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pathPairFields e F u t) := by
  have hR := p.solves.congr p.unknowns p.equations
  rw [p.mat_eq] at hR
  exact h.solve_reading p.reading hR w hw hwd f hf y

/-- **Framings are pieces**, with windows about zero for all bounds on the vectors. -/
theorem exists_gluingPiece (h : IsReadOperator e F n d D B)
    {Ψ : (Fin β.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β.n → ℝ)}
    (hr : IsBorderReading e F n d β Ψ Q)
    (hf : β.IsFraming D (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ p : GluingPiece e n d F B β (Fin β.m → ℝ) (Fin β.n → ℝ),
      (∀ x, p.unknowns x = x) ∧ (∀ y, p.equations y = y) ∧
      ∀ η > 0, ∃ T, 0 ≤ T ∧ p.IsTight ‖p.sol‖ η (-T) T := by
  obtain ⟨R, hR⟩ := h.exists_solutionOperator hr hf
  refine ⟨⟨Ψ, Q, β.M.mulVecLin.toContinuousLinearMap, R, ContinuousLinearEquiv.refl ℝ _,
    ContinuousLinearEquiv.refl ℝ _, hR, hr, rfl⟩, fun x => rfl, fun y => rfl, fun η hη => ?_⟩
  obtain ⟨T₀, hT₀⟩ := hr.tail_le hη
  obtain ⟨T₁, hT₁⟩ := hr.exists_local
  refine ⟨max (max T₀ T₁) 0, le_max_right _ _, le_rfl, by linarith [le_max_right (max T₀ T₁) 0],
    fun q t ht => hT₀ q t ?_, fun v w hvw => hT₁ v w fun t ht => hvw t ?_⟩
  · by_contra hlt
    push Not at hlt
    exact ht (abs_le.1 (hlt.le.trans ((le_max_left _ _).trans (le_max_left _ _))))
  · exact abs_le.1 (ht.trans ((le_max_right _ _).trans (le_max_left _ _)))

end FarTopology.InstantonClosed
