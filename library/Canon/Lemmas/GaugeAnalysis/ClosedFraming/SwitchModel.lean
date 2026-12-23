/-
The switched operators of a path, read in one order of the scale and one linear weight.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.LinearReading
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchPath

/-!
# Models of switch squares

The term of a switched operator is the combination of the linearised and the complex linear one
with the switch as coefficient.  So a switch square centred at its path is read by two terms with
limits at both ends, and the operators of the ends by these limits.  Everything said about glued
switch squares follows from such readings.

## Main definitions

* `FarTopology.InstantonClosed.switchTerm`: the switched term.
* `FarTopology.InstantonClosed.IsSwitchModel`: the readings of a switch square and of its ends.
* `FarTopology.InstantonClosed.IsSplicedModel`: terms glued from those of two paths.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The term `B₀` switched to `B₁` before the time `r`. -/
def switchTerm (B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H)) (r : ℝ) : ℝ →ᵇ (H →L[ℝ] H) :=
  B₀ + scalePath (fun t => Real.smoothTransition (r - t))
    (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id))
    (fun t => abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (r - t)],
      Real.smoothTransition.le_one _⟩) (B₁ - B₀)

/-- The value of the switched term. -/
@[simp]
theorem switchTerm_apply (B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H)) (r t : ℝ) :
    switchTerm B₀ B₁ r t = B₀ t + Real.smoothTransition (r - t) • (B₁ t - B₀ t) := by
  simp [switchTerm]

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Along the frames `F`, which rest before `-a` and after `a`, the terms `B 0`, `B 1` read the
linearised and the complex linear operator of `L` and, switched, its switch square centred at the
path.  They tend to `Xm` early and to `Xp` late, which read the operators `Dm` and `Dp` of the
ends. -/
structure IsSwitchModel (e : OrientedFrame o) (n : ℕ) (d : ℝ) (L : ℝ → Pair M → Pair M)
    (Dm Dp : PairPath M → PairPath M) (F : ℝ → OrientedFrame o) (a : ℝ)
    (B : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    (Xm Xp : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)) : Prop where
  /-- The frames rest early and late. -/
  rest : IsRestingPath e F a
  /-- The linearised operator. -/
  linearised : IsReadOperator e F n d (pathOperator L fun _ => 0) (B 0)
  /-- The complex linear operator. -/
  complexLinear : IsReadOperator e F n d (pathOperator L fun _ => 1) (B 1)
  /-- The switch square. -/
  switched : ∀ r, IsReadOperator e F n d (switchOperator L (0, r)) (switchTerm (B 0) (B 1) r)
  /-- The operator of the early end. -/
  early : IsReadOperator e (fun _ => F (-a)) n d Dm
    (switchTerm (BoundedContinuousFunction.const ℝ (Xm 0))
      (BoundedContinuousFunction.const ℝ (Xm 1)) 0)
  /-- The operator of the late end. -/
  late : IsReadOperator e (fun _ => F a) n d Dp
    (switchTerm (BoundedContinuousFunction.const ℝ (Xp 0))
      (BoundedContinuousFunction.const ℝ (Xp 1)) 0)
  /-- The early limits. -/
  tendsto_atBot : ∀ j, Tendsto (B j) atBot (𝓝 (Xm j))
  /-- The late limits. -/
  tendsto_atTop : ∀ j, Tendsto (B j) atTop (𝓝 (Xp j))

/-- The frames `F x` and the terms `B x` are glued from `F₁`, `B₁` at the times `a x` and `F₂`,
`B₂` at the times `b x`: up to any distance past the middle they are, or come near, those of the
piece on its side. -/
structure IsSplicedModel (e : OrientedFrame o) {X : Type*} (l : Filter X) (a b : X → ℝ)
    (F₁ F₂ : ℝ → OrientedFrame o) (F : X → ℝ → OrientedFrame o)
    (B₁ B₂ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    (B : X → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) :
    Prop where
  /-- The pieces move apart. -/
  gap : Tendsto (fun x => b x - a x) l atTop
  /-- The frames of the first piece. -/
  frame_left : ∀ ρ, ∀ᶠ x in l, ∀ t, t ≤ (a x + b x) / 2 + ρ → F x t = F₁ (t - a x)
  /-- The frames of the second piece. -/
  frame_right : ∀ ρ, ∀ᶠ x in l, ∀ t, (a x + b x) / 2 - ρ ≤ t → F x t = F₂ (t - b x)
  /-- The terms of the first piece. -/
  near_left : ∀ ρ, ∀ ε > (0 : ℝ), ∀ᶠ x in l, ∀ t, t ≤ (a x + b x) / 2 + ρ → ∀ j,
    ‖B x j t - B₁ j (t - a x)‖ ≤ ε
  /-- The terms of the second piece. -/
  near_right : ∀ ρ, ∀ ε > (0 : ℝ), ∀ᶠ x in l, ∀ t, (a x + b x) / 2 - ρ ≤ t → ∀ j,
    ‖B x j t - B₂ j (t - b x)‖ ≤ ε

end FarTopology.InstantonClosed

end
