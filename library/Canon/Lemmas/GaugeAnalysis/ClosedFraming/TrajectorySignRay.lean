/-
The sign of a trajectory by the orientations of determinant lines.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.TrajectorySign
import Canon.Lemmas.Supplements.DeterminantLine.Transport

/-!
# The sign of a trajectory and determinant lines

The sign of a regular trajectory of index one compares orientations of determinant lines.  The
operators of the trajectory with a switch to a complex linear operator, which moves from before the
trajectory to after it, are a path of operators.  At its start the line is oriented by the velocity,
which spans the kernel of the linearised operator, and by the start of the trajectory; at its end by
the complex structure and by the end of the trajectory.

## Main definition and result

* `GaugeAnalysis.switchFamily P π A T`: the path of operators.
* `GaugeAnalysis.isTrajectorySign_iff_exists_ray`: the sign by orientations of determinant lines.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed
  FarTopology.InstantonClosed.Cylinder Supplements.DeterminantLine
open SingularInstanton (Border)

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}
  {fα fβ : Border (PairPath M) (PairPath M)}

variable (P π A) in
/-- The operators of the trajectory `A` with a switch to the complex linear operator, which moves
from before `A` at `r = 0` to after it at `r = 1`. -/
def switchFamily (T r : ℝ) : PairPath M → PairPath M :=
  pathOperator (fun t => hessian P π (A (switchTime T r t)))
    fun t => Real.smoothTransition (-switchTime (-T) r t)

/-- **The sign of a trajectory by orientations of determinant lines.**  A regular trajectory of
index one has the sign `σ` if and only if, for all large `T`, the determinant lines of the operators
`switchFamily P π A T r` have orientations `ν r` that depend continuously on `r`, such that `ν 0`
comes from the velocity and the framing of the start, and `σ` times `ν 1` from the complex structure
and the framing of the end. -/
theorem isTrajectorySign_iff_exists_ray (hα : IsEndFraming P π α fα) (hβ : IsEndFraming P π β fβ)
    (hndα : IsNondegenerate P π α) (hndβ : IsNondegenerate P π β) (h : IsFlowLine P π α β A)
    (hreg : IsRegular P π A) (hone : HasIndexOne P π A) (σ : ℤˣ) :
    IsTrajectorySign P π fα fβ A σ ↔ ∃ bA c, IsAuxiliaryPair P π bA c A ∧ ∀ᶠ T : ℝ in atTop,
      let f₀ := (bA.transport (shift T) (shift (-T))).append (fα.transport (shift (-T)) (shift T))
      let f₁ := (c.transport (shift (-T)) (shift T)).append (fβ.transport (shift T) (shift (-T)))
      f₀.IsFraming (switchFamily P π A T 0) (orientationSections e) (orientationSections e)
          (evalForms M) ∧
        f₁.IsFraming (switchFamily P π A T 1) (orientationSections e) (orientationSections e)
          (evalForms M) ∧
        ∃ (hD : ∀ r ∈ Icc (0 : ℝ) 1,
            IsLinearMap ℝ fun u : orientationSubmodule e => switchFamily P π A T r u)
          (ν : ∀ r (hr : r ∈ Icc (0 : ℝ) 1),
            Module.Ray ℝ (Line (hD r hr) (orientationSubmodule e))),
          IsContinuousOrientation (evalForms M) ν ∧ IsInducedBy f₀ (ν 0 (by simp)) ∧
            IsInducedBy f₁ (σ • ν 1 (by simp)) := by
  have key : ∀ (bA c : Border (PairPath M) (PairPath M)) (T : ℝ), _ ↔ _ := fun bA c T =>
    transportSign_iff_exists_ray (Q0 := evalForms M) (U0 := orientationSubmodule e)
      (T0 := orientationSubmodule e) (D := switchFamily P π A T)
      (f₀ := (bA.transport (shift T) (shift (-T))).append (fα.transport (shift (-T)) (shift T)))
      (f₁ := (c.transport (shift (-T)) (shift T)).append (fβ.transport (shift T) (shift (-T)))) σ
  simp only [coe_orientationSubmodule] at key
  constructor
  · rintro ⟨-, ⟨bA, c, hp, T₀, hT⟩, -⟩
    exact ⟨bA, c, hp, eventually_atTop.2 ⟨T₀, fun T hT' => (key bA c T).1 (hT T hT')⟩⟩
  · rintro ⟨bA, c, hp, hev⟩
    obtain ⟨T₀, hT⟩ := eventually_atTop.1 hev
    have hg : GluesWithSign P π bA c fα fβ A σ := ⟨T₀, fun T hT' => (key bA c T).2 (hT T hT')⟩
    obtain ⟨s, hs⟩ := exists_forall_isTrajectorySign hα hβ hndα hndβ h hreg hone
    have hs0 := hs 0
    simp only [add_zero] at hs0
    rwa [← hs0.2.2 bA c hp σ σ.isUnit hg] at hs0

end GaugeAnalysis
