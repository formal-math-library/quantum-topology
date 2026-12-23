/-
Translations in time keep the sign of a trajectory.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.TrajectorySign

/-!
# Translations keep the sign of a trajectory

A regular trajectory of index one between irreducible non-degenerate critical points has one sign
for framings of its two ends, and so does each of its translates, with the same value.  So every
parametrisation of an unparametrised trajectory has one and the same sign.

## Main results

* `GaugeAnalysis.isTrajectorySign_translate_iff`: a translate has exactly the signs of the path.
* `GaugeAnalysis.existsUnique_forall_isTrajectorySign`: one sign serves all parametrisations, no other.
-/

open scoped Manifold ContDiff Quaternion
open InstantonFloer.Closed FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}
  {fα fβ : Border (PairPath M) (PairPath M)}

/-- **Exactly one sign serves every parametrisation** of a regular trajectory of index one. -/
theorem existsUnique_forall_isTrajectorySign (hα : IsEndFraming P π α fα)
    (hβ : IsEndFraming P π β fβ) (hndα : IsNondegenerate P π α) (hndβ : IsNondegenerate P π β)
    (h : IsFlowLine P π α β A) (hreg : IsRegular P π A) (hone : HasIndexOne P π A) :
    ∃! σ, ∀ τ, IsTrajectorySign P π fα fβ (fun t => A (t + τ)) σ := by
  obtain ⟨σ, hσ⟩ := exists_forall_isTrajectorySign hα hβ hndα hndβ h hreg hone
  refine ⟨σ, hσ, fun ρ hρ => ?_⟩
  obtain ⟨hu, ⟨bA, c, haux, hglue⟩, -⟩ := hρ 0
  exact (hσ 0).2.2 bA c haux ρ hu hglue

/-- **A translate of a regular trajectory of index one has exactly the signs of the trajectory.** -/
theorem isTrajectorySign_translate_iff (hα : IsEndFraming P π α fα) (hβ : IsEndFraming P π β fβ)
    (hndα : IsNondegenerate P π α) (hndβ : IsNondegenerate P π β) (h : IsFlowLine P π α β A)
    (hreg : IsRegular P π A) (hone : HasIndexOne P π A) (τ : ℝ) (σ : ℤ) :
    IsTrajectorySign P π fα fβ (fun t => A (t + τ)) σ ↔ IsTrajectorySign P π fα fβ A σ := by
  obtain ⟨ρ, hρ⟩ := exists_forall_isTrajectorySign hα hβ hndα hndβ h hreg hone
  have hA : IsTrajectorySign P π fα fβ A ρ := by simpa using hρ 0
  constructor
  · rintro ⟨hu, ⟨bA, c, haux, hglue⟩, -⟩
    rwa [(hρ τ).2.2 bA c haux σ hu hglue]
  · rintro ⟨hu, ⟨bA, c, haux, hglue⟩, -⟩
    rw [hA.2.2 bA c haux σ hu hglue]
    exact hρ τ

end GaugeAnalysis

end
