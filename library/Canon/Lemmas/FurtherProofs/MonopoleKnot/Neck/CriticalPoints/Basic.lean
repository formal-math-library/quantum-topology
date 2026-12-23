/-
First lemmas: critical points along a parallel field.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Tangent
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ParallelUnit

/-!
# Critical points along a parallel field: first lemmas
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten MonopoleFloer

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear
  NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {N : Y → ℍ[ℝ]} {c : ℝ} {x : MonopoleFloer.Field Y}

/-- Gauge transformations commute with the covariant derivative. -/
theorem nabla_gaugeField (hu : ∀ y, u y ≠ 0)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (hx : IsSmoothField x) (i : Fin 3) (y : Y) :
    nabla he u (gaugeField he u g x).1 (gaugeField he u g x).2 i y =
      spinorSMul (direction he u y) (g y) (nabla he u x.1 x.2 i y) := by
  have hd : (fun i => frameDeriv e i (gaugeField he u g x).2 y) = _ :=
    funext fun i => frameDeriv_gaugeField_snd hdir hg hx y i
  have ha : (gaugeField he u g x).1 y = x.1 y +
      (2 : ℝ) • fun k => -((starRingEnd ℂ) (g y) * frameDeriv e k g y).im := funext fun k => by
    simp only [gaugeField, inv_eq_conj hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [nabla, hd, ha]
  exact spinorDeriv_gaugeJet he u hu y (g y) _ (x.2 y) (x.1 y) (fun i => frameDeriv e i x.2 y) i

end FurtherProofs.MonopoleKnot

end
