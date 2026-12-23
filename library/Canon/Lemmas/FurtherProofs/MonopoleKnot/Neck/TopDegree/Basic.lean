/-
First lemmas: monopoles and a parallel unit field.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ParallelUnit
import Canon.Lemmas.SeibergWitten.Cylinder.EndEnergy
import Canon.MonopoleFloer.CriticalPoint

/-!
# Monopoles and a parallel unit field: first lemmas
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

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {a : Y → Fin 3 → ℝ} {ψ : Y → ℍ[ℝ]} {N : Y → ℍ[ℝ]}

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
  (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)

include ha in
/-- The curvature in terms of the derivatives of the one-form as a field of vectors. -/
theorem starCurvature_eq (x : Y) (k : Fin 3) : starCurvature he u a x k =
    curvature he u x (a x) (fun i => frameDeriv e i a x) (k + 1) (k + 2) := by
  simp only [starCurvature]
  congr
  funext i j
  exact frameDeriv_clm_apply e i (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) j)
    (ha.mdifferentiableAt (by simp))

include hdir ha in
/-- The curvature of a smooth connection is continuous. -/
theorem continuous_starCurvature (k : Fin 3) : Continuous fun x => starCurvature he u a x k := by
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun _ : Y => (0 : ℍ[ℝ]) := contMDiff_const
  have h := continuous_curvature_of_contMDiff hdir (hψ.prodMk_space ha) (k + 1) (k + 2)
  refine h.congr fun x => ?_
  simp only [starCurvature_eq ha, frameDeriv_pair (hψ.mdifferentiableAt (by simp))
    (ha.mdifferentiableAt (by simp))]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- A continuous function that is not negative and has integral at most zero vanishes. -/
theorem eq_zero_of_integral_le_zero
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : Y → ℝ}
    (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (hi : ∫ x, f x ∂frameVolume e ≤ 0) (x : Y) :
    f x = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hint : Integrable f (frameVolume e) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h := (integral_eq_zero_iff_of_nonneg h0 hint).1 (le_antisymm hi (integral_nonneg h0))
  exact congrFun (Continuous.ae_eq_iff_eq _ hf continuous_const |>.1 h) x

end FurtherProofs.MonopoleKnot

end
