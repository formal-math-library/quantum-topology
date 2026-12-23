/-
Identifications of bundles carry the curvature to the curvature.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationForms

/-!
# Identifications and curvature

An identification of two manifolds with bundles preserves second covariant derivatives, so it
preserves the curvature.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.gradient_comp`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.curvatureMap_eq`: covariant
  derivatives and curvatures agree.
* `FurtherProofs.InstantonKnot.QuaternionBundle.curvature_comp`: so do the curvatures of
  connections of bundles of quaternion algebras.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {j : OpenPartialHomeomorph N M} {x : N}

variable [FiniteDimensional ℝ V]

namespace IsIdentification

variable (h : F'.IsIdentification F j)
include h

/-- Smooth sections correspond. -/
theorem isSmoothAt_comp_iff {f : M → V} (hx : x ∈ j.source) :
    F'.IsSmoothAt (f ∘ j) x ↔ F.IsSmoothAt f (j x) :=
  h.contMDiffAt_read_comp_iff hx (T.mem_source_index _) (T'.mem_source_index x)

/-- Covariant derivatives agree. -/
theorem gradient_comp {f : M → V} (hx : x ∈ j.source) (hf : F.IsDiffAt f (j x)) :
    F'.gradient (f ∘ j) x = F.gradient f (j x) :=
  PiLp.ext fun i => h.deriv_comp hx hf i

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [FiniteDimensional ℝ E']
  [BoundarylessManifold I' N]

/-- **Curvatures agree.** -/
theorem curvatureMap_eq (hx : x ∈ j.source) (i m : Fin n) :
    F'.curvatureMap i m x = F.curvatureMap i m (j x) := by
  refine ContinuousLinearMap.ext fun p => ?_
  set k := T.index (j x)
  have hk : j x ∈ T.source k := T.mem_source_index _
  -- a section with the value `p`
  set u : M → V := fun y => (F.turn k y).symm (F.turn k (j x) p)
  have hu : F.IsSmoothAt u (j x) := by
    refine (contMDiffAt_const (c := F.turn k (j x) p)).congr_of_eventuallyEq ?_
    exact .of_forall fun y => (F.turn k y).apply_symm_apply _
  have hp : u (j x) = p := (F.turn k (j x)).symm_apply_apply p
  have h1 : F'.gradient (u ∘ j) =ᶠ[𝓝 x] F.gradient u ∘ j := by
    filter_upwards [j.open_source.mem_nhds hx,
      (j.continuousAt hx).eventually hu.eventually_isDiffAt] with y hy hy'
    exact h.gradient_comp hy hy'
  have h2 := extDeriv_gradient ((h.isSmoothAt_comp_iff hx).2 hu) i m
  have h3 := extDeriv_gradient hu i m
  rw [extDeriv, deriv_congr_of_eventuallyEq h1, deriv_congr_of_eventuallyEq h1, ← extDeriv,
    h.extDeriv_comp hx hu.gradient.isDiffAt, h3, Function.comp_apply, hp] at h2
  exact h2.symm

end IsIdentification

end FurtherProofs.InstantonKnot.MetricBundle

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] [BoundarylessManifold I' N]
  {j : OpenPartialHomeomorph N M} {x : N}

section

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The curvature of the reference connection acts on the fibres by commutators. -/
theorem curvatureMap_apply (F : QuaternionBundle T) (i m : Fin n) (x : M) (p : ℍ[ℝ]) :
    F.curvatureMap i m x p = ⁅F.curvature 0 i m x, p⁆ := by
  set u : M → ℍ[ℝ] := fun y => (F.turn (T.index x) y).symm (F.turn (T.index x) x p)
  have hu : F.IsSmoothAt u x := by
    refine (contMDiffAt_const (c := F.turn (T.index x) x p)).congr_of_eventuallyEq ?_
    exact .of_forall fun y => (F.turn (T.index x) y).apply_symm_apply _
  have hp : u x = p := (F.turn (T.index x) x).symm_apply_apply p
  have h0 : F.covForm 0 u = F.gradient u := by
    funext y
    ext i : 1
    simp [covForm, Ring.lie_def, MetricBundle.gradient_apply]
  have h1 := covExtDeriv_covForm (F := F) (MetricBundle.isSmooth_zero.isDiffAt x) hu i m
  rwa [covExtDeriv_zero, h0, MetricBundle.extDeriv_gradient hu, hp] at h1

variable (h : F'.IsIdentification F.toMetricBundle j)
include h

/-- **The curvatures of connections agree.** -/
theorem curvature_comp (hx : x ∈ j.source) (hA : F.forms.IsDiffAt A (j x)) (i m : Fin n) :
    F'.curvature (A ∘ j) i m x = F.curvature A i m (j x) := by
  have h0 : F'.curvature 0 i m x = F.curvature 0 i m (j x) := by
    refine sub_eq_zero.1 (eq_zero_of_forall_lie ?_ fun p => ?_)
    · rw [Quaternion.re_sub, re_curvature (fun _ _ => rfl) (MetricBundle.isSmooth_zero.isDiffAt _),
        re_curvature (fun _ _ => rfl) (MetricBundle.isSmooth_zero.isDiffAt _), sub_zero]
    · have h1 : ⁅F'.curvature 0 i m x, p⁆ = ⁅F.curvature 0 i m (j x), p⁆ := by
        rw [← curvatureMap_apply, ← curvatureMap_apply, h.curvatureMap_eq hx]
      rw [Ring.lie_def, Ring.lie_def] at h1
      rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h1, sub_self]
  rw [curvature_eq ((h.forms.isDiffAt_comp_iff hx).2 hA), curvature_eq hA, h0,
    h.extDeriv_comp hx hA]
  rfl

end

section

variable {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  (h : F'.IsIdentification F.toMetricBundle j)
include h

theorem selfDualCurvature_comp (hx : x ∈ j.source) (hA : F.forms.IsDiffAt A (j x)) (i : Fin 3) :
    F'.selfDualCurvature (A ∘ j) i x = F.selfDualCurvature A i (j x) := by
  simp only [selfDualCurvature, curvature_comp h hx hA]

theorem energyDensity_comp (hx : x ∈ j.source) (hA : F.forms.IsDiffAt A (j x)) :
    F'.energyDensity (A ∘ j) x = F.energyDensity A (j x) := by
  simp only [energyDensity, curvature_comp h hx hA]

theorem chargeDensity_comp (hx : x ∈ j.source) (hA : F.forms.IsDiffAt A (j x)) :
    F'.chargeDensity (A ∘ j) x = F.chargeDensity A (j x) := by
  simp only [chargeDensity, curvature_comp h hx hA]

end

end FurtherProofs.InstantonKnot.QuaternionBundle
