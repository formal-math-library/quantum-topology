/-
Gauge transformations on the slices of a cylinder in a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Restriction

/-!
# Gauge transformations on slices

A part of a manifold is identified with a part of a cylinder.  Gauge transformations, covariant
derivatives and connections restrict to the slices of the cylinder.  The velocity of the slices of a
connection is the curvature in the direction of the time, up to a covariant derivative.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.sliceForm j t`: the restriction to a slice.
* `FurtherProofs.InstantonKnot.QuaternionBundle.velocity j t A`: the velocity of the slices.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.sliceForm_gaugeTransform`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.sliceForm_covForm`: restrictions to slices.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_velocity_gaugeTransform`: the velocity of
  the transform of a connection.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M (n + 1)} {S : MetricFrame I' N n}
  {F : QuaternionBundle T} {G : QuaternionBundle S} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A a : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} {u ξ : M → ℍ[ℝ]} {t : ℝ}

/-- The restriction of one-forms to the slice of the time `t`. -/
abbrev sliceForm (j : ℝ × N → M) (t : ℝ) : (M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) →ₗ[ℝ]
    N → PiLp 2 fun _ : Fin n => ℍ[ℝ] := restriction (fun y => j (t, y)) (tailForm n ℍ[ℝ])

/-- The velocity of the slices. -/
def velocity (j : ℝ × N → M) (t : ℝ) (A : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) (y : N) :
    PiLp 2 fun _ : Fin n => ℍ[ℝ] := _root_.deriv (fun t => sliceForm j t A y) t

theorem _root_.FurtherProofs.InstantonKnot.MetricBundle.IsSmoothAt.slice {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle S V}
    {f : ℝ × N → V} {y : N}
    (hf : G.cylinder.IsSmoothAt f (t, y)) : G.IsSmoothAt (fun y => f (t, y)) y :=
  (MetricBundle.isSmoothAt_iff (F := G) (S.cylinder.mem_source_index (t, y))).2
    (ContMDiffAt.comp (f := fun y => (t, y)) y hf (contMDiffAt_const.prodMk contMDiffAt_id))

variable (h : G.cylinder.IsIdentification F.toMetricBundle j) (ht : ∀ y, (t, y) ∈ j.source)
include h ht

theorem isSmooth_slice (hξ : F.IsSmooth ξ) : G.IsSmooth fun y => ξ (j (t, y)) :=
  MetricBundle.isSmooth_iff.2 fun y =>
    ((h.isSmoothAt_comp_iff (ht y)).2 (hξ.isSmoothAt _)).slice (G := G.toMetricBundle)

theorem mem_gaugeGroup_slice (hu : u ∈ F.gaugeGroup) : (fun y => u (j (t, y))) ∈ G.gaugeGroup :=
  ⟨isSmooth_slice h ht hu.1, fun _ => hu.2 _⟩

theorem deriv_slice (hξ : F.IsSmooth ξ) (i : Fin n) (y : N) :
    G.deriv i (fun y => ξ (j (t, y))) y = F.deriv i.succ ξ (j (t, y)) := by
  have h1 := hξ.isDiffAt (j (t, y))
  rw [← h.deriv_comp (ht y) h1]
  exact (MetricBundle.cylinder_deriv_succ ((h.isDiffAt_comp_iff (ht y)).2 h1) i).symm

/-- The slices of the transform of a connection. -/
theorem sliceForm_gaugeTransform (hu : F.IsSmooth u) (A : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) :
    sliceForm j t (F.gaugeTransform u A) =
      G.gaugeTransform (fun y => u (j (t, y))) (sliceForm j t A) :=
  funext fun y => PiLp.ext fun i => by
    rw [gaugeTransform_apply, deriv_slice h ht hu]
    rfl

theorem sliceForm_covForm (hξ : F.IsSmooth ξ) (A : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) :
    sliceForm j t (F.covForm A ξ) = G.covForm (sliceForm j t A) fun y => ξ (j (t, y)) :=
  funext fun y => PiLp.ext fun i => by
    rw [covForm_apply, deriv_slice h ht hξ]
    rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [BoundarylessManifold I' N]

theorem isConnection_slice (ha : F.IsConnection a) : G.IsConnection (sliceForm j t a) :=
  ⟨MetricBundle.isSmooth_iff.2 fun y => (G.isParallel_tailForm.isSmoothAt
    ((h.forms.isSmoothAt_comp_iff (ht y)).2 (ha.1.isSmoothAt _))).slice, fun _ _ => ha.2 _ _⟩

theorem isSmooth_slice_zero (ha : F.IsConnection a) : G.IsSmooth fun y => a (j (t, y)) 0 :=
  MetricBundle.isSmooth_iff.2 fun y => ((isParallel_fstL.comp
    ((G.isParallel_cylinder_prod G.forms).comp G.isParallel_consForm.symm)).isSmoothAt
      ((h.forms.isSmoothAt_comp_iff (ht y)).2 (ha.1.isSmoothAt _))).slice

theorem hasDerivAt_slice (ha : F.IsConnection a) (y : N) :
    HasDerivAt (fun t => sliceForm j t a y) (velocity j t a y) t :=
  (MetricBundle.hasDerivAt_cylinder (G.isParallel_tailForm.isDiffAt
    ((h.forms.isDiffAt_comp_iff (ht y)).2 (ha.1.isDiffAt _)))).differentiableAt.hasDerivAt

theorem isConnection_velocity (ha : F.IsConnection a) : G.IsConnection (velocity j t a) := by
  refine ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => ?_⟩
  · have h1 := G.isParallel_tailForm.isSmoothAt
      ((h.forms.isSmoothAt_comp_iff (ht y)).2 (ha.1.isSmoothAt _))
    have h2 := (isParallel_fstL.comp ((G.forms.isParallel_cylinder_prod G.forms.forms).comp
      G.forms.isParallel_consForm.symm)).isSmoothAt h1.gradient
    refine h2.slice.congr_of_eventuallyEq (.of_forall fun y' => ?_)
    exact (MetricBundle.cylinder_deriv_zero (F := G.forms) (p := (t, y'))
      (G.isParallel_tailForm.isDiffAt
        ((h.forms.isDiffAt_comp_iff (ht y')).2 (ha.1.isDiffAt _)))).symm
  · let L : (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] ℝ :=
      { toFun := fun v => (v i).re
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice h ht ha y)
    exact (h1.congr_of_eventuallyEq (.of_forall fun t' => (ha.2 _ _).symm)).unique
      (hasDerivAt_const t 0)

variable [BoundarylessManifold I M]

theorem curvature_slice (hA : F.IsConnection A) (i : Fin n) (y : N) :
    F.curvature A 0 i.succ (j (t, y)) =
      velocity j t A y i - G.covForm (sliceForm j t A) (fun y => A (j (t, y)) 0) y i := by
  have h1 := hA.1.isDiffAt (j (t, y))
  have h2 := (h.forms.isDiffAt_comp_iff (ht y)).2 h1
  rw [← curvature_comp h (ht y) h1, curvature_cylinder_zero h2]
  have h3 := MetricBundle.hasDerivAt_cylinder (G.isParallel_tailForm.isDiffAt h2)
  have h4 : velocity j t A y i = _root_.deriv (fun t => A (j (t, y)) i.succ) t := by
    have h5 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt t h3
    exact (congrArg (fun v : PiLp 2 fun _ : Fin n => ℍ[ℝ] => v i) h3.deriv).trans h5.deriv.symm
  have h5 (p q r s : ℍ[ℝ]) : p - q + ⁅r, s⁆ = p - (q + ⁅s, r⁆) := by
    rw [Ring.lie_def, Ring.lie_def]
    abel
  rw [h4, covForm_apply]
  exact h5 _ _ _ _

/-- **The velocity of the slices of a gauge transform** is conjugate to that of the slices, up to a
covariant derivative. -/
theorem exists_velocity_gaugeTransform [T2Space M] (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) :
    ∃ ξ, G.IsSmooth ξ ∧ (∀ y, (ξ y).re = 0) ∧ velocity j t (F.gaugeTransform u A) =
      conjForm (fun y => u (j (t, y))) (velocity j t A) +
        G.covForm (sliceForm j t (F.gaugeTransform u A)) ξ := by
  have hB := hA.gaugeTransform hu
  have hC := hA.conjForm hu
  have h1 := isSmooth_slice_zero h ht hB
  have h2 := isSmooth_slice_zero h ht hC
  have hv := mem_gaugeGroup_slice h ht hu
  refine ⟨_, h1.sub h2, fun y => ?_, funext fun y => PiLp.ext fun i => ?_⟩
  · rw [Quaternion.re_sub, hB.2, hC.2, sub_zero]
  · have h3 := curvature_slice h ht hB i y
    have h4 := curvature_slice h ht hA i y
    rw [curvature_gaugeTransform (hA.1.isDiffAt _) (hu.1.isSmoothAt _)
      (ne_zero_of_mem_gaugeGroup hu _), h4] at h3
    have h5 := covForm_gaugeTransform (A := sliceForm j t A) (hv.1.isSmoothAt y)
      (ne_zero_of_mem_gaugeGroup hv y) ((isSmooth_slice_zero h ht hA).isDiffAt y) i
    have h6 : G.covForm (sliceForm j t (F.gaugeTransform u A)) (fun y =>
        F.gaugeTransform u A (j (t, y)) 0 - conjForm u A (j (t, y)) 0) y i =
          G.covForm (sliceForm j t (F.gaugeTransform u A))
            (fun y => F.gaugeTransform u A (j (t, y)) 0) y i -
          G.covForm (sliceForm j t (F.gaugeTransform u A))
            (fun y => conjForm u A (j (t, y)) 0) y i := by
      rw [covForm_apply, covForm_apply, covForm_apply, MetricBundle.deriv_sub (h1.isDiffAt y)
        (h2.isDiffAt y), Ring.lie_def, Ring.lie_def, Ring.lie_def]
      noncomm_ring
    rw [← sliceForm_gaugeTransform h ht hu.1] at h5
    have h7 : G.covForm (sliceForm j t (F.gaugeTransform u A)) (fun y => conjForm u A (j (t, y)) 0)
      y i = _ := h5
    rw [Pi.add_apply, PiLp.add_apply, h6, h7, eq_add_of_sub_eq h3.symm, mul_sub, sub_mul]
    have h8 (p q r : ℍ[ℝ]) : p - q + r = p + (r - q) := by abel
    exact h8 _ _ _

end FurtherProofs.InstantonKnot.QuaternionBundle
