/-
The perturbed Hessian of a path of sections at a path of connections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PathTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceHessian

/-!
# The perturbed Hessian at a path of connections

The extended Hessians of a perturbed Chern-Simons function at a smooth path of connections carry a
smooth path of sections to a smooth path.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.isSmooth_hessian_path`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.PropertyP (formBracket)
open FurtherProofs.InstantonKnot (consForm consForm_hessianBracket headForm hessianBracket
  imaginary pairsIn valuesIn)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}

omit [MeasurableSpace E] [BorelSpace E] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] in
/-- The bracket of one-forms over the cylinder is parallel. -/
private theorem isParallelPairing_cylinder (F : QuaternionBundle T) : IsParallelPairing
    F.cylinder.forms F.cylinder.forms F.cylinder.forms formBracket.toLinearMap₁₂ :=
  F.toMetricBundle.cylinder_values ▸ F.cylinder.isParallelPairing_formBracket

omit [MeasurableSpace E] [BorelSpace E] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] in
/-- The bracket with a path of connections is smooth. -/
private theorem isSmooth_hessianBracket {b : ℝ × N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {u : ℝ × N → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])} (hb : F.forms.cylinder.IsSmooth b)
    (hu : (F.toMetricBundle.prod F.forms).cylinder.IsSmooth u) :
    (F.toMetricBundle.prod F.forms).cylinder.IsSmooth fun q => hessianBracket (b q) (u q) := by
  have h4 : (fun q => hessianBracket (b q) (u q)) = fun q =>
      (consForm 3 ℍ[ℝ]).symm (formBracket (headForm 3 ℍ[ℝ] (b q)) (consForm 3 ℍ[ℝ] (u q))) :=
    funext fun p => by rw [← consForm_hessianBracket, LinearIsometryEquiv.symm_apply_apply]
  rw [h4]
  exact F.toMetricBundle.isParallel_consForm.symm.isSmooth ((isParallelPairing_cylinder F).isSmooth
    (F.toMetricBundle.isParallel_headForm.isSmooth hb)
      (F.toMetricBundle.isParallel_consForm.isSmooth hu))

/-- **The perturbed Hessians at a path of connections** carry smooth paths to smooth paths. -/
theorem SliceTerm.isSmooth_hessian_path (S : SliceTerm F) (hA : F.IsConnectionPath A)
    (hu : F.imaginaryPairs.cylinder.IsSmooth u) : F.imaginaryPairs.cylinder.IsSmooth fun p =>
      S.hessian (hA.isConnection p.1) (hu.path p.1) p.2 := by
  have hi := F.isInvariant_imaginary.prod F.isInvariant_imaginary.forms
  have h0 : F.forms.IsSmooth 0 := MetricBundle.isSmooth_zero
  have h1 : (F.toMetricBundle.prod F.forms).cylinder.IsSmooth fun p : ℝ × N => (u p).1 :=
    (MetricBundle.isParallel_subtype hi).cylinder.isSmooth hu
  have h2 : F.IsConnectionPath fun t y => (u (t, y)).1.snd :=
    ⟨((isParallel_sndL (F := F.toMetricBundle) (F' := F.forms)).comp
      (MetricBundle.isParallel_subtype _)).cylinder.isSmooth hu, fun t y i => (u (t, y)).2.2 i⟩
  have h3 : (F.toMetricBundle.cylinder.prod F.forms.cylinder).IsSmooth fun p : ℝ × N =>
      WithLp.toLp 2 ((0 : ℍ[ℝ]), S.deriv (A p.1) (fun y => (u (p.1, y)).1.snd) p.2) :=
    MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero,
      (S.isConnectionPath_deriv hA h2).isSmooth⟩
  have h4 : (F.toMetricBundle.prod F.forms).cylinder.IsSmooth fun p : ℝ × N =>
      WithLp.toLp 2 ((0 : ℍ[ℝ]), S.deriv (A p.1) (fun y => (u (p.1, y)).1.snd) p.2) := h3
  have h5 := (MetricBundle.isParallel_projection hi).cylinder.isSmooth
    ((isSmooth_hessianBracket hA.isSmooth h1).add h4)
  refine (funext fun p => ?_ : _ = fun p : ℝ × N => S.hessian (hA.isConnection p.1)
    (hu.path p.1) p.2) ▸ (QuaternionBundle.isSmooth_hessian_path h0 hu).add h5
  have h6 : hessianBracket (A p.1 p.2) (u p).1 +
      WithLp.toLp 2 ((0 : ℍ[ℝ]), S.deriv (A p.1) (fun y => (u (p.1, y)).1.snd) p.2) =
        (S.hessian (hA.isConnection p.1) (hu.path p.1) p.2 - F.hessian h0 (hu.path p.1) p.2).1 := by
    have h7 := QuaternionBundle.coe_hessian (hA.isConnection p.1).1 (hu.path p.1) p.2
    have h8 := QuaternionBundle.coe_hessian h0 (hu.path p.1) p.2
    rw [Pi.zero_apply, map_zero, LinearMap.zero_apply, add_zero] at h8
    rw [Submodule.coe_sub, h8, eq_sub_iff_add_eq, add_right_comm, add_comm (hessianBracket _ _)]
    exact congrArg (· + _) h7.symm
  refine (congrArg (F.hessian h0 (hu.path p.1) p.2 + ·) ((congrArg _ h6).trans
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _))).trans (add_sub_cancel _ _)

end FurtherProofs.Orbifold
