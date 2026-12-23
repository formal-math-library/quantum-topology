/-
Subbundles of metric bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Restrict
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms

/-!
# Subbundles over orbifolds

A subspace of the fibre which is preserved by the gauges and by the connection is the fibre of a
metric bundle.  So the imaginary part of a bundle of quaternion algebras, and the forms with values
in it, are bundles of their own.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsInvariant`: the subspaces which are preserved.
* `FurtherProofs.Orbifold.MetricBundle.restrict`: the subbundle.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSmooth_restrict`,
  `FurtherProofs.Orbifold.MetricBundle.coe_deriv_restrict`: sections of the subbundle are
  sections of the bundle, with the same derivatives.
* `FurtherProofs.Orbifold.MetricBundle.isParallel_subtype`,
  `FurtherProofs.Orbifold.MetricBundle.isParallel_projection`: the inclusion and the orthogonal
  projection are parallel.
* `FurtherProofs.Orbifold.QuaternionBundle.isInvariant_imaginary`: the imaginary part of a bundle
  of quaternion algebras.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (imaginary valuesIn)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {V₀ : Submodule ℝ V}

namespace MetricBundle

/-- The gauges and the connection preserve the subspace `V₀` of the fibre. -/
def IsInvariant (F : MetricBundle T V) (V₀ : Submodule ℝ V) : Prop := F.cover.IsInvariant V₀

variable {F : MetricBundle T V} [FiniteDimensional ℝ V] (h : F.IsInvariant V₀)

/-- The bundle with an invariant subspace as fibre. -/
def restrict : MetricBundle T V₀ where
  cover := InstantonKnot.MetricBundle.restrict h
  turn_carry hm hk := LinearIsometryEquiv.ext fun p =>
    Subtype.ext (congrArg (fun L : V ≃ₗᵢ[ℝ] V => L p) (F.turn_carry hm hk))
  form_carry i hm hk := LinearMap.ext fun p =>
    Subtype.ext (congrArg (fun L : V →ₗ[ℝ] V => L p) (F.form_carry i hm hk))

variable {w : X → V₀} {x : X}

/-- The smooth sections of a subbundle. -/
theorem isSmooth_restrict : (restrict h).IsSmooth w ↔ F.IsSmooth fun x => (w x : V) :=
  InstantonKnot.MetricBundle.isSmooth_restrict h

theorem isDiffAt_restrict : (restrict h).IsDiffAt w x ↔ F.IsDiffAt (fun x => (w x : V)) x :=
  ⟨fun h' => V₀.subtypeL.contDiff.comp_contMDiffAt h',
    fun h' => (V₀.orthogonalProjectionOnto.contDiff.comp_contMDiffAt h').congr_of_eventuallyEq
      (.of_forall fun _ => (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm)⟩

/-- The derivatives of the sections of a subbundle. -/
theorem coe_deriv_restrict (i : Fin n) (w : X → V₀) (x : X) :
    ((restrict h).deriv i w x : V) = F.deriv i (fun x => (w x : V)) x :=
  InstantonKnot.MetricBundle.coe_deriv_restrict h i _ _

/-- The inclusion of a subbundle is parallel. -/
theorem isParallel_subtype : IsParallel (restrict h) F V₀.subtype :=
  InstantonKnot.MetricBundle.isParallel_subtype h

/-- The orthogonal projection to a subbundle is parallel. -/
theorem isParallel_projection : IsParallel F (restrict h) V₀.orthogonalProjectionOnto :=
  InstantonKnot.MetricBundle.isParallel_projection h

include h in
/-- The forms with values in a subbundle. -/
theorem IsInvariant.forms : F.forms.IsInvariant (valuesIn n V₀) :=
  InstantonKnot.MetricBundle.IsInvariant.forms h

end MetricBundle

/-- The imaginary part of a bundle of quaternion algebras. -/
theorem QuaternionBundle.isInvariant_imaginary (F : QuaternionBundle T) :
    F.IsInvariant imaginary := F.onCover.isInvariant_imaginary

end FurtherProofs.Orbifold
