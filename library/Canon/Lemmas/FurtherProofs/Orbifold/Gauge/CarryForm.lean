/-
Real one-forms over orbifolds are carried by isomorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Product

/-!
# One-forms on isomorphic orbifolds

A map of bundles over an isomorphism of orbifolds carries real one-forms to real one-forms, by the
matrices between the frames.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isSmooth_mulVec`
-/

open scoped Manifold Matrix Quaternion
open Set Manifold
open FurtherProofs.InstantonKnot (formMap_apply_eq re_apply_of_map_mul)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}

/-- Real functions are sections. -/
theorem isParallel_coe (F : QuaternionBundle T) : IsParallel (MetricBundle.trivial T ℝ)
    F.toMetricBundle (LinearMap.toSpanSingleton ℝ ℍ[ℝ] 1) where
  turn {k x} _ r := by
    rw [LinearMap.toSpanSingleton_apply, map_smul]
    exact congrArg (r • ·) (F.onCover.turn_one k x)
  form {k x} _ i r := by
    rw [LinearMap.toSpanSingleton_apply, map_smul]
    exact (congrArg (r • ·) (F.onCover.form_one k i x)).trans
      ((smul_zero r).trans (zero_smul ℝ (1 : ℍ[ℝ])).symm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin n) (Fin n) ℝ}
  {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Real one-forms** are carried over by the matrices between the frames. -/
theorem IsBundleMap.isSmooth_mulVec [I.Boundaryless] [I'.Boundaryless]
    (h : F'.IsBundleMap F j U B b) (hs : j.source = univ) {w : X → PiLp 2 fun _ : Fin n => ℝ}
    (hw : (MetricBundle.trivial T ℝ).forms.IsSmooth w) :
    (MetricBundle.trivial T' ℝ).forms.IsSmooth fun y => WithLp.toLp 2 (B y *ᵥ w (j y)) := by
  have h1 := F.isParallel_coe.forms.isSmooth hw
  have h2 := F'.isParallel_re.forms.isSmooth (MetricBundle.isSmooth_iff.2 fun x =>
    h.isSmoothAt_form (hs ▸ mem_univ x) (h1.isSmoothAt _))
  refine (congrArg _ (funext fun y => PiLp.ext fun i => ?_)).mp h2
  have h3 (q : ℍ[ℝ]) : ((U y).symm q).re = q.re :=
    re_apply_of_map_mul (fun p q => (U y).injective (by simp [h.map_mul])) q
  rw [InstantonKnot.mapForm_apply, formMap_apply_eq]
  simp [Quaternion.inner_def, h3, Matrix.mulVec, dotProduct]

end FurtherProofs.Orbifold.QuaternionBundle
