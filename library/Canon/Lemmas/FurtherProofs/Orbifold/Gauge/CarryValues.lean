/-
Real values of the deformation operator over orbifolds are carried by isomorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarryForm
import Canon.Lemmas.FurtherProofs.Orbifold.Good.FourthPower

/-!
# Self-dual two-forms on isomorphic orbifolds

A map of bundles over an isomorphism of orbifolds of dimension four carries pairs of a real function
and a real self-dual two-form to such pairs, by the matrices between the frames.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isSmooth_valueTurn`
-/

open scoped Manifold Matrix Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap_apply_eq re_apply_of_map_mul)
open FurtherProofs.PropertyP (valueTurn)

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' 4} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin 4) (Fin 4) ℝ}
  {b : X' → PropertyP.FormSpace}

/-- **Real functions and self-dual two-forms** are carried over by the matrices between the
frames. -/
theorem IsBundleMap.isSmooth_valueTurn [I.Boundaryless] [I'.Boundaryless]
    (h : F'.IsBundleMap F j U B b)
    (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hs : j.source = univ)
    {w : X → PiLp 2 fun _ : Fin 4 => ℝ} (hw : (MetricBundle.trivial T ℝ).values.IsSmooth w) :
    (MetricBundle.trivial T' ℝ).values.IsSmooth fun y =>
      WithLp.toLp 2 (valueTurn (B y) *ᵥ w (j y)) := by
  have h1 := F.isParallel_coe.values.isSmooth hw
  have h2 := F'.isParallel_re.values.isSmooth (MetricBundle.isSmooth_iff.2 fun x =>
    (h.isFibreMap_values hB).isSmoothAt (hs ▸ mem_univ x) (h1.isSmoothAt _))
  refine (congrArg _ (funext fun y => PiLp.ext fun i => ?_)).mp h2
  have h3 (q : ℍ[ℝ]) : ((U y).symm q).re = q.re :=
    re_apply_of_map_mul (fun p q => (U y).injective (by simp [h.map_mul])) q
  rw [InstantonKnot.mapForm_apply, formMap_apply_eq]
  simp [Quaternion.inner_def, h3, Matrix.mulVec, dotProduct]

end FurtherProofs.Orbifold.QuaternionBundle
