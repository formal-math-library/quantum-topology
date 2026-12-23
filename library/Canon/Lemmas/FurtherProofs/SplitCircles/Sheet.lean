/-
Flat gauges along a map from a vector space to a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Value

/-!
# Flat sheets

A map from an open part of a vector space to a manifold is a flat sheet of a bundle if it is a local
diffeomorphism and the bundle with its connection becomes trivial along it.  Forms on the manifold
with values in the bundle are then forms on the vector space with values in the quaternions.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet F s q U`: flat sheets.
* `FurtherProofs.InstantonKnot.MetricFrame.pullForm T q U a`: one-forms along a sheet.
* `FurtherProofs.InstantonKnot.MetricFrame.pullArea T q U b`: two-forms along a sheet.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The one-form `a` along the map `q`, where the isometries `U` identify the fibres with the
quaternions. -/
def MetricFrame.pullForm [FiniteDimensional ℝ V] (T : MetricFrame I N n) (q : V → N)
    (U : V → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : V) : V →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap ((U p).toLinearMap ∘ₗ T.value (a (q p)) (q p) ∘ₗ
    (mfderiv 𝓘(ℝ, V) I q p).toLinearMap)

/-- The two-form along the map `q` whose component on the vectors `i + 1` and `i + 2` of the frame
is `b i`. -/
def MetricFrame.pullArea (T : MetricFrame I N 3) (q : V → N) (U : V → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (p v w : V) : ℍ[ℝ] :=
  U p (∑ i, (T.coeff (i + 1) (q p) (mfderiv 𝓘(ℝ, V) I q p v) *
      T.coeff (i + 2) (q p) (mfderiv 𝓘(ℝ, V) I q p w) -
    T.coeff (i + 2) (q p) (mfderiv 𝓘(ℝ, V) I q p v) *
      T.coeff (i + 1) (q p) (mfderiv 𝓘(ℝ, V) I q p w)) • b (q p) i)

/-- The map `q` is a local diffeomorphism on the open set `s`, and the isometries `U` identify the
fibres with the quaternions such that the constant functions are parallel sections. -/
structure QuaternionBundle.IsFlatSheet {T : MetricFrame I N n} (F : QuaternionBundle T) (s : Set V)
    (q : V → N) (U : V → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  isOpen : IsOpen s
  contMDiffOn : ContMDiffOn 𝓘(ℝ, V) I ∞ q s
  bijective_mfderiv {p : V} : p ∈ s → Function.Bijective (mfderiv 𝓘(ℝ, V) I q p)
  map_mul {p : V} (a b : ℍ[ℝ]) : p ∈ s → U p (a * b) = U p a * U p b
  isParallelAlong (c : ℍ[ℝ]) : F.IsParallelAlong (fun p : s => q p) fun p => (U p).symm c

end FurtherProofs.InstantonKnot
