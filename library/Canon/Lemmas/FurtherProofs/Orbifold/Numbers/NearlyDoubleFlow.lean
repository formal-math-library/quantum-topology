/-
The spectral flow to a gauge transform over an orbifold with vertices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.NearlyDouble
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.Fragments
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.LocalDegree
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.LocalModel
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.PerturbedFlow

/-!
# Flow to gauge transforms over orbifolds with vertices

Over a closed three-dimensional orbifold whose singular set has finitely many vertices, the spectral
flow of the perturbed Hessians from a connection to a gauge transform of it is four times the
difference of the values of the Chern-Simons function.  The square of the gauge transformation is a
product of one which is joined to the identity and of some which are the identity off small sets;
these small sets are parts of quotients by involutions.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.exists_isSliceFlow_gaugeTransform`: the flow.
* `FurtherProofs.Orbifold.HasIndexStep.exists_int_chernSimonsDifference`: the flow and the index
  which is lost in bubbles are multiples of the same number.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Module
open FurtherProofs.InstantonKnot (inner_pairSymbol isDiracSymbol_pairSymbol pairSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : X → ℍ[ℝ]}

/-- Squares of gauge transformations have degrees. -/
private theorem QuaternionBundle.exists_hasDegree_mul_self [IsNearlyDouble I X]
    (hu : u ∈ F.gaugeGroup) : ∃ m, F.HasDegree (u * u) m := by
  obtain ⟨P, hP, h⟩ := IsNearlyDouble.exists_finite (I := I) (X := X)
  let S : Submonoid (X → ℍ[ℝ]) :=
    { carrier := {v | ∃ m, F.HasDegree v m}
      mul_mem' := fun ⟨m, hm⟩ ⟨l, hl⟩ => ⟨m + l, hm.mul hl⟩
      one_mem' := ⟨0, QuaternionBundle.hasDegree_zero (w := fun _ => 1) (one_mem _)
        (fun _ _ _ => rfl) fun _ _ _ => rfl⟩ }
  refine QuaternionBundle.mul_self_mem (S := S) hP h
    (fun w hw h0 v h1 => ⟨0, QuaternionBundle.hasDegree_zero hw h0 h1⟩) (fun x hx => ?_) hu
  obtain ⟨Y, _, _, _, _, _, T', F', j, hxj, hj⟩ := F.exists_isInvolutive
    IsNearlyDouble.isSharp (h (lift x) (by rwa [proj_lift]))
  borelize Y
  exact ⟨j.source, j.open_source.mem_nhds hxj, fun v hv ⟨K, hKj, hK, hv1⟩ =>
    QuaternionBundle.exists_hasDegree_of_isIdentification hj hv hK hKj hv1⟩

/-- **The spectral flow of the perturbed Hessians to a gauge transform** is four times the
difference of the values of the Chern-Simons function, and twice this difference is an integer. -/
theorem SliceTerm.exists_isSliceFlow_gaugeTransform [IsNearlyDouble I X] (S : SliceTerm F)
    (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) :
    ∃ m : ℤ, 2 * F.chernSimonsDifference A (F.gaugeTransform u A) = m ∧
      IsSliceFlow (F := F.imaginaryPairs) pairSymbol (S.hessian hA)
        (S.hessian (hA.gaugeTransform hu)) (2 * m) := by
  obtain ⟨m, hm⟩ := QuaternionBundle.exists_hasDegree_mul_self hu
  obtain ⟨h1, h2⟩ := hm.of_mul_self hu hA
  have hB := hA.gaugeTransform hu
  obtain ⟨K, hK⟩ := S.exists_isExtension_hessian hA
  obtain ⟨L, hL⟩ := S.exists_isExtension_hessian hB
  have h3 : IsSliceFlow pairSymbol (S.hessian hA) (S.hessian hB) _ := ⟨K, L, hK, hL, rfl⟩
  rw [h3.eq_of_map F.isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol inner_pairSymbol
    (S.isSymmetric_hessian hA) (QuaternionBundle.isSymmetric_hessian hA.1)
    (S.isSymmetric_hessian hB) (QuaternionBundle.isSymmetric_hessian hB.1) h2
    (QuaternionBundle.conjPairs hu) (fun p => (S.hessian_gaugeTransform hA hu p).symm)
    fun p => (QuaternionBundle.hessian_gaugeTransform hA hu p).symm] at h3
  exact ⟨m, h1, h3⟩

/-- **Gauge transformations** change the index by multiples of the index which is lost in
bubbles. -/
theorem HasIndexStep.exists_int_chernSimonsDifference [IsNearlyDouble I X] {ν : ℕ}
    (h : HasIndexStep ν I X) (hν : ν ∣ 4) (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) :
    ∃ m : ℤ, 4 * F.chernSimonsDifference A (F.gaugeTransform u A) = ν * m := by
  obtain ⟨k, hk⟩ := hν
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · obtain ⟨m, hm, -⟩ := (0 : SliceTerm F).exists_isSliceFlow_gaugeTransform hA hu
    have h1 : (4 : ℝ) = ν * (2 * l) := by exact_mod_cast hk
    exact ⟨l * m, by rw [h1, Int.cast_mul, ← hm, Int.cast_natCast]; ring⟩
  · obtain rfl : ν = 4 := by
      have h1 : ν ≤ 4 := Nat.le_of_dvd (by norm_num) ⟨_, hk⟩
      interval_cases ν <;> omega
    obtain ⟨m, hm⟩ := F.exists_int_chernSimonsDifference (hasOrder_two_iff.1 h.hasOrder) hA hu
    exact ⟨m, by rw [hm, Nat.cast_ofNat]⟩

end FurtherProofs.Orbifold
