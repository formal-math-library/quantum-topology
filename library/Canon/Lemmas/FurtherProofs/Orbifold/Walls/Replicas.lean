/-
Walls in two four-orbifolds which correspond to each other.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Extend
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Basic

/-!
# Walls which correspond

Parts of two four-orbifolds with bundles are the same, up to a compact set on which the metric and
the connection are different.  Walls far away from this set may correspond to each other.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsReplica F' F i U K G`: orbifolds with bundles which
  correspond.
* `FurtherProofs.Orbifold.Wall.IsReplica w' w i K`: walls which correspond.
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I M']
  {T : MetricFrame I M 4} {T' : MetricFrame I M' 4}

/-- The orbifold with the bundle `F'` **corresponds** to the one with the bundle `F` along `i`.  On
the compact set `K` the metrics and the connections are different; there `i` is an isometry for the
metric `G`, and it is covered by the isomorphisms `U` of the fibres. -/
structure QuaternionBundle.IsReplica (F' : QuaternionBundle T') (F : QuaternionBundle T)
    (i : OpenPartialHomeomorph M' M) (U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (K : Set M') (G : T'.Stretch) :
    Prop where
  isCovered : F'.toMetricBundle.IsCovered F.toMetricBundle i U
  map_mul (x : M') (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q
  isCompact : IsCompact K
  isIdentification : F'.toMetricBundle.IsIdentification F.toMetricBundle (i.restr Kᶜ)
  lift_eq {x : M'} : x ∉ K → U x = .refl ℝ ℍ[ℝ]
  isIsometry : (T'.stretch G).IsIsometry T i
  metric_eq_one {x : M'} : x ∉ K → G.toFun x = 1
  isStraight (x : M') : IsStraight (G.toFun x)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {N : SliceDatum J} {r : ℝ}

/-- The walls `w'` and `w` **correspond** along `i`, and they are far away from the set `K`. -/
structure Wall.IsReplica (w' : Wall F' N r) (w : Wall F N r) (i : OpenPartialHomeomorph M' M)
    (K : Set M') : Prop where
  mem_core_iff {x : M'} : x ∈ i.source → (i x ∈ w.core ↔ x ∈ w'.core)
  metric_eq {x : M'} : x ∈ i.source → w.metric.toFun (i x) = w'.metric.toFun x
  map_eq {p : ℝ × N.Slice} : p ∈ w'.map.source → w'.map p ∈ i.source → i (w'.map p) = w.map p
  min_place {x : M'} : x ∈ i.source → min (w.place (i x)) (r + 4) = min (w'.place x) (r + 4)
  disjoint_core : Disjoint K w'.core

/-- Each wall corresponds to itself. -/
theorem Wall.isReplica_refl (w : Wall F N r) : w.IsReplica w (.refl M) ∅ :=
  ⟨fun _ => .rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, empty_disjoint _⟩

end FurtherProofs.Orbifold
