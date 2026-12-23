/-
Sums along a circle on which a closed four-manifold is pinched off.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.OtherEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sum

/-!
# Pinched sums

The cylinder over a three-manifold and a closed four-manifold `X` are joined along a circle.  If the
circle in `X` shrinks to a point, then most of `X` lies behind a thin neck in the sum: the metrics
on the sum look like the connected sum with `X`.

## Main definitions

* `FurtherProofs.InstantonKnot.CircleSum.cylinderPart`: the part with the equation of the
  cylinder.
* `FurtherProofs.InstantonKnot.CircleSum.IsPinched`: metrics for which `X` is pinched off.
* `FurtherProofs.InstantonKnot.IsUnpinched`: parts of the sum on the other side.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X : Type*}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] {T' : MetricFrame I' X 4}
  {ι : Type*} (l : Filter ι) (G : ι → T.Stretch)

/-- The set `K` is not pinched off together with `X`, and the metrics on it do not degenerate. -/
structure IsUnpinched (p : X) (e : ι → OpenPartialHomeomorph X M) (K : Set M) : Prop where
  eventually_disjoint {V : Set X} : V ∈ 𝓝 p → ∀ᶠ i in l, Disjoint K (e i '' Vᶜ)
  exists_distortion_le : ∃ b, ∀ᶠ i in l, ∀ x ∈ K, (G i).distortion x ≤ b

namespace CircleSum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Type*} [TopologicalSpace L] {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ}
  (S : CircleSum Y L M u ℓ)

/-- The part of the sum with the equation of the cylinder. -/
def cylinderPart : Set M := S.outer '' (tubeBox S.tube (S.size 2))ᶜ

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  (F : QuaternionBundle T) (F' : QuaternionBundle T')

/-- For the metrics `G` the closed manifold `X` without smaller and smaller neighbourhoods of `p`
lies in the sum, by the maps `e` and up to factors.  The terms `Q` of the equation vanish there and
tend to zero. -/
structure IsPinched (Q : ι → (M → FormSpace) → M → FormSpace) (p : X)
    (e : ι → OpenPartialHomeomorph X M) : Prop where
  exists_isIsometry (i : ι) : ∃ (c : ℝ) (C : T'.Stretch), (∀ x, C.toFun x = c • 1) ∧
    (T'.stretch C).IsIsometry (T.stretch (G i)) (e i)
  exists_isCovered (i : ι) : ∃ U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
    (∀ x p q, U x (p * q) = U x p * U x q) ∧ F'.IsCovered F.toMetricBundle (e i) U
  eventually_compl_subset {V : Set X} : V ∈ 𝓝 p → ∀ᶠ i in l, Vᶜ ⊆ (e i).source
  disjoint (i : ι) : Disjoint (e i).target S.cylinderPart
  term_eq_zero {i : ι} {A : M → FormSpace} {x : M} :
    F.IsConnection A → x ∈ (e i).target → Q i A x = 0
  exists_tendsto_zero : ∃ δ : ι → ℝ, Tendsto δ l (𝓝 0) ∧ ∀ i A, F.IsConnection A →
    ∫ x in S.cylinderPartᶜ, ∑ m : Fin 3, ‖Q i A x m.succ‖ ^ 2 ∂(T.stretch (G i)).volume ≤ δ i

end CircleSum

end FurtherProofs.InstantonKnot
