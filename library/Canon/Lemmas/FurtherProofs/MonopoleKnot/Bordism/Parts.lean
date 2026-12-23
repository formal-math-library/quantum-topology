/-
Open parts of four-manifolds as bordisms between framed three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Parts of four-manifolds

An open part of an oriented four-manifold is a bordism for some metric if it looks like half
cylinders near its ends.  These begin a little before the time zero, so there is room for a metric
which is a product from the time zero on.

## Main definitions

* `FurtherProofs.MonopoleKnot.HasEnds T U e e'`: the part `U` has the ends `e` and `e'`.
* `FurtherProofs.MonopoleKnot.Bordism.IsEmbedded X T U e e' a`: the bordism `X` is this part.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {m n : ℕ} {Y : Fin m → FramedSlice}
  {Y' : Fin n → FramedSlice}

/-- The open part `U` of the four-manifold `M` with the orientation of `T` has the ends `e i` at
negative and `e' i` at positive times. -/
structure HasEnds (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4) (U : Set M)
    (e : ∀ i, OpenPartialHomeomorph (ℝ × (Y i).Slice) M)
    (e' : ∀ i, OpenPartialHomeomorph (ℝ × (Y' i).Slice) M) : Prop where
  isOpen : IsOpen U
  source_incoming (i : Fin m) : (e i).source = {p | p.1 < 2⁻¹}
  source_outgoing (i : Fin n) : (e' i).source = {p | -2⁻¹ < p.1}
  isPositive_incoming (i : Fin m) : (Y i).metric.cylinder.IsPositive T (e i)
  isPositive_outgoing (i : Fin n) : (Y' i).metric.cylinder.IsPositive T (e' i)
  target_incoming (i : Fin m) : (e i).target ⊆ U
  target_outgoing (i : Fin n) : (e' i).target ⊆ U
  /-- The ends have no limits in the part. -/
  isClosed_incoming (i : Fin m) : IsClosed (Subtype.val ⁻¹' (e i '' {p | p.1 ≤ 0}) : Set U)
  isClosed_outgoing (i : Fin n) : IsClosed (Subtype.val ⁻¹' (e' i '' {p | 0 ≤ p.1}) : Set U)
  disjoint : Pairwise (onFun Disjoint (Sum.elim (fun i => (e i).target) fun i => (e' i).target))
  isCompact (r : ℝ) : 0 ≤ r → IsCompact (U \ ((⋃ i, e i '' {p | p.1 < -r}) ∪
    ⋃ i, e' i '' {p | r < p.1}))
  /-- Each component has an end. -/
  exists_mem_target (x : M) : x ∈ U → ∃ y ∈ connectedComponentIn U x,
    (∃ i, y ∈ (e i).target) ∨ ∃ i, y ∈ (e' i).target

/-- The bordism `X` is the open part `U` of the four-manifold with the orientation of `T`, with the
ends `e` and `e'`. -/
structure Bordism.IsEmbedded (X : Bordism Y Y') (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4)
    (U : Set M) (e : ∀ i, ℝ × (Y i).Slice → M) (e' : ∀ i, ℝ × (Y' i).Slice → M)
    (a : OpenPartialHomeomorph X.Space M) : Prop extends X.frame.IsPositive T a where
  source_eq : a.source = univ
  target_eq : a.target = U
  incoming (i : Fin m) (p : ℝ × (Y i).Slice) : p.1 < 0 → a ((X.incoming i).map p) = e i p
  outgoing (i : Fin n) (p : ℝ × (Y' i).Slice) : 0 < p.1 → a ((X.outgoing i).map p) = e' i p

end FurtherProofs.MonopoleKnot
