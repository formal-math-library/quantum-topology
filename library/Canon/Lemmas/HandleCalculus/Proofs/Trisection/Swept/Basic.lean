/-
Sweeps of the model through a side of its boundary with good tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.TubeDomain
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Boundary

/-!
# Sweeps of the model

A sweep of a side `U` of the boundary of the model is a function on the model with `U` as the
negative part of the boundary, crossed regularly, whose only critical points are the centres of
boxes in which it is a quadratic form of index two.  The linear flow of a box carries the side of
the box backwards straight to the boundary, where it gives tubes, and `U` is a good side of them.

## Main definitions

* `HandleCalculus.Trisect.IsSweepBox k h e W K`: a box with its way to the boundary.
* `HandleCalculus.Trisect.IsSweep k U h e W K S`: a sweep of `U`.
* `HandleCalculus.Trisect.HasSweep k U`: a sweep with its charts off the frontier of `U`.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

open PieceSplitting

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- `e` is a chart on the open set `W` around a compact set `K` in which `h` is a quadratic form of
index two and through which the side of the box runs backwards into the boundary. -/
structure IsSweepBox (k : ℕ) (h : E4 → ℝ) (e : ℂ × ℂ → E4) (W K : Set (ℂ × ℂ)) : Prop where
  /-- The chart is defined on an open set. -/
  isOpen : IsOpen W
  /-- The chart is injective. -/
  injOn : InjOn e W
  /-- The chart is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ p ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ e p
  /-- The function is a quadratic form in the chart. -/
  eq_quadratic : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b ≤ a ∧
    ∀ p ∈ W, h (e p) = b * ‖p.2‖ ^ 2 - a * ‖p.1‖ ^ 2
  /-- The box and the ways are in a compact part of the chart. -/
  isCompact : IsCompact K
  /-- The compact part is in the chart. -/
  subset : K ⊆ W
  /-- The box is in the compact part. -/
  boxDomain_subset : boxDomain ⊆ K
  /-- The closed box is inside the model. -/
  height_neg : ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 2 → ‖p.2‖ ≤ 2 → Model.height k (e p) < 0
  /-- From each point of the side of the box the flow runs backwards inside the model up to the
  boundary. -/
  exists_exit : ∀ p : ℂ × ℂ, ‖p.1‖ = 1 → ‖p.2‖ < 1 → ∃ τ ≤ 0,
    (∀ t ∈ Icc τ 0, boxFlow t p ∈ K) ∧ (∀ t ∈ Ioc τ 0, Model.height k (e (boxFlow t p)) < 0) ∧
      Model.height k (e (boxFlow τ p)) = 0
  /-- In the chart the flow crosses the boundary into the model. -/
  crossing : ∀ p ∈ W, Model.height k (e p) = 0 →
    ∃ d < 0, HasDerivAt (fun t => Model.height k (e (boxFlow t p))) d 0

/-- `h` sweeps the model through the side `U` of its boundary, with the boxes `e` at its critical
points, and `U` is a good side of the tubes `S` in which their sides reach the boundary. -/
structure IsSweep (k : ℕ) (U : Set (boundary k).carrier) (h : E4 → ℝ) {n : ℕ}
    (e : Fin n → ℂ × ℂ → E4) (W K : Fin n → Set (ℂ × ℂ))
    (S : Fin n → ℝ × ℂ → (boundary k).carrier) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ h
  /-- The side is the negative part of the boundary. -/
  neg_iff : ∀ y, h (incl y) < 0 ↔ y ∈ U
  /-- Its frontier is the zero part. -/
  zero_iff : ∀ y, h (incl y) = 0 ↔ y ∈ frontier U
  /-- On the frontier the function is regular along the boundary. -/
  regular : ∀ q ∈ frontier (Trisection.model k), h q = 0 →
    ∃ v, fderiv ℝ (Model.height k) q v = 0 ∧ fderiv ℝ h q v ≠ 0
  /-- On the negative part it rises into the model. -/
  rise_in : ∀ q ∈ frontier (Trisection.model k), h q < 0 →
    ∃ v, fderiv ℝ (Model.height k) q v < 0 ∧ 0 < fderiv ℝ h q v
  /-- On the positive part it rises out of the model. -/
  rise_out : ∀ q ∈ frontier (Trisection.model k), 0 < h q →
    ∃ v, 0 < fderiv ℝ (Model.height k) q v ∧ 0 < fderiv ℝ h q v
  /-- The boxes. -/
  isSweepBox : ∀ i, IsSweepBox k h (e i) (W i) (K i)
  /-- The charts are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (e i '' W i) (e j '' W j)
  /-- The critical points in the model are the centres of the boxes. -/
  critical_iff : ∀ q ∈ Trisection.model k, fderiv ℝ h q = 0 ↔ ∃ i, e i 0 = q
  /-- The tubes. -/
  isTubes : IsTubes S
  /-- The tubes are where the sides of the boxes reach the boundary. -/
  exists_flow : ∀ i s w, ∃ t ≤ 0, (∀ t' ∈ Icc t 0, boxFlow t' (boxSide (s, w)) ∈ K i) ∧
    incl (S i (s, w)) = e i (boxFlow t (boxSide (s, w)))
  /-- The side is good for the tubes. -/
  exists_isGoodSide : ∃ g, IsTubeFun S (3 / 4) g ∧ IsGoodSide g (tubeDomain S (3 / 4)) U

/-- There is a sweep of `U` whose charts meet the boundary only in `U`, away from its frontier. -/
def HasSweep (k : ℕ) (U : Set (boundary k).carrier) : Prop :=
  ∃ (n : ℕ) (h : E4 → ℝ) (e : Fin n → ℂ × ℂ → E4) (W K : Fin n → Set (ℂ × ℂ))
    (S : Fin n → ℝ × ℂ → (boundary k).carrier),
    IsSweep k U h e W K S ∧ ∀ i, closure (incl ⁻¹' (e i '' W i)) ⊆ U

end HandleCalculus.Trisect

end
