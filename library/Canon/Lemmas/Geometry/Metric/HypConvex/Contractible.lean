/-
Hyperbolically convex balls are contractible.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Hyperbolically convex balls are contractible

The segments from the centre depend continuously on their ends, so a hyperbolically convex ball is
contractible, and a space of which every point is the centre of such a ball is locally path
connected.

## Main results

* `HypConvex.IsHypBall.isSimplyConnected`, `HypConvex.locallyPathConnectedSpace`.
-/

open Set Metric Filter Topology unitInterval

namespace HypConvex

variable {X : Type*} [MetricSpace X] {x : X} {r : ℝ}

/-- A hyperbolically convex ball is simply connected. -/
theorem IsHypBall.isSimplyConnected (hB : IsHypBall x r) : IsSimplyConnected (ball x r) := by
  choose c hc hcb using fun p : ball x r => hB.segment x (mem_ball_self hB.pos) p.1 p.2
  have hdist : ∀ (t t' : I) (p p' : ball x r),
      dist (c p t) (c p' t') ≤ r * dist t t' + dist p p' := fun t t' p p' => by
    have h1 : dist (c p t) (c p t') ≤ r * dist t t' := by
      rw [(hc p).dist_eq t t.2 t' t'.2, Subtype.dist_eq, Real.dist_eq, mul_comm r]
      exact mul_le_mul_of_nonneg_left (mem_ball'.1 p.2).le (abs_nonneg _)
    have h2 := hB.dist_le_interp (hc p) (hc p') (hcb p) (hcb p') t'.2
    rw [dist_self, mul_zero, zero_add] at h2
    have h3 : (t' : ℝ) * dist (p : X) p' ≤ dist p p' :=
      mul_le_of_le_one_left dist_nonneg t'.2.2
    linarith [dist_triangle (c p t) (c p t') (c p' t')]
  let H : I × ball x r → ball x r := fun q => ⟨c q.2 q.1, hcb q.2 q.1.2⟩
  have hH : Continuous H := by
    refine (LipschitzWith.of_dist_le_mul (K := (r + 1).toNNReal) fun q q' => ?_).continuous
    rw [Real.coe_toNNReal _ (by linarith [hB.pos]), Subtype.dist_eq]
    refine (hdist q.1 q'.1 q.2 q'.2).trans ?_
    rw [add_mul, one_mul, Prod.dist_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hB.pos.le) (le_max_right _ _)
  have : ContractibleSpace (ball x r) := (contractible_iff_id_nullhomotopic _).2
    ⟨⟨x, mem_ball_self hB.pos⟩, ⟨ContinuousMap.Homotopy.symm
      { toContinuousMap := ⟨H, hH⟩
        map_zero_left := fun p => Subtype.ext (hc p).zero
        map_one_left := fun p => Subtype.ext (hc p).one }⟩⟩
  exact SimplyConnectedSpace.ofContractible _

/-- A space with hyperbolically convex balls about all points is locally path connected. -/
theorem locallyPathConnectedSpace (h : ∀ x : X, ∃ r, IsHypBall x r) :
    LocallyPathConnectedSpace X := by
  choose r hr using h
  refine .of_bases (p := fun x e => 0 < e ∧ e ≤ r x) (s := fun x e => ball x e)
    (fun x => ?_) fun x e he =>
      ((hr x).mono he.1 (ball_subset_ball he.2)).isSimplyConnected.isPathConnected
  refine nhds_basis_ball.to_hasBasis
    (fun e he => ⟨min e (r x), ⟨lt_min he (hr x).pos, min_le_right _ _⟩,
      ball_subset_ball (min_le_left _ _)⟩)
    fun e he => ⟨e, he.1, Subset.rfl⟩

end HypConvex
