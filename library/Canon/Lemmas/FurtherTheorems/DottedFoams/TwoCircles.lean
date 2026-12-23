/-
Two circles in a plane as a web.
-/
import Canon.InstantonFloer.Webs.Foam
import Canon.Lemmas.InstantonFloer.Webs.CircleWeb

/-!
# Two circles in a plane

The unit circles about `(2, 0, 0)` and `(-2, 0, 0)` are a web without vertices, with two edges that
half a turn about the third axis exchanges.

## Main results

* `FurtherTheorems.DottedFoams.twoCircles`: the web.
* `FurtherTheorems.DottedFoams.circleEdge_ne`: its edges are different.
-/

open Set

noncomputable section

namespace FurtherTheorems.DottedFoams

open InstantonWeb CircleWeb FoamSphere

/-- The unit circles about `(2, 0, 0)` and `(-2, 0, 0)`. -/
def twoCircles : Web where
  carrier := {x | x 2 = 0 ∧ (|x 0| - 2) ^ 2 + x 1 ^ 2 = 1}
  vertices := ∅
  isCompact_carrier := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_eq (contDiff_coord 2).continuous continuous_const).inter (isClosed_eq
        ((((contDiff_coord 0).continuous.abs.sub continuous_const).pow 2).add
          ((contDiff_coord 1).continuous.pow 2)) continuous_const))
      ((Metric.isBounded_closedBall (x := (0 : Space)) (r := 3)).subset fun x hx => ?_)
    have h3 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    rw [mem_closedBall_zero_iff]
    have := hx.2
    rw [hx.1, ← sq_abs (x 0)] at h3
    have h4 : |x 0| ≤ 3 := by nlinarith [sq_nonneg (x 1)]
    nlinarith
  finite_vertices := finite_empty
  vertices_subset := empty_subset _
  smooth_edge p hp := by
    obtain ⟨⟨h2, h⟩, -⟩ := hp
    have key (σ : ℝ) (hσ : |σ| = 1) (h0 : 0 < σ * p 0) :
        HasLocalModel {x : Space | x 2 = 0 ∧ (|x 0| - 2) ^ 2 + x 1 ^ 2 = 1} p
          {x | x 1 = 0 ∧ x 2 = 0} := by
      have hσ' : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
      have hm (x : Space) (hx : 0 < σ * x 0) : x + vec (-2 * σ) 0 0 ∈ circleSet ↔
          x 2 = 0 ∧ (|x 0| - 2) ^ 2 + x 1 ^ 2 = 1 := by
        have e : |x 0| = σ * x 0 := by rw [← abs_of_pos hx, abs_mul, hσ, one_mul]
        have e' : (|x 0| - 2) ^ 2 = (x 0 + -2 * σ) ^ 2 := by
          rw [e]
          linear_combination (x 0 ^ 2 - 4) * hσ'
        rw [e']
        simp [circleSet]
      exact (hasLocalModel_preimage (Homeomorph.addRight (vec (-2 * σ) 0 0))
        (contDiff_id.add contDiff_const) (contDiff_id.add contDiff_const)
        (hasLocalModel_circleSet ((hm p h0).2 ⟨h2, h⟩))).congr
        (isOpen_lt continuous_const (continuous_const.mul (contDiff_coord 0).continuous)) h0 hm
    rcases lt_trichotomy (p 0) 0 with h0 | h0 | h0
    · exact key (-1) (by simp) (by linarith)
    · rw [h0, abs_zero] at h
      nlinarith [sq_nonneg (p 1)]
    · exact key 1 (by simp) (by linarith)
  planar_vertex _ hv := hv.elim

/-- The outermost point of one of the circles. -/
theorem outer_mem {σ : ℝ} (hσ : |σ| = 1) :
    vec (3 * σ) 0 0 ∈ twoCircles.carrier \ twoCircles.vertices := by
  refine ⟨⟨rfl, ?_⟩, id⟩
  simp [abs_mul, hσ]
  norm_num

/-- The circle on one side. -/
def circleEdge {σ : ℝ} (hσ : |σ| = 1) : twoCircles.Edge :=
  ⟨_, _, outer_mem hσ, rfl⟩

/-- The outermost point lies on the circle. -/
theorem outer_mem_circleEdge {σ : ℝ} (hσ : |σ| = 1) : vec (3 * σ) 0 0 ∈ (circleEdge hσ).points :=
  mem_connectedComponentIn (outer_mem hσ)

/-- The two circles are different edges. -/
theorem circleEdge_ne :
    circleEdge (σ := 1) (by simp) ≠ circleEdge (σ := -1) (by simp) := fun h => by
  have h1 := outer_mem_circleEdge (σ := 1) (by simp)
  rw [h] at h1
  have hp := (isPreconnected_connectedComponentIn (x := vec (3 * -1) 0 0)
    (F := twoCircles.carrier \ twoCircles.vertices)).image _
    (contDiff_coord 0).continuous.continuousOn
  obtain ⟨x, hx, h0⟩ := hp.ordConnected.out ⟨_, outer_mem_circleEdge (σ := -1) (by simp), rfl⟩
    ⟨_, h1, rfl⟩ (show (0 : ℝ) ∈ _ by simp)
  have hc := (connectedComponentIn_subset _ _ hx).1.2
  rw [show x 0 = 0 from h0, abs_zero] at hc
  nlinarith [sq_nonneg (x 1)]

end FurtherTheorems.DottedFoams
