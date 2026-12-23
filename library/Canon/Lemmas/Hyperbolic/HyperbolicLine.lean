/-
The hyperbolic line, and the region of the upper half-space above a horosphere.
-/
import Canon.Lemmas.Hyperbolic.ChartLength

/-!
# The hyperbolic line

The upper half-space `U¹` is the hyperbolic line: its points are the positive numbers, the
heights, and the distance of the points at the heights `s` and `t` is `|log s - log t|`. The
straight segment between two points is not longer than this distance. In every dimension the
region of the upper half-space above a horosphere is connected.

## Main results

* `Hyperbolic.HalfSpaceModel.connectedSpace_setOf_lt_height`: the region above a horosphere is
  connected.
* `Hyperbolic.HalfSpaceModel.edist_eq_edist_log`: the distance of two points of `U¹`.
* `Hyperbolic.HalfSpaceModel.eVariationOn_segment_le_edist_log`: the length of a segment of
  `U¹`.
-/

open Set unitInterval

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The region of the upper half-space above the horosphere of height `c` is connected. -/
theorem connectedSpace_setOf_lt_height (c : ℝ) :
    ConnectedSpace {p : HalfSpaceModel n | c < p.height} := by
  have hpos : (0 : ℝ) < max c 0 + 1 := by positivity
  have hne : Nonempty {p : HalfSpaceModel n | c < p.height} :=
    ⟨⟨axisPoint n (max c 0 + 1) hpos, by
      change c < (axisPoint n (max c 0 + 1) hpos).height
      rw [height_axisPoint]
      linarith [le_max_left c 0]⟩⟩
  have hpath : PathConnectedSpace {p : HalfSpaceModel n | c < p.height} := by
    refine ⟨hne, fun x y => ⟨?_⟩⟩
    have hseg : ∀ t, segment x.1 y.1 t ∈ {p : HalfSpaceModel n | c < p.height} := fun t =>
      lt_of_lt_of_le (lt_min x.2 y.2) (min_height_le_segment x.1 y.1 t)
    exact
      { toFun := fun t => ⟨segment x.1 y.1 t, hseg t⟩
        continuous_toFun := (segment x.1 y.1).continuous.subtype_mk hseg
        source' := Subtype.ext (segment x.1 y.1).source
        target' := Subtype.ext (segment x.1 y.1).target }
  infer_instance

/-- Every point of the upper half-space `U¹`, the hyperbolic line, lies on the vertical axis. -/
theorem axisPoint_height (p : HalfSpaceModel 0) (h : 0 < p.height) :
    axisPoint 0 p.height h = p := by
  refine Subtype.ext ?_
  ext i
  have hi : i = Fin.last 0 := Fin.ext (by omega)
  subst hi
  simp [axisPoint, height]

/-- Two points of the hyperbolic line `U¹` are at the distance `|log s - log t|`, where `s` and
`t` are their heights. -/
theorem edist_eq_edist_log (p q : HalfSpaceModel 0) :
    edist p q = edist (Real.log p.height) (Real.log q.height) := by
  have hp : 0 < p.height := p.2
  have hq : 0 < q.height := q.2
  have h := dist_axisPoint (n := 0) hp hq
  rw [axisPoint_height p hp, axisPoint_height q hq] at h
  rw [edist_dist, edist_dist, h, Real.dist_eq, Real.log_div hq.ne' hp.ne', abs_sub_comm]

/-- The hyperbolic length of the straight segment between two points of the hyperbolic line
`U¹` is at most `|log s - log t|`, where `s` and `t` are their heights. -/
theorem eVariationOn_segment_le_edist_log (p q : HalfSpaceModel 0) :
    eVariationOn (segment p q) univ ≤ edist (Real.log p.height) (Real.log q.height) := by
  have key : ∀ p q : HalfSpaceModel 0, p.height ≤ q.height →
      eVariationOn (segment p q) univ ≤ edist (Real.log p.height) (Real.log q.height) := by
    intro p q hpq
    have hp : 0 < p.height := p.2
    have h := eVariationOn_segment_axisPoint_le (n := 0) hp hpq
    rw [axisPoint_height p hp, axisPoint_height q (hp.trans_le hpq)] at h
    refine h.trans (le_of_eq ?_)
    rw [edist_dist, Real.dist_eq, Real.log_div (hp.trans_le hpq).ne' hp.ne', abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hp hpq))]
  rcases le_total p.height q.height with h | h
  · exact key p q h
  · -- the segment from `p` to `q` is the segment from `q` to `p` run backwards
    have h2 : eVariationOn (segment p q) univ = eVariationOn (segment q p) univ := by
      have h3 := eVariationOn.comp_eq_of_antitoneOn (segment q p) (t := univ)
        unitInterval.symm fun a _ b _ hab => unitInterval.symm_le_symm.2 hab
      rw [image_univ, unitInterval.symm_bijective.surjective.range_eq] at h3
      rw [← h3]
      congr 1
      funext t
      refine Subtype.ext ?_
      simp only [Function.comp_apply, segment_apply_coe, unitInterval.coe_symm_eq]
      ring_nf
      exact add_comm _ _
    rw [h2, edist_comm]
    exact key q p h

end Hyperbolic.HalfSpaceModel
