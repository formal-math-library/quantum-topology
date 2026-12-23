import Canon.Lemmas.Links2.Winding.Basic
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.PlaneRealisation

/-!
# Winding numbers of the circulations on a diagram that is drawn in the plane

A circulation on the arcs of a plane drawing of a code is a cycle.  Its winding number about a
point off the arcs counts every edge from both ends and halves the sum.  This is the winding number
of the cycle in which every edge is taken once, in either of its directions: the sum of the official
winding numbers of the arcs, with the weights of the circulation.
-/

namespace Published3.Links

open Canon Canon.UnorientedDiagram Set
open scoped unitInterval

variable {D : UnorientedDiagram} (R : D.PlaneRealisation)

/-- The arc of a plane drawing that leaves by a slot, as a path that misses a point off the arcs. -/
noncomputable def drawnArc {p : ℂ} (hp : p ∉ R.support) (x : Fin D.numCrossings × Fin 4) :
    C(I, {z : ℂ // z ≠ p}) where
  toFun t := ⟨R.arc x t, fun h => hp (h ▸ R.mem_support t.2)⟩
  continuous_toFun := ((R.contDiff x).continuous.comp continuous_subtype_val).subtype_mk _

variable {R} {p : ℂ} (hp : p ∉ R.support)

/-- The winding number of an arc is the imaginary part of the integral of `dz / (z - p)`, divided by
`2π`. -/
theorem windingNumber_drawnArc (x : Fin D.numCrossings × Fin 4) :
    Published2.Winding.windingNumber p (drawnArc R hp x) =
      (∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - p)).im / (2 * Real.pi) :=
  Published2.Winding.windingNumber_eq_integral ((R.contDiff x).of_le (by simp)) fun _ => rfl

/-- For weights `z` on the arcs of a plane drawing and a point `p` off the arcs, the winding number of
the proofs is half the sum over the slots of the official winding numbers of the arcs. -/
theorem winding_eq_half_sum (z : Fin D.numCrossings × Fin 4 → ℝ) :
    R.winding z p = (∑ x, z x * Published2.Winding.windingNumber p (drawnArc R hp x)) / 2 := by
  rw [PlaneRealisation.winding, Complex.im_sum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [windingNumber_drawnArc, Complex.im_ofReal_mul]
  ring

/-- Every code has a set of slots that contains one end of each edge. -/
theorem exists_one_end_of_each_edge (D : UnorientedDiagram) :
    ∃ o : Finset (Fin D.numCrossings × Fin 4), ∀ x, D.edge x ∈ o ↔ x ∉ o := by
  refine ⟨Finset.univ.filter fun x => toLex x < toLex (D.edge x), fun x => ?_⟩
  have h : toLex (D.edge x) ≠ toLex x := fun e => D.edge_ne x (toLex_inj.1 e)
  simp [D.edge_edge, h.le_iff_lt]

/-- **Winding numbers of circulations.**  For a circulation `z` on the arcs of a plane drawing and a
point `p` off the arcs, the winding number of the proofs is the winding number about `p` of the cycle
`∑ z x • arc x`, in which `x` runs over the edges, each taken in one direction: the sum of the
official winding numbers of these arcs, with the weights `z x`. -/
theorem winding_eq_sum {z : Fin D.numCrossings × Fin 4 → ℝ} (hz : ∀ x, z (D.edge x) = -z x)
    (o : Finset (Fin D.numCrossings × Fin 4)) (ho : ∀ x, D.edge x ∈ o ↔ x ∉ o) :
    R.winding z p = ∑ x ∈ o, z x * Published2.Winding.windingNumber p (drawnArc R hp x) := by
  classical
  have hedge (x) : Published2.Winding.windingNumber p (drawnArc R hp (D.edge x)) =
      -Published2.Winding.windingNumber p (drawnArc R hp x) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t => deriv (R.arc x) t / (R.arc x t - p)) 1
    rw [sub_self, sub_zero] at h
    rw [windingNumber_drawnArc, windingNumber_drawnArc, ← neg_div, ← Complex.neg_im, ← h,
      ← intervalIntegral.integral_neg]
    simp only [R.deriv_arc_edge, R.arc_edge, neg_div]
  rw [winding_eq_half_sum hp, ← Finset.sum_add_sum_compl o, div_eq_iff two_ne_zero, mul_two]
  congr 1
  refine Finset.sum_bij' (fun x _ => D.edge x) (fun x _ => D.edge x)
    (fun x hx => by_contra fun h => Finset.mem_compl.1 hx (by simpa [ho] using h))
    (fun x hx => Finset.mem_compl.2 fun h => (ho x).1 h hx) (fun x _ => D.edge_edge x)
    (fun x _ => D.edge_edge x) fun x _ => ?_
  rw [hz, hedge, neg_mul_neg]

end Published3.Links
