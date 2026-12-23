/-
Two distant Hopf links: a link of four components made of two Hopf links in disjoint balls.
-/
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.UnlinkBalls

/-!
# Two distant Hopf links

* `Knot.twoHopfLinks`: the Hopf link followed by a copy of it translated by `10` along the first
  axis, a link with four components.
* Its first two and its last two components form the Hopf link and the translated Hopf link, and
  lie in the balls of radius `3` about the origin and about `(10, 0, 0)`, which are disjoint.
-/

open scoped Manifold

namespace Knot

/-- The balls of radius `3` about the origin and about the point `(10, 0, 0)` are disjoint. -/
theorem disjoint_closedBall_zero_ten :
    Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3)
      (Metric.closedBall (!₂[(10 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) 3) := by
  apply Metric.closedBall_disjoint_closedBall
  refine lt_dist_of_sq_lt ?_
  simp
  norm_num

/-- The Hopf link translated by `10` along the first axis lies in the ball of radius `3` about
the point `(10, 0, 0)`. -/
theorem hopfLink_translate_mem_closedBall (i : Fin 2) (t : ℝ) :
    hopfLink.translate !₂[(10 : ℝ), 0, 0] i t ∈
      Metric.closedBall (!₂[(10 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) 3 := by
  rw [Link.translate_apply, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right,
    ← dist_zero_right]
  exact (dist_hopfLink_zero_lt i t).le

/-- The Hopf link and its translate by `10` along the first axis have no common point. -/
theorem hopfLink_ne_translate (i j : Fin 2) (s t : ℝ) :
    hopfLink i s ≠ hopfLink.translate !₂[(10 : ℝ), 0, 0] j t := fun h =>
  Set.disjoint_left.1 disjoint_closedBall_zero_ten (hopfLink_mem_closedBall i s)
    (h ▸ hopfLink_translate_mem_closedBall j t)

/-- Two distant Hopf links: the link with four components in `ℝ³` whose first two components
form the Hopf link and whose last two components form the Hopf link translated by `10` along the
first axis. -/
noncomputable def twoHopfLinks :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (2 + 2) :=
  hopfLink.append (hopfLink.translate !₂[(10 : ℝ), 0, 0]) hopfLink_ne_translate

/-- The first two components of the two distant Hopf links form the Hopf link. -/
theorem twoHopfLinks_sublink_castAddEmb : twoHopfLinks.sublink (Fin.castAddEmb 2) = hopfLink :=
  Link.sublink_castAddEmb_append _ _ _

/-- The last two components of the two distant Hopf links form the translated Hopf link. -/
theorem twoHopfLinks_sublink_natAddEmb :
    twoHopfLinks.sublink (Fin.natAddEmb 2) = hopfLink.translate !₂[(10 : ℝ), 0, 0] :=
  Link.sublink_natAddEmb_append _ _ _

/-- The last two components of the two distant Hopf links form a link isotopic to the Hopf
link. -/
theorem twoHopfLinks_sublink_natAddEmb_isotopic :
    (twoHopfLinks.sublink (Fin.natAddEmb 2)).IsotopicB hopfLink := by
  rw [twoHopfLinks_sublink_natAddEmb]
  exact Link.translate_isotopic _ _

/-- The first two components of the two distant Hopf links lie in the ball of radius `3` about
the origin. -/
theorem twoHopfLinks_castAdd_mem_closedBall (i : Fin 2) (t : ℝ) :
    twoHopfLinks (Fin.castAdd 2 i) t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3 := by
  rw [twoHopfLinks, Link.append_castAdd]
  exact hopfLink_mem_closedBall i t

/-- The last two components of the two distant Hopf links lie in the ball of radius `3` about
the point `(10, 0, 0)`. -/
theorem twoHopfLinks_natAdd_mem_closedBall (j : Fin 2) (t : ℝ) :
    twoHopfLinks (Fin.natAdd 2 j) t ∈
      Metric.closedBall (!₂[(10 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) 3 := by
  rw [twoHopfLinks, Link.append_natAdd]
  exact hopfLink_translate_mem_closedBall j t

end Knot
