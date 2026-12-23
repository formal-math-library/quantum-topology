/-
The slice of the three-torus that becomes the surface of a closure.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.TorusPiece
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SingularHomology.EulerAdditivity

/-!
# The surface on the torus side of a closure

The slice `b = exp (π i)` of the three-torus is a torus in the glued piece.  Taking the circle
`a = exp (π i)` away from it leaves it connected.

## Main results

* `GaugeAnalysis.KnotClosure.eulerCharacteristic_slice`: the slice has Euler characteristic zero.
* `GaugeAnalysis.KnotClosure.isConnected_slice_diff`: the circle does not separate the slice.
* `GaugeAnalysis.KnotClosure.slice_subset_piece`: the slice lies in the piece.
-/

open Set Real Topology
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

attribute [local instance] finrank_real_complex_fact'

/-- The slice is the image of the torus under its first two coordinates. -/
theorem range_torusPoint_eq_slice :
    range (fun q : Circle × Circle => torusPoint q.1 q.2 (Circle.exp π)) =
      {y | torusCoord 2 y = Circle.exp π} := by
  refine Subset.antisymm ?_ fun y hy => ⟨(torusCoord 0 y, torusCoord 1 y), ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact torusCoord_two _ _ _
  · conv_rhs => rw [← torusPoint_torusCoord y, show torusCoord 2 y = Circle.exp π from hy]

/-- The slice is an embedded torus. -/
theorem isEmbedding_slice :
    IsEmbedding fun q : Circle × Circle => torusPoint q.1 q.2 (Circle.exp π) :=
  ((continuous_torusPoint.comp (f := fun q : Circle × Circle => (q.1, q.2, Circle.exp π))
    (by fun_prop)).isClosedEmbedding fun q q' h => Prod.ext
      (by simpa using congrArg (torusCoord 0) h) (by simpa using congrArg (torusCoord 1) h)).isEmbedding

/-- The slice has Euler characteristic zero. -/
theorem eulerCharacteristic_slice :
    AlgebraicTopology.eulerCharacteristic {y : T3 | torusCoord 2 y = Circle.exp π} = 0 := by
  have e : ↥{y : T3 | torusCoord 2 y = Circle.exp π} ≃ₜ Circle × Circle :=
    (isEmbedding_slice.toHomeomorph.trans
      (Homeomorph.setCongr range_torusPoint_eq_slice)).symm
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv]
  exact (Manifold.eulerCharacteristic_circle_prod_eq_zero
    ((AlgebraicTopology.isHomologyFinite_sphere 1).of_homotopyEquiv
      Circle.homeomorphEuclideanSphere.toHomotopyEquiv)).2

/-- The circle `a = exp (π i)` does not separate the slice. -/
theorem isConnected_slice_diff :
    IsConnected ({y : T3 | torusCoord 2 y = Circle.exp π} \
      {y | torusCoord 1 y = Circle.exp π}) := by
  have hf : Continuous fun q : Circle × ℝ => torusPoint q.1 (Circle.exp q.2) (Circle.exp π) :=
    continuous_torusPoint.comp (f := fun q : Circle × ℝ => (q.1, Circle.exp q.2, Circle.exp π))
      (by fun_prop)
  have h : {y : T3 | torusCoord 2 y = Circle.exp π} \ {y | torusCoord 1 y = Circle.exp π} =
      (fun q : Circle × ℝ => torusPoint q.1 (Circle.exp q.2) (Circle.exp π)) ''
        (univ ×ˢ Ioo (-π) π) := by
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hb : torusCoord 2 y = Circle.exp π, ha⟩
      refine ⟨(torusCoord 0 y, Complex.arg (torusCoord 1 y : ℂ)),
        ⟨mem_univ _, Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun e => ha ?_⟩,
        ?_⟩
      · show torusCoord 1 y = Circle.exp π
        rw [← e, Circle.exp_arg]
      · show torusPoint _ (Circle.exp (Complex.arg _)) _ = y
        rw [Circle.exp_arg, ← hb, torusPoint_torusCoord]
    · rintro _ ⟨⟨p, s⟩, ⟨-, hs0, hs1⟩, rfl⟩
      refine ⟨torusCoord_two _ _ _, fun e => ?_⟩
      have e' : Circle.exp s = Circle.exp π := (torusCoord_one _ _ _).symm.trans e
      have h1 := congrArg (fun z : Circle => Complex.arg (z : ℂ)) e'
      simp only [Circle.arg_exp hs0 hs1.le, Circle.arg_exp (by linarith [pi_pos]) le_rfl] at h1
      exact hs1.ne h1
  rw [h]
  exact (isConnected_univ.prod (isConnected_Ioo (by linarith [pi_pos]))).image _ hf.continuousOn

/-- The slice lies in the piece. -/
theorem slice_subset_piece {y : T3} (hy : torusCoord 2 y = Circle.exp π) : y ∈ piece := by
  rintro ⟨⟨q, w⟩, ⟨-, hwu, hwv, hwL⟩, rfl⟩
  have e1 : 1 - squareLevel w = (1 - w.re ^ 2) * (1 - w.im ^ 2) := by rw [squareLevel]; ring
  have h := (squareInTorus_mem_openSquare q (z := w) (by nlinarith) (by nlinarith)).2
  rw [show torusCoord 2 (squareInTorus q w) = Circle.exp π from hy, Complex.mem_slitPlane_iff_arg,
    Circle.arg_exp (by linarith [pi_pos]) le_rfl] at h
  exact h.1 rfl

end GaugeAnalysis.KnotClosure

end
