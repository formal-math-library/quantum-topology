import Canon.Khovanov.BasepointAction
import Canon.Lemmas.Khovanov.Torsion.CubeSaddle

/-!
# Multiplication by `x` at a marked point

The proofs about two-torsion use `KhovanovB.CubeCommutes.xMul`, the integral matrix of
multiplication by `x` on the circle through a point of an abstract cube of resolutions. On the cube
of resolutions of a diagram, whose points are the arcs, it is the matrix of the official action
`KhovanovB.basepointMap` of a marked point on the chains.
-/

open Diagram KhovanovB

namespace Published3.Links

/-- **The action of a marked point on the chains.** On the cube of resolutions of a diagram, the
matrix of multiplication by `x` at an arc is the matrix of the official map, over every commutative
ring. Chains are row vectors, indexed by the enhanced states. -/
theorem basepointMap_agreement (R : Type*) [CommRing R] (D : PD) (a : D.Edge)
    (f : EnhancedState D → R) :
    basepointMap R D a f =
      Matrix.vecMul f (((CubeCommutes.xMul D.circleOf a).map (Int.cast : ℤ → R)).submatrix
        (EnhancedState.equivSigma D) (EnhancedState.equivSigma D)) := by
  classical
  funext y
  rw [basepointMap_apply]
  show _ = ∑ x, f x * ((CubeCommutes.xMul D.circleOf a (EnhancedState.equivSigma D x)
    (EnhancedState.equivSigma D y) : ℤ) : R)
  by_cases hy : y.label (D.circleOf y.state a) = true
  · rw [if_pos hy, Finset.sum_eq_single
      (⟨y.state, Function.update y.label (D.circleOf y.state a) false⟩ : EnhancedState D)]
    · rw [CubeCommutes.xMul, if_pos, Int.cast_one, mul_one]
      refine ⟨Function.update_self .., congrArg (Sigma.mk y.state) ?_⟩
      show y.label = Function.update (Function.update y.label (D.circleOf y.state a) false)
        (D.circleOf y.state a) true
      rw [Function.update_idem, ← hy, Function.update_eq_self]
    · intro x _ hx
      rw [CubeCommutes.xMul, if_neg, Int.cast_zero, mul_zero]
      rintro ⟨h1, h2⟩
      apply hx
      obtain ⟨s, l⟩ := x
      obtain ⟨t, m⟩ := y
      obtain ⟨h3, h4⟩ := Sigma.mk.inj_iff.1 h2
      obtain rfl : t = s := h3
      have h5 : m = Function.update l (D.circleOf t a) true := eq_of_heq h4
      have h6 : l (D.circleOf t a) = false := h1
      show (⟨t, l⟩ : EnhancedState D) = ⟨t, Function.update m (D.circleOf t a) false⟩
      rw [h5, Function.update_idem, ← h6, Function.update_eq_self]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [if_neg hy]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    rw [CubeCommutes.xMul, if_neg, Int.cast_zero, mul_zero]
    rintro ⟨-, h2⟩
    obtain ⟨s, l⟩ := x
    obtain ⟨t, m⟩ := y
    obtain ⟨h3, h4⟩ := Sigma.mk.inj_iff.1 h2
    obtain rfl : t = s := h3
    have h5 : m = Function.update l (D.circleOf t a) true := eq_of_heq h4
    exact hy (by show m (D.circleOf t a) = true; rw [h5, Function.update_self])

/-- The cube may also be given by its darts: at a dart the matrix is that of the arc on which the
dart lies. -/
theorem xMul_dartCircle (D : PD) (d : D.Dart) :
    CubeCommutes.xMul D.dartCircle d = CubeCommutes.xMul D.circleOf (D.edgeOf d) :=
  rfl

end Published3.Links
