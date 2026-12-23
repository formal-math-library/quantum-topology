/-
The weights of Batson and Seed make the deformed cube of a diagram a complex.
-/
import Canon.Diagram.Linking
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Khovanov.DeformedCube
import Mathlib.Algebra.Group.Int.Units

/-!
# Weighted sums of the variables of the strands at the crossings

Let signs `s` at the crossings of a diagram change along an arc exactly when the arc is over at
both ends or under at both ends, and let the components carry weights `w`.  At every crossing the
sum of the variables of the two ends of the over strand is that of the under strand, on the chains
of every state.  So the sum over the crossings of `s c` times the difference of the weights of
the two strands times these variables is a sum over the ends of the arcs, in which the two ends of
each arc cancel.

## Main results

* `Diagram.PD.sum_weight_pointCoeff_eq_zero`: this sum vanishes.
* `Diagram.PD.deformedMatrix_circleOf_mul_self`: so the deformed cube of the diagram squares to
  zero.
-/

namespace Diagram

namespace PD

open KhovanovB.CubeCommutes

variable {R : Type*} [CommRing R] {D : PD}

/-- Multiplication by the variable of a circle depends on the circle alone. -/
theorem pointCoeff_congr (st : D.State) {d d' : D.Dart}
    (h : D.dartCircle st d = D.dartCircle st d') (ℓ ℓ'' : D.Circle st → Bool) :
    pointCoeff (D.circleOf st) (D.edgeOf d) ℓ ℓ'' =
      pointCoeff (D.circleOf st) (D.edgeOf d') ℓ ℓ'' := by
  unfold pointCoeff
  simp only [D.circleOf_edgeOf, h]
  exact if_congr Iff.rfl rfl rfl

/-- At a crossing the variables of the ends `1` and `3` add up to those of the ends `0` and
`2`. -/
theorem pointCoeff_add_eq (st : D.State) (c : D.Crossing) (ℓ ℓ'' : D.Circle st → Bool) :
    pointCoeff (D.circleOf st) (D.edgeOf (c, 1)) ℓ ℓ'' +
        pointCoeff (D.circleOf st) (D.edgeOf (c, 3)) ℓ ℓ'' =
      pointCoeff (D.circleOf st) (D.edgeOf (c, 0)) ℓ ℓ'' +
        pointCoeff (D.circleOf st) (D.edgeOf (c, 2)) ℓ ℓ'' := by
  have hc := fun i => pointCoeff_congr st (D.dartCircle_smooth st (c, i)) ℓ ℓ''
  have h0 := hc 0
  have h2 := hc 2
  simp only [smooth] at h0 h2
  have hov : D.isOver (c, 2) = D.isOver (c, 0) := by
    rw [D.isOver_eq, D.isOver_eq]
    rfl
  rw [hov] at h2
  have e1 : (0 : ZMod 4) + 1 = 1 := by decide
  have e2 : (0 : ZMod 4) - 1 = 3 := by decide
  have e3 : (2 : ZMod 4) + 1 = 3 := by decide
  have e4 : (2 : ZMod 4) - 1 = 1 := by decide
  split_ifs at h0 h2 with h
  · rw [e1] at h0; rw [e3] at h2; rw [h0, h2]
  · rw [e2] at h0; rw [e4] at h2; rw [h0, h2, add_comm]

/-- **The weighted sum of the variables at the crossings vanishes.**  Let `s` change along an
arc exactly when the arc is over at both ends or under at both ends.  Then, for all weights `w`
of the components, the sum over the crossings of `s c` times the weight of the over strand minus
that of the under strand, times the variables of the strands at `c`, vanishes on every state. -/
theorem sum_weight_pointCoeff_eq_zero (s : D.Crossing → ℤˣ)
    (hs : ∀ d : D.Dart, s d.1 * s (D.edge d).1 = if D.isOver d = D.isOver (D.edge d) then -1 else 1)
    (w : D.Component → R) (st : D.State) (ℓ ℓ'' : D.Circle st → Bool) :
    ∑ c, ((s c : ℤ) : R) * (w (D.overComponent c) - w (D.underComponent c)) *
      ((pointCoeff (D.circleOf st) (D.edgeOf (c, 0)) ℓ ℓ'' +
        pointCoeff (D.circleOf st) (D.edgeOf (c, 2)) ℓ ℓ'' : ℤ) : R) = 0 := by
  -- the contribution of an end of an arc
  let f : D.Dart → R := fun d => ((s d.1 : ℤ) : R) * (if D.isOver d then 1 else -1) *
    w (D.componentOf d) * (pointCoeff (D.circleOf st) (D.edgeOf d) ℓ ℓ'' : R)
  have hc : ∀ c, ((s c : ℤ) : R) * (w (D.overComponent c) - w (D.underComponent c)) *
      ((pointCoeff (D.circleOf st) (D.edgeOf (c, 0)) ℓ ℓ'' +
        pointCoeff (D.circleOf st) (D.edgeOf (c, 2)) ℓ ℓ'' : ℤ) : R) = ∑ i, f (c, i) := by
    intro c
    have h2 : D.componentOf (c, 2) = D.componentOf (c, 0) := D.componentOf_opp (c, 0)
    have h3 : D.componentOf (c, 3) = D.componentOf (c, 1) := D.componentOf_opp (c, 1)
    have h := congrArg (Int.cast : ℤ → R) (pointCoeff_add_eq st c ℓ ℓ'')
    push_cast at h ⊢
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from by decide]
    simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true, f, overComponent,
      underComponent, D.isOver_eq, h2, h3]
    cases D.oddOver c
    · simp (config := { decide := true }) only [if_true, if_false]
      linear_combination ((s c : ℤ) : R) * w (D.componentOf (c, 1)) * h
    · simp (config := { decide := true }) only [if_true, if_false]
      linear_combination -((s c : ℤ) : R) * w (D.componentOf (c, 1)) * h
  simp only [hc]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun d _ => D.edge d) (fun d _ => ?_) (fun d _ _ => D.edge_ne d)
    (fun _ _ => Finset.mem_univ _) fun d _ => D.edge_edge d
  simp only [Prod.mk.eta, f]
  rw [D.componentOf_edge, pointCoeff_congr st (D.dartCircle_edge st d)]
  have h1 := congrArg (fun u : ℤˣ => ((s d.1 : ℤ) : R) * ((u : ℤ) : R)) (hs d)
  have h2 : ((s d.1 : ℤ) : R) * ((s d.1 : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← sq, Int.units_sq, Units.val_one, Int.cast_one]
  simp only [Units.val_mul, Int.cast_mul] at h1
  cases hd : D.isOver d <;> cases he : D.isOver (D.edge d) <;>
    simp (config := { decide := true }) only [hd, he, if_true, if_false, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one] at h1 ⊢ <;>
    rw [← mul_assoc, h2, one_mul] at h1 <;> rw [h1] <;> ring

/-- **The deformed cube of a diagram is a complex**, for such signs and all weights. -/
theorem deformedMatrix_circleOf_mul_self (hD : D.IsPlanar) (s : D.Crossing → ℤˣ)
    (hs : ∀ d : D.Dart, s d.1 * s (D.edge d).1 = if D.isOver d = D.isOver (D.edge d) then -1 else 1)
    (w : D.Component → R) :
    deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        (fun c => ((s c : ℤ) : R) * (w (D.overComponent c) - w (D.underComponent c))) *
      deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        (fun c => ((s c : ℤ) : R) * (w (D.overComponent c) - w (D.underComponent c))) = 0 :=
  deformedMatrix_mul_self D.circleOf_surjective
    (mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      fun st c hc => hD.circleOf_merge_or_split st c hc)
    _ (sum_weight_pointCoeff_eq_zero s hs w)

end PD

end Diagram
