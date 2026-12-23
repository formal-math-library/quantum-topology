/-
Homomorphisms from the fundamental group to a commutative group: values on free loops, changes
of base point, homotopic maps.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Values of a homomorphism to a commutative group on free loops

A homomorphism from the fundamental group to a commutative group takes the same value on
conjugate elements, hence on any two elements that represent the same free loop, and its
composite with a change of base point does not depend on the path used.  Homotopic maps induce
the same homomorphism of fundamental groups up to the change of base point along the track of the
base point.

## Main statements

* `FundamentalGroup.exists_representsLoop_self`: every element represents some free loop.
* `FundamentalGroup.RepresentsLoop.map_eq`: a homomorphism to a commutative group takes the same
  value on two representatives of a free loop.
* `FundamentalGroup.monoidHom_mulEquivOfPath_eq`: changes of base point along two paths with the
  same end points have the same composite with a homomorphism to a commutative group.
* `FundamentalGroup.map_eq_mulEquivOfPath_evalAt`: for a homotopy `H` from `f` to `f'`, the map
  induced by `f'` is the map induced by `f` followed by the change of base point along the
  track of the base point.
-/

open CategoryTheory

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every element of the fundamental group represents some free loop: the class of a loop `p`
represents the closed curve that sends `exp (2πit)` to `p t`. -/
theorem exists_representsLoop_self {x : X} (g : FundamentalGroup X x) :
    ∃ ℓ : C(Circle, X), RepresentsLoop g ℓ := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (toPath g)
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap p
  refine ⟨ℓ, ?_⟩
  have h := representsLoop_fromPath p ℓ hℓ
  have hg : fromPath (Path.Homotopic.Quotient.mk p) = g := by
    rw [hp]
  rwa [hg] at h

/-- A homomorphism from the fundamental group to a commutative group takes the same value on
two elements that represent the same free loop. -/
theorem RepresentsLoop.map_eq {A : Type*} [CommGroup A] {x : X}
    (ξ : FundamentalGroup X x →* A) {g g' : FundamentalGroup X x} {ℓ : C(Circle, X)}
    (h : RepresentsLoop g ℓ) (h' : RepresentsLoop g' ℓ) : ξ g = ξ g' := by
  obtain ⟨a, ha⟩ := isConj_iff.1 (h.isConj h')
  rw [← ha, map_mul, map_mul, map_inv, mul_comm (ξ a), mul_inv_cancel_right]

/-- The composite of a homomorphism to a commutative group with a change of base point does not
depend on the path along which the base point is changed. -/
theorem monoidHom_mulEquivOfPath_eq {A : Type*} [CommGroup A] {x y : X}
    (ξ : FundamentalGroup X x →* A) (p q : Path y x) (g : FundamentalGroup X y) :
    ξ (fundamentalGroupMulEquivOfPath p g) = ξ (fundamentalGroupMulEquivOfPath q g) := by
  obtain ⟨ℓ, hℓ⟩ := exists_representsLoop_self g
  exact RepresentsLoop.map_eq ξ ((representsLoop_mulEquivOfPath_iff p).2 hℓ)
    ((representsLoop_mulEquivOfPath_iff q).2 hℓ)

/-- Homotopic maps induce the same homomorphism of fundamental groups up to a change of base
point: for a homotopy `H` from `f` to `f'` and a base point `x`, the map induced by `f'` is the
map induced by `f` followed by the change of base point along the track `t ↦ H (t, x)`. -/
theorem map_eq_mulEquivOfPath_evalAt {f f' : C(X, Y)} (H : f.Homotopy f') (x : X)
    (g : FundamentalGroup X x) :
    map f' x g = fundamentalGroupMulEquivOfPath (H.evalAt x) (map f x g) := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (toPath g)
  have hg : g = fromPath (Path.Homotopic.Quotient.mk p) := by
    rw [hp]
  have h1 := Path.Homotopic.map_trans_evalAt H p
  have h2 : (p.map f'.continuous).Homotopic
      ((H.evalAt x).symm.trans ((p.map f.continuous).trans (H.evalAt x))) :=
    (Path.Homotopic.trans ⟨(Path.Homotopy.reflTrans _).symm⟩
      (Path.Homotopic.hcomp ⟨Path.Homotopy.reflSymmTrans (H.evalAt x)⟩
        (Path.Homotopic.refl (p.map f'.continuous)))).trans
      ((Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩
        (Path.Homotopic.hcomp (Path.Homotopic.refl (H.evalAt x).symm) h1.symm)))
  have key : Path.Homotopic.Quotient.mk (p.map f'.continuous) =
      (Path.Homotopic.Quotient.mk (H.evalAt x).symm).trans
        ((Path.Homotopic.Quotient.mk (p.map f.continuous)).trans
          (Path.Homotopic.Quotient.mk (H.evalAt x))) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    exact Quotient.sound h2
  rw [hg]
  exact key

end FundamentalGroup
