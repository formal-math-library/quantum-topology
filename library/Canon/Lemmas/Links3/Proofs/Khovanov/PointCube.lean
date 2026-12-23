import Canon.Khovanov.Odd.EdgeMap
import Canon.Khovanov.ReducedComplex
import Canon.Lemmas.FloerApplications.KhovanovRank.PageBound
import Canon.Lemmas.Khovanov.PlanarCube

/-!
# Splits and the reduced differential in the proofs about point cubes

The bound on the homology of a `FarFloer.KhovanovRank.PointCube` asks at every edge of the cube of
resolutions whether it splits a circle, and compares the page of the cube with the matrix of
Khovanov's reduced differential over two elements.

The edges are those of `OddKhovanov.Edge`, and the two conditions for a split agree.  The matrix
acts on functions on all the enhanced states whose marked circle is labelled `v₊`.  These are the
sum over all heights of the official chain groups `KhovanovB.reducedChains`, and the matrix is the
official differential `KhovanovB.reducedChainDifferential` on each of them.

## Main results

* `Published3.Links.PointCube.isSplit_iff`
* `Published3.Links.PointCube.reducedMatrix_agreement`
-/

noncomputable section

namespace Published3.Links.PointCube

open Diagram FarFloer.KhovanovRank.PointCube KhovanovB
open scoped DirectSum

variable {D : PD}

/-- An edge of the cube of resolutions splits a circle in the sense of point cubes exactly when it
does in the official sense. -/
theorem isSplit_iff (e : OddKhovanov.Edge D) : IsSplit e.source e.crossing ↔ e.IsSplit := by
  rw [OddKhovanov.Edge.IsSplit, IsSplit, PD.circleOf_edgeOf, PD.circleOf_edgeOf]

variable (pt : D.Edge) {i j : ℤ}

/-- The states that index the reduced chains of one height and degree, among those of all heights
and degrees. -/
def toReducedState (x : {x : EnhancedState D //
      x.label (D.circleOf x.state pt) = false ∧ x.height = i ∧ x.qDegree = j}) :
    ReducedState D pt :=
  ⟨x.1, x.2.1⟩

/-- Different states stay different. -/
theorem toReducedState_injective : Function.Injective (toReducedState pt (i := i) (j := j)) :=
  fun _ _ h => Subtype.ext (congrArg (fun u : ReducedState D pt => u.1) h)

/-- A reduced chain of height `i` over two elements as a function on all the enhanced states whose
marked circle is labelled `v₊`: its coefficients, and zero at the states of other heights. -/
def ofHeight (i : ℤ) : reducedChains (ZMod 2) D pt i →ₗ[ZMod 2] (ReducedState D pt → ZMod 2) :=
  DirectSum.toModule (ZMod 2) ℤ _ fun _ =>
    Function.ExtendByZero.linearMap (ZMod 2) (toReducedState pt)

/-- A chain with a single part goes to the extension of that part by zero. -/
theorem ofHeight_lof (w : reducedChainsPart (ZMod 2) D pt i j) :
    ofHeight pt i (DirectSum.lof (ZMod 2) ℤ _ j w) = Function.extend (toReducedState pt) w 0 :=
  DirectSum.toModule_lof (ZMod 2) j w

/-- The value of a chain at a state of its height is the coefficient at the state. -/
theorem ofHeight_apply (v : reducedChains (ZMod 2) D pt i) (x : ReducedState D pt)
    (hx : x.1.height = i) :
    ofHeight pt i v x = DirectSum.component (ZMod 2) ℤ (reducedChainsPart (ZMod 2) D pt i)
      x.1.qDegree v ⟨x.1, x.2, hx, rfl⟩ := by
  refine LinearMap.congr_fun (f := LinearMap.proj x ∘ₗ ofHeight pt i) (g := LinearMap.proj _ ∘ₗ
    DirectSum.component (ZMod 2) ℤ (reducedChainsPart (ZMod 2) D pt i) x.1.qDegree)
    (DirectSum.linearMap_ext _ fun j => LinearMap.ext fun w => ?_) v
  refine (congrFun (ofHeight_lof pt w) x).trans ?_
  by_cases hj : x.1.qDegree = j
  · subst hj
    refine ((toReducedState_injective pt).extend_apply w 0 ⟨x.1, x.2, hx, rfl⟩).trans ?_
    exact (congrFun (DirectSum.component.lof_self (ZMod 2) (M := reducedChainsPart (ZMod 2) D pt i)
      x.1.qDegree w) _).symm
  · have h0 : DirectSum.component (ZMod 2) ℤ (reducedChainsPart (ZMod 2) D pt i) x.1.qDegree
        (DirectSum.lof (ZMod 2) ℤ _ j w) = 0 := DFinsupp.single_eq_of_ne hj
    refine (Function.extend_apply' _ _ _ ?_).trans (congrFun h0 _).symm
    rintro ⟨y, rfl⟩
    exact hj y.2.2.2

/-- A chain vanishes at the states of other heights. -/
theorem ofHeight_apply_of_ne (v : reducedChains (ZMod 2) D pt i) (x : ReducedState D pt)
    (hx : x.1.height ≠ i) : ofHeight pt i v x = 0 := by
  refine LinearMap.congr_fun (f := LinearMap.proj x ∘ₗ ofHeight pt i) (g := 0)
    (DirectSum.linearMap_ext _ fun j => LinearMap.ext fun w => ?_) v
  refine (congrFun (ofHeight_lof pt w) x).trans (Function.extend_apply' _ _ _ ?_)
  rintro ⟨y, rfl⟩
  exact hx y.2.2.1

/-- A multiple of the basis vector of a state, as a chain of the height and degree of the state. -/
def singleChain (x : {x : EnhancedState D //
      x.label (D.circleOf x.state pt) = false ∧ x.height = i ∧ x.qDegree = j}) (a : ZMod 2) :
    reducedChainsPart (ZMod 2) D pt i j :=
  Pi.single (M := fun _ => ZMod 2) x a

/-- A basis vector goes to a basis vector. -/
theorem ofHeight_single (x : {x : EnhancedState D //
      x.label (D.circleOf x.state pt) = false ∧ x.height = i ∧ x.qDegree = j}) (a : ZMod 2) :
    ofHeight pt i (DirectSum.lof (ZMod 2) ℤ _ j (singleChain pt x a)) =
      Pi.single (toReducedState pt x) a := by
  rw [ofHeight_lof]
  funext y
  by_cases hy : ∃ z, toReducedState pt (i := i) (j := j) z = y
  · obtain ⟨z, rfl⟩ := hy
    refine ((toReducedState_injective pt).extend_apply _ 0 z).trans ?_
    simp only [singleChain, Pi.single_apply, (toReducedState_injective pt).eq_iff]
  · exact (Function.extend_apply' _ (0 : ReducedState D pt → ZMod 2) y hy).trans
      (Pi.single_eq_of_ne (M := fun _ => ZMod 2) (fun h => hy ⟨x, h.symm⟩) a).symm

/-- The value at a state of a sum of chains of all heights is that of the chain of its height. -/
theorem toModule_ofHeight_apply (u : ⨁ i, reducedChains (ZMod 2) D pt i) (x : ReducedState D pt) :
    DirectSum.toModule (ZMod 2) ℤ (ReducedState D pt → ZMod 2) (ofHeight pt) u x =
      ofHeight pt x.1.height (DirectSum.component (ZMod 2) ℤ _ x.1.height u) x := by
  let p : (ReducedState D pt → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj x
  refine LinearMap.congr_fun (f := p ∘ₗ DirectSum.toModule (ZMod 2) ℤ _ (ofHeight pt))
    (g := p ∘ₗ ofHeight pt x.1.height ∘ₗ DirectSum.component (ZMod 2) ℤ _ x.1.height)
    (DirectSum.linearMap_ext _ fun i => LinearMap.ext fun v => ?_) u
  refine (congrFun (DirectSum.toModule_lof (ZMod 2) (φ := ofHeight pt) i v) x).trans ?_
  by_cases hi : x.1.height = i
  · subst hi
    exact congrArg (fun v => ofHeight pt x.1.height v x) (DirectSum.component.lof_self _ _ _).symm
  · have h0 : DirectSum.component (ZMod 2) ℤ (reducedChains (ZMod 2) D pt) x.1.height
        (DirectSum.lof (ZMod 2) ℤ _ i v) = 0 := DFinsupp.single_eq_of_ne hi
    refine (ofHeight_apply_of_ne pt v x hi).trans ?_
    exact (congrArg (fun v => ofHeight pt x.1.height v x) h0).symm

/-- **The reduced differentials agree.**  The functions on the enhanced states whose marked circle
is labelled `v₊` are the sum over all heights of the official reduced chain groups, and on each of
them the matrix of the point cubes is the official differential. -/
theorem reducedMatrix_agreement :
    Function.Bijective (DirectSum.toModule (ZMod 2) ℤ (ReducedState D pt → ZMod 2) (ofHeight pt)) ∧
      ∀ i v, Matrix.vecMul (ofHeight pt i v) (reducedMatrix D pt) =
        ofHeight pt (i + 1) (reducedChainDifferential (ZMod 2) D pt i v) := by
  refine ⟨⟨fun v w hvw => ?_, fun f => ?_⟩, fun i v => ?_⟩
  · refine DirectSum.ext_component (ZMod 2) fun i => DirectSum.ext_component (ZMod 2) fun j =>
      funext fun x => ?_
    obtain ⟨x, hx, rfl, rfl⟩ := x
    have key := fun u => (toModule_ofHeight_apply pt u ⟨x, hx⟩).trans (ofHeight_apply pt _ _ rfl)
    exact (key v).symm.trans ((congrFun hvw _).trans (key w))
  · rw [← LinearMap.mem_range, ← Finset.univ_sum_single f]
    refine Submodule.sum_mem _ fun x _ => ⟨DirectSum.lof (ZMod 2) ℤ _ x.1.height
      (DirectSum.lof (ZMod 2) ℤ _ x.1.qDegree (singleChain pt ⟨x.1, x.2, rfl, rfl⟩ (f x))), ?_⟩
    exact (DirectSum.toModule_lof (ZMod 2) _ _).trans (ofHeight_single pt _ _)
  · refine LinearMap.congr_fun (f := (reducedMatrix D pt).vecMulLinear ∘ₗ ofHeight pt i)
      (g := ofHeight pt (i + 1) ∘ₗ reducedChainDifferential (ZMod 2) D pt i)
      (DirectSum.linearMap_ext _ fun j => LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_) v
    have hd : reducedChainDifferential (ZMod 2) D pt i (DirectSum.lof (ZMod 2) ℤ _ j
        (singleChain pt x 1)) = DirectSum.lof (ZMod 2) ℤ (reducedChainsPart (ZMod 2) D pt (i + 1)) j
          fun y => (differentialCoeff D y.1 x.1 : ZMod 2) := by
      refine (DirectSum.lmap_lof _ j _).trans (congrArg _ ?_)
      exact Matrix.single_one_vecMul _ _
    change Matrix.vecMul (ofHeight pt i (DirectSum.lof (ZMod 2) ℤ _ j (singleChain pt x 1)))
      (reducedMatrix D pt) = ofHeight pt (i + 1) (reducedChainDifferential (ZMod 2) D pt i
        (DirectSum.lof (ZMod 2) ℤ _ j (singleChain pt x 1)))
    rw [ofHeight_single, Matrix.single_one_vecMul, hd]
    refine Eq.trans (funext fun y => ?_) (ofHeight_lof pt _).symm
    by_cases hy : ∃ z, toReducedState pt (i := i + 1) (j := j) z = y
    · obtain ⟨z, rfl⟩ := hy
      rw [(toReducedState_injective pt).extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ hy]
      by_contra h0
      obtain ⟨h1, h2⟩ := incidence_ne_zero D.isPlanar (x := x.1) (y := y.1) fun h => h0 (by
        show ((incidence D x.1 y.1 : ℤ) : ZMod 2) = 0
        exact (congrArg _ h).trans Int.cast_zero)
      exact hy ⟨⟨y.1, y.2, h1.trans (congrArg (· + 1) x.2.2.1), h2.trans x.2.2.2⟩, rfl⟩

end Published3.Links.PointCube
