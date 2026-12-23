/-
The contraction of the odd Khovanov complex with the sum of the circles, and the product with the
circle through a point.
-/
import Canon.Lemmas.Khovanov.Odd.CircleComparison
import Canon.Lemmas.Khovanov.Odd.EdgeDegree
import Canon.Lemmas.Khovanov.Odd.EdgeMapCompose
import Canon.Lemmas.Khovanov.Odd.PointSignExists
import Canon.Lemmas.FurtherTheorems.ReducedOdd.Contraction

/-!
# Two operators on the odd Khovanov complex

On the exterior algebra of the circles of a state there are the contraction with the form that
sends every circle to one, and the product with the circle through a chosen point.  With the sign
`FurtherTheorems.ReducedOdd.vertexSign` of the state, both commute with the map of every edge.
-/

noncomputable section

namespace FurtherTheorems.ReducedOdd

open CliffordAlgebra (contractLeft)
open Diagram OddKhovanov

universe u

variable (R : Type u) [CommRing R] {D : PD}

/-- The form that sends every circle of a state to one. -/
def circleSum (D : PD) (s : D.State) : Module.Dual R (D.Circle s →₀ R) :=
  Finsupp.linearCombination R fun _ => (1 : R)

/-- The value of the form on a multiple of a circle. -/
@[simp]
theorem circleSum_single {s : D.State} (C : D.Circle s) (r : R) :
    circleSum R D s (Finsupp.single C r) = r := by
  simp [circleSum]

/-- The form is carried to itself by every transfer. -/
theorem circleSum_comp_lmapDomain (s t : D.State) :
    circleSum R D t ∘ₗ Finsupp.lmapDomain R R (circleTransfer D s t) = circleSum R D s := by
  refine Finsupp.lhom_ext fun C r => ?_
  simp

/-- The sign of a state: it changes along the edges that split a circle, and not along those that
merge two. -/
def vertexSign (D : PD) (s : D.State) : R :=
  (-1) ^ ((KhovanovOdd.weight s + Fintype.card (D.Circle s)) / 2)

/-- The sign of a state is its own inverse. -/
theorem vertexSign_mul_self (s : D.State) : vertexSign R D s * vertexSign R D s = 1 := by
  rw [vertexSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- The sign of a state along an edge. -/
theorem vertexSign_target (e : Edge D) :
    vertexSign R D e.target = (if e.IsSplit then -1 else 1) * vertexSign R D e.source := by
  obtain ⟨⟨s, c⟩, hs⟩ := e
  change s c = false at hs
  change vertexSign R D (Function.update s c true) = _ * vertexSign R D s
  unfold vertexSign
  rw [KhovanovOdd.weight_update hs]
  by_cases h : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)
  · rw [if_pos (show Edge.IsSplit ⟨(s, c), hs⟩ from h), ← pow_succ',
      (KhovanovOdd.card_circle_edge hs).1 h]
    congr 1
    omega
  · rw [if_neg (show ¬ Edge.IsSplit ⟨(s, c), hs⟩ from h), one_mul,
      ← (KhovanovOdd.card_circle_edge hs).2 h]
    congr 2
    omega

/-- The contraction with the form that sends every circle to one commutes with a merge and
anticommutes with a split. -/
theorem contractLeft_edgeMap (a : Arrows D) (e : Edge D) (x : CircleExterior R D e.source) :
    contractLeft (circleSum R D e.target) (edgeMap R a e x) =
      (if e.IsSplit then -1 else 1 : R) •
        edgeMap R a e (contractLeft (circleSum R D e.source) x) := by
  obtain ⟨⟨s, c⟩, hs⟩ := e
  change s c = false at hs
  by_cases h : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)
  · rw [if_pos (show Edge.IsSplit ⟨(s, c), hs⟩ from h), edgeMap_of_eq a hs h, edgeMap_of_eq a hs h,
      ExteriorAlgebra.contractLeft_ι_mul', transferHom, contractLeft_map,
      circleSum_comp_lmapDomain, arrowDiff, map_sub, circleSum_single, circleSum_single, sub_self,
      zero_smul, zero_sub, neg_one_smul]
  · rw [if_neg (show ¬ Edge.IsSplit ⟨(s, c), hs⟩ from h), edgeMap_of_ne a hs h,
      edgeMap_of_ne a hs h, one_smul, transferHom, contractLeft_map, circleSum_comp_lmapDomain]

/-- The circle of a state through a point of the diagram, which is a dart or a component without
crossings. -/
def pointCircle (p : D.Dart ⊕ Fin D.loops) (s : D.State) : D.Circle s :=
  p.elim (D.dartCircle s) (D.loopCircle s)

/-- The product with the circle through a point commutes with a merge and anticommutes with a
split. -/
theorem ι_mul_edgeMap (p : D.Dart ⊕ Fin D.loops) (a : Arrows D) (e : Edge D)
    (x : CircleExterior R D e.source) :
    ExteriorAlgebra.ι R (Finsupp.single (pointCircle p e.target) 1) * edgeMap R a e x =
      (if e.IsSplit then -1 else 1 : R) •
        edgeMap R a e (ExteriorAlgebra.ι R (Finsupp.single (pointCircle p e.source) 1) * x) := by
  obtain ⟨⟨s, c⟩, hs⟩ := e
  change s c = false at hs
  change ExteriorAlgebra.ι R (Finsupp.single (pointCircle p (Function.update s c true)) 1) * _ =
    _ • edgeMap R a _ (ExteriorAlgebra.ι R (Finsupp.single (pointCircle p s) 1) * x)
  by_cases h : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)
  · rw [if_pos (show Edge.IsSplit ⟨(s, c), hs⟩ from h), edgeMap_of_eq a hs h, edgeMap_of_eq a hs h,
      map_mul, transferHom_ι_single, ExteriorAlgebra.ι_mul_ι_mul_swap, neg_one_smul, neg_inj,
      ← mul_assoc, ← mul_assoc, ← sub_eq_zero, ← sub_mul, ← mul_sub, ← map_sub]
    suffices key : ExteriorAlgebra.ι R (arrowDiff R a (Function.update s c true) c) *
        ExteriorAlgebra.ι R (Finsupp.single (pointCircle p (Function.update s c true)) (1 : R) -
          Finsupp.single (circleTransfer D s (Function.update s c true) (pointCircle p s)) 1) = 0 by
      rw [key, zero_mul]
    rcases p with d | l
    · exact arrowDiff_mul_single_sub a hs h ((D.dartCircle_eq_iff_circleSetoid s _ _).2
        (D.circleSetoid_circleRoot s d))
    · show _ * ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle _ l) (1 : R) -
          Finsupp.single (D.loopCircle _ l) 1) = 0
      rw [sub_self, map_zero, mul_zero]
  · rw [if_neg (show ¬ Edge.IsSplit ⟨(s, c), hs⟩ from h), edgeMap_of_ne a hs h,
      edgeMap_of_ne a hs h, one_smul, map_mul, transferHom_ι_single]
    congr 3
    rcases p with d | l
    · exact (circleTransfer_dartCircle (fun _ _ => dartCircle_of_merge hs h) d).symm
    · rfl

variable {R}

/-- A family of operators on the exterior algebras of the states, as an operator on the chains with
the signs of the states. -/
def signedEnd (T : ∀ s : D.State, Module.End R (CircleExterior R D s)) :
    Module.End R (ChainGroup R D) :=
  LinearMap.pi fun s => vertexSign R D s • T s ∘ₗ LinearMap.proj s

/-- The component of the value at a state. -/
theorem signedEnd_apply (T : ∀ s : D.State, Module.End R (CircleExterior R D s))
    (x : ChainGroup R D) (s : D.State) : signedEnd T x s = vertexSign R D s • T s (x s) :=
  rfl

/-- The composite of two such operators has no signs. -/
theorem signedEnd_signedEnd (T T' : ∀ s : D.State, Module.End R (CircleExterior R D s))
    (x : ChainGroup R D) (s : D.State) : signedEnd T (signedEnd T' x) s = T s (T' s (x s)) := by
  rw [signedEnd_apply, signedEnd_apply, map_smul, smul_smul, vertexSign_mul_self, one_smul]

/-- Operators that commute with the merges and anticommute with the splits give an operator that
commutes with the differential, for any signs of the edges. -/
theorem signedEnd_differential (T : ∀ s : D.State, Module.End R (CircleExterior R D s))
    (a : Arrows D)
    (hT : ∀ (e : Edge D) (x : CircleExterior R D e.source),
      T e.target (edgeMap R a e x) =
        (if e.IsSplit then -1 else 1 : R) • edgeMap R a e (T e.source x))
    (ε : Edge D → ℤˣ) (x : ChainGroup R D) :
    signedEnd T (differential R a ε x) = differential R a ε (signedEnd T x) := by
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
  change signedEnd T
      (LinearMap.single R (CircleExterior R D) e.target (edgeMap R a e (x e.source))) =
    LinearMap.single R (CircleExterior R D) e.target
      (edgeMap R a e (vertexSign R D e.source • T e.source (x e.source)))
  funext t
  rw [signedEnd_apply]
  by_cases h : t = e.target
  · subst h
    rw [LinearMap.single_apply, LinearMap.single_apply, Pi.single_eq_same, Pi.single_eq_same, hT,
      vertexSign_target, smul_smul, map_smul]
    split_ifs <;> simp
  · rw [LinearMap.single_apply, LinearMap.single_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h,
      map_zero, smul_zero]

end FurtherTheorems.ReducedOdd
