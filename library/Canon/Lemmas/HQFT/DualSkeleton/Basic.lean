/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.OrientedFaces
import Canon.RelativeModular.Spherical.StateSum

/-!
# Coloured skeletons and the graphs round their vertices

A skeleton of a closed 3-manifold is an oriented 2-dimensional complex whose complement consists of
open balls.  The skeleton dual to a triangulation has a ball round every vertex, a region for every
edge, which is a disc between the balls of the two ends, a rim for every triangle and a vertex in
every tetrahedron.

Turaev and Virelizier colour the regions with simple objects.  Every oriented rim then has a
multiplicity module, dual to that of the opposite orientation, and every vertex of the skeleton has
a coloured graph on the sphere round it, whose number is a linear form on the modules of the four
rims that leave it.  These forms are contracted along the rims.

## Main definitions

* `HQFT.DualSkeleton.ColouredRegions`: the coloured regions as they are met between two balls.
* `HQFT.DualSkeleton.ColouredRegions.rimModule`: the multiplicity module of an oriented rim.
* `HQFT.DualSkeleton.ColouredRegions.ContractionVectors`: the contraction vectors of the rims.
* `HQFT.DualSkeleton.ColouredRegions.ContractionVectors.linkGraphValue`: the number of the graph
  round a vertex.
-/

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB StringDiagram
open PreAbstractSimplicialComplex

universe w v₁ u₁

noncomputable section

namespace HQFT.DualSkeleton

variable {V : Type*} {C : Type u₁}

/-- The coloured oriented regions of a dual skeleton, as they are met on the way from one ball to
another: for the balls of `x` and `y` the colour of the region between them, and `true` if the way
from `x` to `y` crosses it positively. -/
structure ColouredRegions (V : Type*) (C : Type*) where
  /-- The region between two balls. -/
  cross : V → V → C × Bool
  /-- The way back crosses the region in the other direction. -/
  cross_swap : ∀ x y, x ≠ y → cross y x = flipEnd (cross x y)

variable [LinearOrder V] {K : PreAbstractSimplicialComplex V} [Category.{v₁} C]
  [MonoidalCategory C]

open Classical in
/-- The regions of the edges with the colours `c` and the orientations `ε`: the way from `x` to `y`
along the edge `x < y` crosses the region of the edge positively if `ε` is `true` there. -/
def colouredRegions (c : K.OrdEdge → C) (ε : K.OrdEdge → Bool) : ColouredRegions V C where
  cross x y :=
    if h : x < y ∧ {x, y} ∈ K.faces then (c ⟨(x, y), h⟩, ε ⟨(x, y), h⟩)
    else if h : y < x ∧ {y, x} ∈ K.faces then (c ⟨(y, x), h⟩, !ε ⟨(y, x), h⟩)
    else (𝟙_ C, decide (x < y))
  cross_swap x y hxy := by
    rcases lt_or_gt_of_ne hxy with h | h <;>
    by_cases h' : {x, y} ∈ K.faces <;>
    simp [flipEnd, h, h.not_gt, h', Finset.pair_comm y x]

variable [RightRigidCategory C] [PivotalCategoryB C] (k : Type w) [Field k] [Preadditive C]
  [Linear k C]

/-- The number of a coloured graph on the sphere, given by a drawing in the plane. -/
def graphValue (P : MarkedDrawing C) : k :=
  endScalar k ((denote (graphCoupons C)).map (P.lower ≫ P.upper))

namespace ColouredRegions

variable (X : ColouredRegions V C)

omit [LinearOrder V] [PivotalCategoryB C] [Preadditive C] in
/-- The multiplicity module of the rim of the triangle `x`, `y`, `z`, oriented so that the loop
through the balls of `x`, `y`, `z` and back runs round it positively.  The factors are the colours
of the regions that the loop crosses, the dual where it crosses negatively; the first region is the
one between `x` and `y`. -/
abbrev rimModule (x y z : V) : Type v₁ :=
  𝟙_ C ⟶ rowObj (endRow id [X.cross x y, X.cross y z, X.cross z x])

/-- The pairing of the modules of the two orientations of a rim: the number of the graph with two
vertices and an edge for every region at the rim. -/
def rimPairing {x y z : V} (h : x ≠ y ∧ y ≠ z ∧ z ≠ x) (v : X.rimModule x y z)
    (w : X.rimModule x z y) : k :=
  graphValue k (thetaGraph (X.cross x y) (X.cross y z) (X.cross z x) v
    (w ≫ eqToHom (by
      rw [X.cross_swap z x h.2.2, X.cross_swap y z h.2.1, X.cross_swap x y h.1])))

variable (K) in
/-- Vectors of the oriented rims such that the tensor `∑ i, vec i x y z ⊗ vec i x z y` is the
contraction vector of the rim: the inverse of the pairing of its two orientations. -/
structure ContractionVectors where
  /-- The number of summands. -/
  card : ℕ
  /-- The vectors. -/
  vec : Fin card → ∀ x y z, X.rimModule x y z
  /-- With another first region a vector changes by the cyclic isomorphism. -/
  vec_turn : ∀ i x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x → {x, y, z} ∈ K.faces →
    vec i y z x = turnEnds (vec i x y z)
  /-- The tensor is inverse to the pairing. -/
  sum_smul : ∀ {x y z} (h : x ≠ y ∧ y ≠ z ∧ z ≠ x), {x, y, z} ∈ K.faces →
    ∀ v : X.rimModule x y z, ∑ i, X.rimPairing k h v (vec i x z y) • vec i x y z = v

omit [LinearOrder V] [PivotalCategoryB C] [Preadditive C] [RightRigidCategory C]
  [MonoidalCategory C] [Category.{v₁} C] in
/-- The graph on the sphere round the vertex of the skeleton in a tetrahedron, whose vertices are
numbered by `p`: its vertex `a` is the rim that leaves through the face opposite to `p a`, and its
edges lie in the regions.  The sphere is oriented inwards and the numbering `p` is negative in the
manifold, so that the faces opposite to `p 0`, `p 1`, `p 2`, `p 3` are in positive order. -/
def linkLabelling (p : Fin 4 → V) (hp : Function.Injective p) : TetrahedralLabelling C where
  edgeEnd a b _ := X.cross (p (TuraevViro.oppositeEdge a b).2) (p (TuraevViro.oppositeEdge a b).1)
  edgeEnd_symm a b h := by
    have hs : TuraevViro.oppositeEdge b a =
        ((TuraevViro.oppositeEdge a b).2, (TuraevViro.oppositeEdge a b).1) := by
      revert a b; decide
    have hn : (TuraevViro.oppositeEdge a b).2 ≠ (TuraevViro.oppositeEdge a b).1 := by
      revert a b; decide
    rw [hs]
    exact X.cross_swap _ _ (hp.ne hn)

omit [LinearOrder V] [PivotalCategoryB C] [Preadditive C] [RightRigidCategory C]
  [MonoidalCategory C] [Category.{v₁} C] in
/-- The ends at the vertex `τ 0` of the graph are the regions round the rim, in the order in which
the loop through the balls of the other three vertices crosses them. -/
theorem ends_linkLabelling (p : Fin 4 → V) (hp : Function.Injective p)
    (τ : alternatingGroup (Fin 4)) : (X.linkLabelling p hp).ends τ =
      [X.cross (p (τ.1 3)) (p (τ.1 2)), X.cross (p (τ.1 2)) (p (τ.1 1)),
        X.cross (p (τ.1 1)) (p (τ.1 3))] := by
  have h : ∀ τ : alternatingGroup (Fin 4),
      TuraevViro.oppositeEdge (τ.1 0) (τ.1 1) = (τ.1 2, τ.1 3) ∧
      TuraevViro.oppositeEdge (τ.1 0) (τ.1 3) = (τ.1 1, τ.1 2) ∧
      TuraevViro.oppositeEdge (τ.1 0) (τ.1 2) = (τ.1 3, τ.1 1) := by decide
  simp only [TetrahedralLabelling.ends, linkLabelling, h τ]

variable {X k} in
/-- The number of the graph round the vertex in the tetrahedron `σ`, whose vertices are numbered by
`π`, with the vectors on its four rims that the indices `m` select. -/
def ContractionVectors.linkGraphValue (B : X.ContractionVectors K k)
    (m : K.OrdTriangle → Fin B.card) (σ : K.OrdTetrahedron) (π : Equiv.Perm (Fin 4)) : k :=
  graphValue k ((X.linkLabelling (σ.toFun ∘ π)
    (σ.toFun_injective.comp π.injective)).tetrahedralGraph fun τ =>
      B.vec (m (![σ.face0, σ.face1, σ.face2, σ.face3] (π (τ.1 0)))) _ _ _ ≫
        eqToHom (congrArg (fun l => rowObj (endRow id l))
          (X.ends_linkLabelling (σ.toFun ∘ π) _ τ).symm))

end ColouredRegions

end HQFT.DualSkeleton

end
