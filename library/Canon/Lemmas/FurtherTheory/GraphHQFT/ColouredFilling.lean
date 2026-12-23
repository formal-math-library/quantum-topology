/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.SurfaceMaps

/-!
# Coloured graphs that fill a surface

A coloured graph in a manifold without incoming end fills the surface that is identified with the
outgoing end.  A cobordism without graph can be glued on, and two such graphs have a disjoint union.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredFilling`: coloured graphs that fill a surface.
* `FurtherTheory.GraphHQFT.ColouredFilling.Glued`: a cobordism is glued on.
* `FurtherTheory.GraphHQFT.ColouredFilling.Joined`: disjoint unions.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

variable (S φ) in
/-- A coloured `G`-graph in a manifold without incoming end whose outgoing end is identified with
the X-surface `N`. -/
structure ColouredFilling (N : XManifold.{0} X x 2) extends ColouredXGraph S φ where
  isFilling : toXGraph.IsFilling
  /-- The identification. -/
  target : N.toHomotopy.XHomeomorph (toXGraph.outgoing isFilling.2.support_subset)

namespace ColouredFilling

variable {N : XManifold.{0} X x 2} (P : ColouredFilling S φ N)

/-- The map `g` off the graph extends the map of the surface. -/
def Extends (g : P.mapClass.Rep) : Prop :=
  ∀ m, g.1.1 (GGraph.surfaceIncl₁ P.isFilling.2.support_subset (P.target.toDiffeomorph m)) =
    N.charMap m

theorem exists_extends : ∃ g : P.mapClass.Rep, P.Extends g := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep P.mapClass
  obtain ⟨g, -, hg⟩ := GGraph.exists_exact₁ P.isFilling.2.support_subset P.target ⟨f, hf⟩
  exact ⟨g, hg⟩

variable {P}

variable (P) in
/-- The filled surface, with its map to the target forgotten, onto which a cobordism is glued. -/
def seam : P.toXGraph.bare.xBase₁.XHomeomorph (N.map (ContinuousMap.const X PUnit.unit) rfl) :=
  XManifold.XHomeomorph.symm ⟨P.target.toDiffeomorph, P.target.isPreserving,
    P.target.image_basepoints, fun _ => rfl⟩

/-- The coloured graph `Q` is the coloured graph `P` with the X-cobordism `W`, which carries no
graph, glued on. -/
structure Glued (W : XCobordism.{0} X x 2) (P : ColouredFilling S φ W.xBase₀)
    (Q : ColouredFilling S φ W.xBase₁) where
  /-- The manifolds are glued. -/
  gluing : XCobordism.Gluing P.toXGraph.bare (W.map (ContinuousMap.const X PUnit.unit) rfl)
    Q.toXGraph.bare P.seam
  target_eq : ∀ m, Q.target.toDiffeomorph m = gluing.base₁.toDiffeomorph m
  /-- The map off `P`. -/
  map₀ : P.mapClass.Rep
  extends₀ : P.Extends map₀
  /-- The map off `Q`. -/
  map : Q.mapClass.Rep
  map_eq : ∀ w h, map.1.1 ⟨gluing.j₁ w, h⟩ = W.charMap w
  /-- The coloured graph `P` is a part of `Q`. -/
  embedding : (P.withMap map₀).Embedding (Q.withMap map) gluing.j₀
  bijective_arc : Function.Bijective embedding.arc
  bijective_coupon : Function.Bijective embedding.coupon
  points_eq : ∃ p ⊆ gluing.j₀ '' (P.space.incl₁ '' P.space.base₁.basepoints),
    Q.points = gluing.j₀ '' P.points ∪ p

/-- The coloured graph `Q` is the disjoint union of `P` and `P'`. -/
structure Joined {N' N'' : XManifold.{0} X x 2} (U : N.DisjointUnion N' N'')
    (P : ColouredFilling S φ N) (P' : ColouredFilling S φ N') (Q : ColouredFilling S φ N'') where
  /-- The manifold is the disjoint union. -/
  union : XCobordism.DisjointUnion P.toXGraph.bare P'.toXGraph.bare Q.toXGraph.bare
  target_i : ∀ m, Q.target.toDiffeomorph (U.i m) = union.base₁.i (P.target.toDiffeomorph m)
  target_j : ∀ m, Q.target.toDiffeomorph (U.j m) = union.base₁.j (P'.target.toDiffeomorph m)
  /-- The map off `P`. -/
  map₀ : P.mapClass.Rep
  extends₀ : P.Extends map₀
  /-- The map off `P'`. -/
  map₁ : P'.mapClass.Rep
  extends₁ : P'.Extends map₁
  /-- The map off `Q`. -/
  map : Q.mapClass.Rep
  /-- The coloured graph `P` is a part of `Q`. -/
  embedding₀ : (P.withMap map₀).Embedding (Q.withMap map) union.i
  /-- The coloured graph `P'` is a part of `Q`. -/
  embedding₁ : (P'.withMap map₁).Embedding (Q.withMap map) union.j
  isCompl_arc : IsCompl (range embedding₀.arc) (range embedding₁.arc)
  isCompl_coupon : IsCompl (range embedding₀.coupon) (range embedding₁.coupon)
  points_eq : Q.points = union.i '' P.points ∪ union.j '' P'.points

/-- The map off the whole graph extends that of the outgoing surface. -/
theorem Glued.extends {W : XCobordism.{0} X x 2} {P : ColouredFilling S φ W.xBase₀}
    {Q : ColouredFilling S φ W.xBase₁} (D : Glued W P Q) : Q.Extends D.map := fun m => by
  have e : Q.space.incl₁ (Q.target.toDiffeomorph m) = D.gluing.j₁ (W.incl₁ m) :=
    (congrArg Q.space.incl₁ (D.target_eq m)).trans (D.gluing.incl₁_comp m).symm
  have h := GGraph.incl₁_mem Q.isFilling.2.support_subset (Q.target.toDiffeomorph m)
  exact (congrArg D.map.1.1 (Subtype.ext e)).trans (D.map_eq _ (e ▸ h))

/-- The map off the union extends that of the surface. -/
theorem Joined.extends {N' N'' : XManifold.{0} X x 2} {U : N.DisjointUnion N' N''}
    {P' : ColouredFilling S φ N'} {Q : ColouredFilling S φ N''} (D : Joined U P P' Q) :
    Q.Extends D.map := fun m => by
  have h := fun m => GGraph.incl₁_mem Q.isFilling.2.support_subset (Q.target.toDiffeomorph m)
  rcases U.isCompl_range.sup_eq_top.ge (mem_univ m) with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine Eq.trans ?_ ((D.extends₀ m).trans (U.charMap_i m).symm)
    exact D.embedding₀.map_eq _ _ ((congrArg Q.space.incl₁ (D.target_i m)).trans
      (D.union.incl₁_i _).symm)
  · refine Eq.trans ?_ ((D.extends₁ m).trans (U.charMap_j m).symm)
    exact D.embedding₁.map_eq _ _ ((congrArg Q.space.incl₁ (D.target_j m)).trans
      (D.union.incl₁_j _).symm)

end ColouredFilling

end FurtherTheory.GraphHQFT
