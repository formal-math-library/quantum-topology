/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColouredFilling
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.MovedVector
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.Reading
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.SameClass.Boundary
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.SameClass.MovedMap
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.SameClass.SameTracks

/-!
# Coloured graphs as fillings with Lagrangian subspaces

The surgery theory with gluing anomaly is constructed from fillings whose arcs are named by the
inputs of the coupons.  A coloured graph in a manifold that fills a surface is read as such a
filling, for any map in its homotopy class that extends the map of the surface.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredFilling.toExtendedFilling`: the filling that is read.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT AlgebraicTopology
open FieldTheoryResults.HQFTUnique ShortProofs.SurgeryHQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Surfaces that are isomorphic to the parts and the whole of a disjoint union form one, if the
isomorphisms commute with the inclusions. -/
def unionOfIso {M M' M'' N N' N'' : ExtendedXSurface X x} (U : N.DisjointUnion N' N'')
    (D : M.toXManifold.DisjointUnion M'.toXManifold M''.toXManifold) (e : M.Iso N) (e' : M'.Iso N')
    (e'' : M''.Iso N'') (hi : ∀ m, e''.toXHomeomorph.toDiffeomorph (D.i m) =
      U.toDisjointUnion.i (e.toXHomeomorph.toDiffeomorph m))
    (hj : ∀ m, e''.toXHomeomorph.toDiffeomorph (D.j m) =
      U.toDisjointUnion.j (e'.toXHomeomorph.toDiffeomorph m)) : M.DisjointUnion M' M'' where
  toDisjointUnion := D
  lagrangian_eq := by
    have key : ∀ {A B : ExtendedXSurface X x} (f : A.Iso B)
        {i : A.toXManifold.M → M''.toXManifold.M} {j : B.toXManifold.M → N''.toXManifold.M}
        (hi : Continuous i) (hj : Continuous j),
        (∀ m, e''.toXHomeomorph.toDiffeomorph (i m) = j (f.toXHomeomorph.toDiffeomorph m)) →
        (B.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨j, hj⟩)).comap
            (singularCohomologyB.map ℝ ℝ 1 ⟨e''.toXHomeomorph.toDiffeomorph.symm,
              e''.toXHomeomorph.toDiffeomorph.symm.continuous⟩) =
          A.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨i, hi⟩) := by
      intro A B f i j hi hj h
      rw [← f.map_lagrangian, map_diffeomorph_eq_comap, comap_comap_comp, comap_comap_comp]
      refine congrArg (fun g => B.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 g))
        (ContinuousMap.ext fun m => ?_)
      refine (e''.toXHomeomorph.toDiffeomorph.symm_apply_eq).2 ((congrArg j ?_).trans (h _).symm)
      exact (f.toXHomeomorph.toDiffeomorph.apply_symm_apply m).symm
    rw [← e''.map_lagrangian, map_diffeomorph_eq_comap, U.lagrangian_eq, Submodule.comap_inf]
    exact congrArg₂ _ (key e _ _ hi) (key e' _ _ hj)

namespace ColouredFilling

section Map

variable {N : XManifold.{0} X x 2} {P : ColouredFilling S φ N}

/-- Two maps in the class of the graph that extend the map of the surface are homotopic relative to
it. -/
theorem homotopicRel_of_extends (hX : IsEilenbergMacLaneOneB G X) {g g' : P.mapClass.Rep}
    (hg : P.Extends g) (hg' : P.Extends g') : g.1.1.HomotopicRel g'.1.1
      (Subtype.val ⁻¹' (range P.space.incl₁ ∪ P.points)) := by
  refine homotopicRel_outgoing P.toXGraph.bare hX P.graph.isClosed_support
    (GGraph.incl₁_mem P.isFilling.2.support_subset) (fun p hp => ?_) (fun m => ?_) ?_
  · exact (P.point_mem p hp).2.1.mono_right (P.space.range_union ▸ subset_union_right)
  · obtain ⟨m, rfl⟩ := P.target.toDiffeomorph.surjective m
    exact (hg m).trans (hg' m).symm
  · obtain ⟨H⟩ := Quotient.exact (g.2.trans g'.2.symm)
    exact ⟨{ toHomotopy := H.toHomotopy,
             prop' := fun t p hp => H.eq_fst t (hp.imp_left .inr) }⟩

variable {g : P.mapClass.Rep} (hg : P.Extends g) (r : (P.withMap g).Reading)

/-- The surface is that of the filling that is read. -/
def iso : N.XHomeomorph (r.toFilling P.isFilling).surface where
  toDiffeomorph := P.target.toDiffeomorph
  isPreserving := P.target.isPreserving
  image_basepoints := P.target.image_basepoints
  charMap_comp := hg

end Map

variable {N : ExtendedXSurface X x} {P : ColouredFilling S φ N.toXManifold} (n : ℤ)
  {g : P.mapClass.Rep} (hg : P.Extends g) (r : (P.withMap g).Reading)

/-- The filling that is read, with the Lagrangian subspace of the surface and the weight `n`. -/
def toExtendedFilling : ExtendedFilling S φ where
  toFilling := r.toFilling P.isFilling
  lagrangian := N.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
    ⟨(iso hg r).symm.toDiffeomorph, (iso hg r).symm.toDiffeomorph.continuous⟩)
  isLagrangian := isLagrangianB_map_xHomeomorph (iso hg r).symm N.isLagrangian
  weight := n

/-- The filling that is read fills the surface. -/
def readIso : (toExtendedFilling n hg r).surface.Iso N where
  toXHomeomorph := (iso hg r).symm
  map_lagrangian := rfl

variable (P) in
/-- The manifold of a coloured graph with the Lagrangian subspace of the surface that it fills and
the weight `n`. -/
def weighted : WeightedXCobordism PUnit.{1} PUnit.unit where
  toXCobordism := P.toXGraph.bare
  lagrangian₀ := ⊥
  isLagrangian₀ :=
    have : IsEmpty (toClosedSurface P.toXGraph.bare.xBase₀).carrier := P.isFilling.1
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _
  lagrangian₁ := N.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
    ⟨P.seam.toDiffeomorph, P.seam.toDiffeomorph.continuous⟩)
  isLagrangian₁ := isLagrangianB_map_xHomeomorph P.seam N.isLagrangian
  weight := n

variable (P) in
/-- The filled extended surface, with its map to the target forgotten. -/
def seamIso : (P.weighted n).base₁.Iso
    ⟨N.toXManifold.map (ContinuousMap.const X PUnit.unit) rfl, N.lagrangian, N.isLagrangian⟩ :=
  ⟨P.seam, rfl⟩

end ColouredFilling

end FurtherTheory.GraphHQFT

end
