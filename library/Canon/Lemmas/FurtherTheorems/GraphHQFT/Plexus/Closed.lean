/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.EdgeStates

/-!
# The state sum of a plexus in a closed manifold

The faces of a plexus can be coloured as soon as every degree has a simple object.  Without arcs and
coupons the state sum of the plexus is the state sum of Turaev and Virelizier of the closed manifold
with its map.

## Main results

* `FurtherTheory.GraphHQFT.StateSumPresentation.nonempty_faceColouring`: colourings of the faces.
* `FurtherTheory.GraphHQFT.StateSumPresentation.stateSum_eq_gradedStateSum`: the state sum of the
  triangulation.
* `FurtherTheory.GraphHQFT.StateSumPresentation.stateSum_eq_of_isGradedStateSum`: the invariant of
  the manifold.
-/

open Set CategoryTheory MonoidalCategory TensorCat

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT.StateSumPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : StateSumPresentation P}
  {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- **The faces can be coloured** if every degree has a simple object. -/
theorem nonempty_faceColouring {n : G → ℕ} (hn : ∀ a, 0 < n a) :
    Nonempty (Q.FaceColouring φ n) :=
  ⟨⟨fun r => ⟨(existsUnique_isLabel φ r).choose, 0, hn _⟩,
    fun r => (existsUnique_isLabel φ r).choose_spec.1⟩⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {n : G → ℕ} {R : ∀ a, Fin (n a) → C}
  {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal] (U : P.graph.Leg → D) (V : Fin P.graph.arcs → D)
  (κ : ∀ (l : P.graph.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
    F.obj (signed (l.tip.2 != false) (U l)) ⊗ A)
  (f : ∀ c : Fin P.graph.coupons,
    tensorObj (fun i => signed (((P.graph.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
      tensorObj fun i => signed (((P.graph.legs c true).get i).2 != true) (U ⟨c, true, i⟩))
  [IsEmpty (Fin P.graph.arcs)] [IsEmpty (Fin P.graph.coupons)]
  (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)

include hK in
/-- **Closed manifolds.**  Without arcs and coupons the state sum of a plexus is that of Turaev and
Virelizier. -/
theorem stateSum_eq_gradedStateSum (hR : ∀ a i, IsSimpleObject k (R a i)) {g : C(P.space.W, X)}
    (hg : ∀ m, Q.map.1.1 m = g m.1) {α : Q.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (hα : HQFT.HasEdgeHolonomy Q.T g φ α) (oT : Q.T.Orientation 3) (ho : oT.sign = Q.sign) :
    Q.stateSum φ R F U V κ f = HQFT.gradedStateSum k n R hR Q.T oT α := by
  refine stateSum_eq_of_graphWeight hR hg hα oT ho hK (fun z s m o hs _ => ⟨fun r r' h =>
    congrArg z.colour ((bijective_edge hK).1 h), fun t => hs t ?_, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩) fun c hc s _ => ?_
  · rintro (⟨l, -⟩ | ⟨l, -⟩) <;> exact isEmptyElim l
  · rw [FaceColouring.graphWeight, Fintype.prod_empty (ι := P.graph.Leg),
      Fintype.prod_empty (ι := Fin P.graph.coupons), mul_one, mul_one]
    exact finprod_comp_equiv (f := fun e => StateSum.sphericalTrace k (R _ (c e).2) (𝟙 _))
      (.ofBijective _ (bijective_edge hK))

variable {φ} {γ : Grading G C}

include hK in
/-- **The invariant of the closed manifold.**  Without arcs and coupons the state sum of a plexus is
the state sum invariant of the manifold with a map in the homotopy class. -/
theorem stateSum_eq_of_isGradedStateSum (hγ : γ.IsGFusion k)
    (hR : ∀ a, γ.IsRepresentativeSimples k a (R a))
    (hdim : PivotalCategoryB.categoryDim k (R 1) ≠ 0) {g : C(P.space.W, X)}
    (hg : (g.comp ⟨_, continuous_subtype_val⟩).Homotopic Q.map.1.1) {z : k}
    (hz : HQFT.IsGradedStateSum k γ φ P.space.orientation.toOrientation g z) :
    Q.stateSum φ R F U V κ f = z := by
  have : T2Space P.space.W := Q.T.toHomeomorph.t2Space
  have := ModelWithCorners.Boundaryless.of_boundary_eq_empty Q.boundary_eq
  have hsupp : ∀ w, w ∈ P.graph.supportᶜ := fun w => by
    rw [support_eq, squares, RibbonGraph.middles, iUnion_of_empty, iUnion_of_empty, union_empty]
    exact notMem_empty w
  let i : C(P.space.W, ↥P.graph.supportᶜ) := ⟨fun w => ⟨w, hsupp w⟩, by fun_prop⟩
  obtain ⟨oT, ho⟩ := Q.isOfClass.exists_orientation_sign_eq Q.isFundamentalCycle
  have hα : ∀ e : Q.T.complex.toPreAbstractSimplicialComplex.OrdEdge, ∃ p : Path x x,
      ∀ t, p t = (Q.map.1.1.comp i) (Q.T.edgePath (v := e.1.1) (w := e.1.2) e.2.2 t) := fun e =>
    ⟨((Q.T.edgePath (v := e.1.1) (w := e.1.2) e.2.2).map (Q.map.1.1.comp i).continuous).cast
      (Q.map_vertex e.1.1).symm (Q.map_vertex e.1.2).symm, fun _ => rfl⟩
  choose p hp using hα
  refine (stateSum_eq_gradedStateSum φ F U V κ f hK (fun a i => (hR a).end_scalar i)
    (g := Q.map.1.1.comp i) (fun m => rfl) (α := fun e => φ (.mk (p e)))
    (fun e => ⟨p e, hp e, rfl⟩) oT ho).trans ?_
  refine (hz _).1 ⟨Q.T, oT, _, _, n, R, hR, hγ, hdim, hK, ?_, hg.comp (.refl i),
    fun e => ⟨p e, hp e, rfl⟩, rfl⟩
  rw [← oT.signedChain_sign, ho]
  exact Q.isFundamentalCycle

end FurtherTheory.GraphHQFT.StateSumPresentation
