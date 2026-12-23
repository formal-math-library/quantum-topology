import Canon.DefectTQFT.RelativeStateSum

/-!
# Colourings of a point and of an edge

* `FurtherTheory.noVertices`, `FurtherTheory.onePoint`, `FurtherTheory.oneEdge`: the simplices of
  dimension at most one.
* `FurtherTheory.colourEdge`: the colouring of the edge by an object.
* `FurtherTheory.colourNothing`: the colouring of the complex without vertices.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex DefectTQFT

universe u v u₁ w'

noncomputable section

namespace FurtherTheory

/-- The complex without vertices. -/
abbrev noVertices : PreAbstractSimplicialComplex (Fin 0) :=
  ⊥

/-- The complex of one point. -/
abbrev onePoint : PreAbstractSimplicialComplex (Fin 1) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩

/-- The complex of one edge. -/
abbrev oneEdge : PreAbstractSimplicialComplex (Fin 2) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩

instance : IsEmpty noVertices.OrdEdge :=
  ⟨fun e => e.1.1.elim0⟩

instance : IsEmpty noVertices.OrdTriangle :=
  ⟨fun t => t.1.1.elim0⟩

instance : IsEmpty onePoint.OrdEdge :=
  ⟨fun e => e.2.1.ne (Subsingleton.elim _ _)⟩

instance : IsEmpty onePoint.OrdTriangle :=
  ⟨fun t => isEmptyElim t.edge0⟩

instance : IsEmpty onePoint.OrdTetrahedron :=
  ⟨fun σ => isEmptyElim σ.face0⟩

/-- The edge. -/
def theEdge : oneEdge.OrdEdge :=
  ⟨(0, 1), by decide, Finset.insert_nonempty _ _⟩

instance : Unique oneEdge.OrdEdge where
  default := theEdge
  uniq e := by
    have key : ∀ a b : Fin 2, a < b → (a, b) = (0, 1) := by decide
    exact Subtype.ext (key _ _ e.2.1)

instance : IsEmpty oneEdge.OrdTriangle :=
  ⟨fun t => by
    have key : ∀ a b c : Fin 2, a < b → ¬ b < c := by decide
    exact key _ _ _ t.2.1 t.2.2.1⟩

instance : IsEmpty oneEdge.OrdTetrahedron :=
  ⟨fun σ => isEmptyElim σ.face0⟩

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {J : Type w'} {S : J → {X : C // IsSimpleObject k X}}

/-- The colouring of the edge by the object `j`, one of those in `I`. -/
def colourEdge (I : Finset J) (j : {j // j ∈ I}) : Colouring k S oneEdge fun _ => I :=
  ⟨fun _ => j, fun t => isEmptyElim t⟩

/-- Every colouring of the edge is given by an object. -/
theorem eq_colourEdge {I : Finset J} (c : Colouring k S oneEdge fun _ => I) :
    c = colourEdge I (c.1 theEdge) :=
  Sigma.ext (funext fun e => by rw [Subsingleton.elim e theEdge]; rfl)
    (Function.hfunext rfl fun t => isEmptyElim t)

/-- The colouring of the complex without vertices. -/
def colourNothing (I : Finset J) : Colouring k S noVertices fun _ => I :=
  ⟨fun e => isEmptyElim e, fun t => isEmptyElim t⟩

/-- A complex without edges has one colouring. -/
theorem eq_of_isEmpty {V : Type} [LinearOrder V] [Fintype V] {K : PreAbstractSimplicialComplex V}
    [IsEmpty K.OrdEdge] [IsEmpty K.OrdTriangle] {A : K.OrdEdge → Finset J}
    (c d : Colouring k S K A) : c = d :=
  Sigma.ext (funext fun e => isEmptyElim e) (Function.hfunext rfl fun t => isEmptyElim t)

end FurtherTheory

end
