/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Relative.Collar

/-!
# A filling between the collars of its bases

The collars of the two marks of a filling are attached to it along the bases.  The bottom of the
resulting cone cylinder is the disjoint union of the two marks; the labels and the states there
are frozen, with the dimensions of the labels at the outgoing side, and every other edge carries
the labels of its degree.

* `HQFT.StateSum.baseUnion`: the disjoint union of the complexes of two marks.
* `HQFT.StateSum.Filling.baseMap`, `HQFT.StateSum.Filling.collaredComplex`: its place in a
  filling and the filling between the collars.
* `HQFT.StateSum.collaredEdgeWeight`, `HQFT.StateSum.collaredTriangleWeight`: the weights on a
  cone cylinder over the union, for colourings of the two bottoms and given degrees.
* `PreAbstractSimplicialComplex.CollarVertex.project`: a vertex of the top for every vertex of
  a cone cylinder.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace PreAbstractSimplicialComplex.CollarVertex

/-- The vertex of the top that stands for a vertex of a cone cylinder under a map `ι` of the
bottom to the top: the vertex, its image, or the image of the least vertex of the simplex of a
centre. -/
def project {U V : Type*} [LinearOrder U] (ι : U → V) : CollarVertex U V → V
  | top v => v
  | bottom u => ι u
  | centre σ => ι (σ.1.min' σ.2)

end PreAbstractSimplicialComplex.CollarVertex

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}

section Bases

variable {M₀ M₁ : XManifold.{u} X x 2} (m₀ : Mark x M₀) (m₁ : Mark x M₁)

/-- The vertices of two marks, those of the first one first. -/
abbrev BaseVertex : Type :=
  Fin m₀.T.numVertices ⊕ₗ Fin m₁.T.numVertices

/-- The disjoint union of the complexes of two marks. -/
def baseUnion : PreAbstractSimplicialComplex (BaseVertex m₀ m₁) :=
  m₀.T.complex.toPreAbstractSimplicialComplex.map (fun u => toLex (Sum.inl u)) ⊔
    m₁.T.complex.toPreAbstractSimplicialComplex.map (fun u => toLex (Sum.inr u))

variable (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ) {Λ : Type*}

open Classical in
/-- The weights of the labels at the pair `(a, b)` of vertices of a cone cylinder over two marks
if it has the degree `g`: at the bottom the label of the colouring, with weight one over the
first mark and the dimension over the second; elsewhere the labels of degree `g`, with their
dimensions. -/
def collaredEdgeWeight (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R)
    (a b : CollarVertex (BaseVertex m₀ m₁) Λ) (g : G) : R.Label → k :=
  Function.extend
    (fun e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
      ((CollarVertex.bottom (toLex (Sum.inl e.1.1)), CollarVertex.bottom (toLex (Sum.inl e.1.2))) :
        CollarVertex (BaseVertex m₀ m₁) Λ × CollarVertex (BaseVertex m₀ m₁) Λ))
    (fun e j => if j = m₀.label φ R c₀.1 e then 1 else 0)
    (Function.extend
      (fun e : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
        ((CollarVertex.bottom (toLex (Sum.inr e.1.1)),
            CollarVertex.bottom (toLex (Sum.inr e.1.2))) :
          CollarVertex (BaseVertex m₀ m₁) Λ × CollarVertex (BaseVertex m₀ m₁) Λ))
      (fun e j => if j = m₁.label φ R c₁.1 e then R.weight j else 0)
      (fun _ j => if j.1 = g then R.weight j else 0)) (a, b)

open Classical in
/-- The weights of the states at a triple of vertices of a cone cylinder over two marks: at the
bottom the state of the colouring, elsewhere one. -/
def collaredTriangleWeight (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R)
    (a b c : CollarVertex (BaseVertex m₀ m₁) Λ) : ℕ → k :=
  Function.extend
    (fun t : m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
      ((CollarVertex.bottom (toLex (Sum.inl t.1.1)),
          CollarVertex.bottom (toLex (Sum.inl t.1.2.1)),
          CollarVertex.bottom (toLex (Sum.inl t.1.2.2))) :
        CollarVertex (BaseVertex m₀ m₁) Λ × CollarVertex (BaseVertex m₀ m₁) Λ ×
          CollarVertex (BaseVertex m₀ m₁) Λ))
    (fun t i => if i = (c₀.2 t : ℕ) then 1 else 0)
    (Function.extend
      (fun t : m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
        ((CollarVertex.bottom (toLex (Sum.inr t.1.1)),
            CollarVertex.bottom (toLex (Sum.inr t.1.2.1)),
            CollarVertex.bottom (toLex (Sum.inr t.1.2.2))) :
          CollarVertex (BaseVertex m₀ m₁) Λ × CollarVertex (BaseVertex m₀ m₁) Λ ×
            CollarVertex (BaseVertex m₀ m₁) Λ))
      (fun t i => if i = (c₁.2 t : ℕ) then 1 else 0)
      (fun _ _ => 1)) (a, b, c)

end Bases

namespace Filling

variable {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  (F : Filling W m₀ m₁)

/-- The vertices of the marks in a filling. -/
def baseMap (u : BaseVertex m₀ m₁) : Fin F.T.numVertices :=
  Sum.elim F.ι₀ F.ι₁ (ofLex u)

@[simp] theorem baseMap_inl (u : Fin m₀.T.numVertices) :
    F.baseMap (toLex (Sum.inl u)) = F.ι₀ u :=
  rfl

@[simp] theorem baseMap_inr (u : Fin m₁.T.numVertices) :
    F.baseMap (toLex (Sum.inr u)) = F.ι₁ u :=
  rfl

/-- The complex of a filling between the collars of its bases. -/
def collaredComplex :
    PreAbstractSimplicialComplex (CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices)) :=
  collared (baseUnion m₀ m₁) F.T.complex.toPreAbstractSimplicialComplex singleton F.baseMap

end Filling

end HQFT.StateSum

end
