/-
The entries of a stage of the prism, written on the triangulation alone.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.LocalSymbol
import Canon.Lemmas.LatticeConjectures.CraneYetter.RelativeStateSum
import Canon.Lemmas.Triangulation.OrdSimplex

/-!
# The entries of a stage of the prism

The stage of a vertex `v` takes a state `β` below, where `v` is at the bottom, to a state `γ`
above, where `v` is at the top. The slab between has one new triangle over each edge at `v` and
one new tetrahedron over each triangle at `v`. So its entry is a sum over the labels of the edges
at `v` and the indices at the triangles at `v` of a product of symbols, one for each tetrahedron
at `v`, whose form depends on the place of `v` among the vertices of the tetrahedron.

## Main definitions

* `LatticeConjectures.AgreeOff`: two states that differ at a vertex alone.
* `LatticeConjectures.UprightIndices`: the indices over the triangles at a vertex.
* `LatticeConjectures.stageEntry`: the entry of a stage.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex TriangulationB
  CraneYetter

universe w v u

namespace LatticeConjectures

/-- An index, read at equal labels. -/
def castIndex {I : Type*} {ι : I → I → I → I → Type*} {a b c d a' b' c' d' : I} (ha : a = a')
    (hb : b = b') (hc : c = c') (hd : d = d') (x : ι a b c d) : ι a' b' c' d' :=
  cast (by rw [ha, hb, hc, hd]) x

/-- A cast index is the same index. -/
theorem sigma_castIndex {I : Type*} {ι : I → I → I → I → Type*} {a b c d a' b' c' d' : I}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (x : ι a b c d) :
    (⟨a', b', c', d', castIndex ha hb hc hd x⟩ : Σ a b c d, ι a b c d) = ⟨a, b, c, d, x⟩ := by
  subst ha hb hc hd
  rfl

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} (v : Fin T.numVertices)
  {I : Type*} {ι : I → I → I → I → Type*}

/-- The edges at a vertex. -/
abbrev EdgeAt : Type _ :=
  {e : T.complex.toPreAbstractSimplicialComplex.OrdEdge // e.1.1 = v ∨ e.1.2 = v}

/-- The triangles at a vertex. -/
abbrev TriangleAt : Type _ :=
  {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle //
    t.1.1 = v ∨ t.1.2.1 = v ∨ t.1.2.2 = v}

/-- Two states with the same labels and indices at the simplices without the vertex `v`. -/
structure AgreeOff (γ β : CraneYetter.State T ι) : Prop where
  /-- The labels agree on the triangles without `v`. -/
  label : ∀ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
    t.1.1 ≠ v → t.1.2.1 ≠ v → t.1.2.2 ≠ v → γ.1 t = β.1 t
  /-- The indices agree on the tetrahedra without `v`. -/
  index : ∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
    τ.1.1 ≠ v → τ.1.2.1 ≠ v → τ.1.2.2.1 ≠ v → τ.1.2.2.2 ≠ v →
      ComplexState.index γ τ = ComplexState.index β τ

/-- The indices of the new tetrahedra over the triangles at `v`, by the place of `v` in the
triangle, given the labels `j` of the new triangles over the edges at `v`. -/
abbrev UprightIndices (γ β : CraneYetter.State T ι) (j : EdgeAt v → I) : Type _ :=
  (∀ t : {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.1 = v},
      ι (j ⟨t.1.edge2, Or.inl t.2⟩) (β.1 t.1) (j ⟨t.1.edge1, Or.inl t.2⟩) (γ.1 t.1)) ×
    (∀ t : {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.2.1 = v},
      ι (j ⟨t.1.edge2, Or.inr t.2⟩) (γ.1 t.1) (β.1 t.1) (j ⟨t.1.edge0, Or.inl t.2⟩)) ×
    (∀ t : {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.2.2 = v},
      ι (β.1 t.1) (j ⟨t.1.edge1, Or.inr t.2⟩) (γ.1 t.1) (j ⟨t.1.edge0, Or.inr t.2⟩))

section Symbols

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  (θ : 𝟭 C ≅ 𝟭 C) (S : I → C)
  (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
  (o : T.Orientation 3) {v} {γ β : CraneYetter.State T ι} {j : EdgeAt v → I}

/-- The symbol over a tetrahedron whose lowest vertex is `v`. -/
noncomputable def firstStageSymbol (h : AgreeOff v γ β) (w : UprightIndices v γ β j)
    (σ : {σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.1 = v}) : k :=
  simplexSymbol k θ S B (o.sign (T.ordTetrahedronEquiv σ.1) = 1)
    (w.1 ⟨σ.1.face3, σ.2⟩) (w.1 ⟨σ.1.face1, σ.2⟩) (γ.2 σ.1) (w.1 ⟨σ.1.face2, σ.2⟩)
    (castIndex rfl rfl rfl
      (h.label σ.1.face0 (σ.2.symm.trans_lt σ.1.2.1).ne'
        (σ.2.symm.trans_lt (σ.1.2.1.trans σ.1.2.2.1)).ne'
        (σ.2.symm.trans_lt (σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1))).ne').symm (β.2 σ.1))

/-- The symbol over a tetrahedron whose second vertex is `v`. -/
noncomputable def secondStageSymbol (h : AgreeOff v γ β) (w : UprightIndices v γ β j)
    (σ : {σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.1 = v}) : k :=
  simplexSymbol k θ S B (-o.sign (T.ordTetrahedronEquiv σ.1) = 1)
    (w.2.1 ⟨σ.1.face3, σ.2⟩)
    (castIndex rfl
      (h.label σ.1.face1 (σ.1.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.1).ne'
        (σ.2.symm.trans_lt (σ.1.2.2.1.trans σ.1.2.2.2.1)).ne').symm rfl rfl (β.2 σ.1))
    (w.1 ⟨σ.1.face0, σ.2⟩) (w.2.1 ⟨σ.1.face2, σ.2⟩) (γ.2 σ.1)

/-- The symbol over a tetrahedron whose third vertex is `v`. -/
noncomputable def thirdStageSymbol (h : AgreeOff v γ β) (w : UprightIndices v γ β j)
    (σ : {σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.1 = v}) : k :=
  simplexSymbol k θ S B (o.sign (T.ordTetrahedronEquiv σ.1) = 1)
    (w.2.2 ⟨σ.1.face3, σ.2⟩) (γ.2 σ.1) (w.2.1 ⟨σ.1.face0, σ.2⟩)
    (castIndex rfl rfl
      (h.label σ.1.face2 ((σ.1.2.1.trans σ.1.2.2.1).trans_eq σ.2).ne
        (σ.1.2.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.2.1).ne').symm rfl (β.2 σ.1))
    (w.2.1 ⟨σ.1.face1, σ.2⟩)

/-- The symbol over a tetrahedron whose highest vertex is `v`. -/
noncomputable def fourthStageSymbol (h : AgreeOff v γ β) (w : UprightIndices v γ β j)
    (σ : {σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.2 = v}) : k :=
  simplexSymbol k θ S B (-o.sign (T.ordTetrahedronEquiv σ.1) = 1)
    (castIndex
      (h.label σ.1.face3 ((σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1)).trans_eq σ.2).ne
        ((σ.1.2.2.1.trans σ.1.2.2.2.1).trans_eq σ.2).ne
        (σ.1.2.2.2.1.trans_eq σ.2).ne).symm rfl rfl rfl (β.2 σ.1))
    (w.2.2 ⟨σ.1.face2, σ.2⟩) (w.2.2 ⟨σ.1.face0, σ.2⟩) (γ.2 σ.1) (w.2.2 ⟨σ.1.face1, σ.2⟩)

/-- The product of the symbols over the tetrahedra at `v`. -/
noncomputable def stageSymbols (h : AgreeOff v γ β) (w : UprightIndices v γ β j) : k :=
  (∏ᶠ σ, firstStageSymbol k θ S B o h w σ) * (∏ᶠ σ, secondStageSymbol k θ S B o h w σ) *
    (∏ᶠ σ, thirdStageSymbol k θ S B o h w σ) * ∏ᶠ σ, fourthStageSymbol k θ S B o h w σ

open Classical in
/-- The entry of the stage of `v` at the states `γ` (`v` on top) and `β` (`v` at the bottom),
without its power of `D`. -/
noncomputable def stageEntry (v : Fin T.numVertices) (γ β : CraneYetter.State T ι) : k :=
  if h : AgreeOff v γ β then
    (∏ᶠ t : TriangleAt v, ribbonScalarDim k θ (S (β.1 t.1))) *
      ∑ᶠ j : EdgeAt v → I, (∏ᶠ e, ribbonScalarDim k θ (S (j e))) *
        ∑ᶠ w : UprightIndices v γ β j, stageSymbols k θ S B o h w
  else 0

end Symbols

end LatticeConjectures
