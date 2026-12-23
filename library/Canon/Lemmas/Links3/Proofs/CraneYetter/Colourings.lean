import Canon.Bridge.Proofs.CraneYetter.StateSum
import Canon.Published2.CraneYetter.Weight
import Canon.Published3.CraneYetter.Colouring

/-!
# Colourings of the Crane–Yetter state sum and their weights

Proofs in the library form the state sum of Crane, Kauffman and Yetter of an ordered oriented
combinatorial 4-manifold with the colourings `Canon.StateSum.CSBColouring`, their weights
`Canon.StateSum.colouringWeight` and the splittings `Canon.StateSum.splitting` of basis vectors.
For the manifold of an oriented triangulation these are the official colourings, weights and
splittings.

## Main results

In the namespace `Published3.Links.CraneYetterColourings`:

* `splitting_eq`: the splittings of basis vectors of a complete family of simple objects agree.
* `colouringEquiv`: the colourings agree.
* `colouringWeight_eq_weight`: the weights agree.
-/

universe w v u i w'

open CategoryTheory MonoidalCategory CraneYetter CraneYetter.Bridge

namespace Published3.Links.CraneYetterColourings

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

section Colouring

variable {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (o : T.Orientation 4)
  {ι : Type i} (J : ι → C)

/-- The official colourings of a triangulation by the objects `J`, the vectors of a basis of a
space of morphisms being numbered from `0` to its dimension. -/
abbrev Colourings (k : Type w) [Field k] [Linear k C] (T : TriangulationB X) (J : ι → C) :
    Type _ :=
  CSBColouring T.complex.toPreAbstractSimplicialComplex ι
    fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c))

/-- **The colourings agree**: those of the complex of an oriented triangulation are those of its
combinatorial 4-manifold. -/
noncomputable def colouringEquiv : Colourings k T J ≃
    Canon.StateSum.CSBColouring k J (combinatorialFourManifold T hT o) :=
  Equiv.ofBijective _ (bijective_csbColouring hT o)

/-- The colourings give the same labels to the triangles. -/
theorem face_colouringEquiv (c : Colourings k T J) (σ) :
    (colouringEquiv hT o J c).face σ = c.face (triangleEquiv σ) := rfl

/-- The colourings give the same labels to the tetrahedra. -/
theorem tet_colouringEquiv (c : Colourings k T J) (τ) :
    (colouringEquiv hT o J c).tet τ = c.tet (tetrahedronEquiv τ) := rfl

end Colouring

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C] {ι : Type i} [Fintype ι]
  [DecidableEq ι] {J : ι → C} (hJ : Canon.IsCompleteSimpleFamily k J)
  (B : Canon.StateSum.VertexBases k J)

include hJ

/-- **The splittings agree** on the bases for a complete family of simple objects. -/
theorem splitting_eq {a b c : ι} (n : Fin (Module.finrank k (J a ⊗ J b ⟶ J c))) :
    Canon.StateSum.splitting k J B a b c n = splitting k (B a b c) n :=
  splitting_eq_splitting (by convert hJ) B n

variable {θ : 𝟭 C ≅ 𝟭 C} (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X)
  {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (o : T.Orientation 4)

include hθ in
/-- **The weights agree**: the weight of a colouring of an oriented triangulation is the weight of
the colouring of its combinatorial 4-manifold. -/
theorem colouringWeight_eq_weight [TensorCat.IsSemisimple C] (hr : TensorCat.IsRibbon θ)
    (c : Colourings k T J) :
    Canon.StateSum.colouringWeight B (colouringEquiv hT o J c) =
      Published2.CraneYetter.weight k θ J B o c := by
  classical
  have he : Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge =
      Fintype.card ((orderedComplex T).Simplex 1) := by
    rw [← Nat.card_congr edgeEquiv, Nat.card_eq_fintype_card]
  unfold Canon.StateSum.colouringWeight Published2.CraneYetter.weight
  rw [finsum_eq_sum_of_fintype, ← finprod_comp_equiv triangleEquiv, finprod_eq_prod_of_fintype,
    ← finprod_comp_equiv tetrahedronEquiv, finprod_eq_prod_of_fintype,
    finprod_fifteenJ_eq_prod_fourSimplexValue hθ hT o B hJ hr c, Canon.StateSum.card_simplex_zero,
    Fintype.card_fin, he]
  simp only [← qdim_eq_ribbonScalarDim hθ]
  rfl

end Published3.Links.CraneYetterColourings
