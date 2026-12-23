/-
Graph HQFTs.
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Refinement

/-!
# Graph HQFTs

A graph HQFT is a homotopy quantum field theory for surfaces with coloured marked points and
cobordisms that contain coloured `G`-graphs.

## Main definitions

* `FurtherTheorems.GraphHQFT`: graph HQFTs over a crossed category.
* `FurtherTheorems.GraphHQFT.value`: the number of a coloured graph in a closed manifold.
* `FurtherTheorems.GraphHQFT.Iso`: isomorphisms of graph HQFTs.
* `FurtherTheorems.GraphHQFT.Extends`: a graph HQFT extends an HQFT.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- A **graph HQFT** over the crossed category `S`: a symmetric monoidal functor from the category
of coloured surfaces and coloured cobordisms to vector spaces.

It has a vector space for every coloured surface and a linear map for every coloured cobordism.  A
cylinder gives the identity, a composite cobordism the composite map, and two cobordisms that are
related by isomorphism, stabilisation and conjugation give the same map.  The space of a disjoint
union is identified with the tensor product, and that of the empty surface with the field.  These
identifications are compatible with cobordisms, with the symmetry, with the associativity and with
the unit of disjoint unions and tensor products. -/
structure _root_.FurtherTheorems.GraphHQFT (S : BraidedGCrossed k G C)
    (φ : FundamentalGroup.Concat X x ≃* G) where
  /-- The space of a coloured surface. -/
  space : LabelledSurface S φ → ModuleCat.{w} k
  /-- The linear map of a coloured cobordism. -/
  τ {M N : LabelledSurface S φ} : GraphCobordism M N → (space M →ₗ[k] space N)
  τ_cylinder {M : LabelledSurface S φ} (W : GraphCobordism M M) : W.IsCylinder → τ W = .id
  τ_composite {M N L : LabelledSurface S φ} {W₀ : GraphCobordism M N} {W₁ : GraphCobordism N L}
    {W : GraphCobordism M L} : W₀.IsComposite W₁ W → τ W = τ W₁ ∘ₗ τ W₀
  τ_refinement {M N : LabelledSurface S φ} {W W' : GraphCobordism M N} : W.IsRefinement W' →
    τ W' = τ W
  /-- The identification of the space of a disjoint union with the tensor product. -/
  tensorIso {M N L : LabelledSurface S φ} : M.DisjointUnion N L →
    (space L ≃ₗ[k] space M ⊗[k] space N)
  τ_union {M N L M' N' L' : LabelledSurface S φ} {W₀ : GraphCobordism M M'}
    {W₁ : GraphCobordism N N'} {W : GraphCobordism L L'} (D : M.DisjointUnion N L)
    (D' : M'.DisjointUnion N' L') : W₀.IsUnion W₁ W D D' →
      ∀ y, tensorIso D' (τ W y) = TensorProduct.map (τ W₀) (τ W₁) (tensorIso D y)
  tensorIso_swap {M N L : LabelledSurface S φ} (D : M.DisjointUnion N L)
    (D' : N.DisjointUnion M L) : D'.i = D.j → D'.j = D.i →
      ∀ y, tensorIso D' y = TensorProduct.comm k _ _ (tensorIso D y)
  tensorIso_assoc {M N L MN NL MNL : LabelledSurface S φ} (D₁ : M.DisjointUnion N MN)
    (D₂ : MN.DisjointUnion L MNL) (E₁ : N.DisjointUnion L NL) (E₂ : M.DisjointUnion NL MNL) :
    D₂.i ∘ D₁.i = E₂.i → D₂.i ∘ D₁.j = E₂.j ∘ E₁.i → D₂.j = E₂.j ∘ E₁.j → ∀ y,
      TensorProduct.assoc k _ _ _
          (TensorProduct.map (tensorIso D₁).toLinearMap .id (tensorIso D₂ y)) =
        TensorProduct.map .id (tensorIso E₁).toLinearMap (tensorIso E₂ y)
  /-- The identification of the space of the empty surface with the field. -/
  unitIso (M : LabelledSurface S φ) : IsEmpty M.M → (space M ≃ₗ[k] k)
  tensorIso_unit {M N : LabelledSurface S φ} (D : M.DisjointUnion N M) (hN : IsEmpty N.M) :
    D.i = id → ∀ y, TensorProduct.rid k _
      (TensorProduct.map .id (unitIso N hN).toLinearMap (tensorIso D y)) = y

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The number `Z(M, Ω)` that a graph HQFT `Z` gives for a coloured graph `Ω` in a closed manifold
`M`, a coloured cobordism from the empty surface to itself. -/
def value (Z : FurtherTheorems.GraphHQFT S φ) {M N : LabelledSurface S φ} (hM : IsEmpty M.M)
    (hN : IsEmpty N.M) (W : GraphCobordism M N) : k :=
  Z.unitIso N hN (Z.τ W ((Z.unitIso M hM).symm 1))

/-- An **isomorphism** of graph HQFTs: a linear isomorphism of the spaces of every coloured surface,
compatible with the maps of the coloured cobordisms, with disjoint unions and with the empty
surface. -/
structure Iso (Z Z' : FurtherTheorems.GraphHQFT S φ) where
  /-- The isomorphism of the spaces of a coloured surface. -/
  app : ∀ M, Z.space M ≃ₗ[k] Z'.space M
  app_τ : ∀ {M N} (W : GraphCobordism M N) y, app N (Z.τ W y) = Z'.τ W (app M y)
  app_tensor : ∀ {M N L} (D : M.DisjointUnion N L) y,
    Z'.tensorIso D (app L y) = TensorProduct.congr (app M) (app N) (Z.tensorIso D y)
  app_unit : ∀ M hM y, Z'.unitIso M hM (app M y) = Z.unitIso M hM y

section OfX

variable (S φ) in
/-- An X-surface as a coloured surface without marked points. -/
def LabelledSurface.ofXManifold (M : XManifold.{0} X x 2) : LabelledSurface S φ where
  toPointedClosedManifold := M.toPointedClosedManifold
  marks := 0
  sign a := a.elim0
  tile a := a.elim0
  isTile a := a.elim0
  tile_disjoint a := a.elim0
  mark_notMem a := a.elim0
  charMap := ⟨M.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩,
    fun p hp => M.charMap_basepoint p hp⟩
  track a := a.elim0
  colour a := a.elim0
  colour_mem a := a.elim0

/-- A disjoint union of X-surfaces is one of coloured surfaces. -/
def LabelledSurface.DisjointUnion.ofXManifold {M N L : XManifold.{0} X x 2}
    (D : M.DisjointUnion N L) : (LabelledSurface.ofXManifold S φ M).DisjointUnion
      (.ofXManifold S φ N) (.ofXManifold S φ L) where
  i := D.i
  j := D.j
  isLocalDiffeomorph_i := D.isLocalDiffeomorph_i
  isLocalDiffeomorph_j := D.isLocalDiffeomorph_j
  injective_i := D.injective_i
  injective_j := D.injective_j
  isPreserving_i := D.isPreserving_i
  isPreserving_j := D.isPreserving_j
  isCompl_range := D.isCompl_range
  basepoints := D.basepoints
  charMap_i _ := rfl
  charMap_j _ := rfl
  isPart_i := ⟨fun m _ => D.charMap_i m.1, fun b => b.elim0, fun a => a.elim0⟩
  isPart_j := ⟨fun m _ => D.charMap_j m.1, fun b => b.elim0, fun a => a.elim0⟩

/-- An X-cobordism as a coloured cobordism without graph, between X-surfaces that are identified
with its ends. -/
def GraphCobordism.ofXCobordism (W : XCobordism.{0} X x 2) {M N : XManifold.{0} X x 2}
    (e₀ : M.XHomeomorph W.xBase₀) (e₁ : N.XHomeomorph W.xBase₁) :
    GraphCobordism (LabelledSurface.ofXManifold S φ M) (LabelledSurface.ofXManifold S φ N) where
  toExactGraph := .ofXCobordism S φ W
  source :=
    { toIso := ⟨e₀.toDiffeomorph, e₀.isPreserving, e₀.image_basepoints, fun _ => rfl⟩
      tip := ⟨fun a => a.elim0, fun a => a.1.1.elim0, fun a => a.elim0, fun a => a.1.1.elim0⟩
      tip_snd a := a.elim0
      tile_eq a := a.elim0
      map_eq m _ := e₀.charMap_comp m.1
      colourIso {a} _ _ := a.elim0 }
  target :=
    { toIso := ⟨e₁.toDiffeomorph, e₁.isPreserving, e₁.image_basepoints, fun _ => rfl⟩
      tip := ⟨fun a => a.elim0, fun a => a.1.1.elim0, fun a => a.elim0, fun a => a.1.1.elim0⟩
      tip_snd a := a.elim0
      tile_eq a := a.elim0
      map_eq m _ := e₁.charMap_comp m.1
      colourIso {a} _ _ := a.elim0 }

end OfX

/-- The graph HQFT `Z` **extends** the HQFT `H`: on surfaces without marked points and cobordisms
without graph it is `H`. -/
def Extends (Z : FurtherTheorems.GraphHQFT S φ) (H : HQFT.{0} X x 2 k) : Prop :=
  ∃ f : ∀ M, H.space M ≃ₗ[k] Z.space (.ofXManifold S φ M),
    (∀ (W : XCobordism.{0} X x 2) {M N : XManifold.{0} X x 2} (e₀ : M.XHomeomorph W.xBase₀)
      (e₁ : N.XHomeomorph W.xBase₁) y,
      Z.τ (.ofXCobordism W e₀ e₁) (f M y) = f N ((H.act e₁).symm (H.τ W (H.act e₀ y)))) ∧
    (∀ {M N L : XManifold.{0} X x 2} (D : M.DisjointUnion N L) y,
      Z.tensorIso (.ofXManifold D) (f L y) = TensorProduct.congr (f M) (f N) (H.tensorIso D y)) ∧
    ∀ M hM y, Z.unitIso (.ofXManifold S φ M) hM (f M y) = H.unitIso M hM y

end FurtherTheorems.GraphHQFT
