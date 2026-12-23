import Canon.DefectTQFT.Orbifold.Sum
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Theories computed by matrices

The Turaev–Viro theory has its spaces in the functions on the colourings of triangulated surfaces
and its maps as state sums.  Here the colourings and the state sums are replaced by any finite
sets and matrices, so that a theory can be read in other coordinates.

## Main definitions

* `FurtherTheory.Coordinates`: finite sets for the triangulated surfaces and matrices for the
  triangulated bordisms.
* `FurtherTheory.Coordinates.Computes`: the theory has these matrices.
* `FurtherTheory.Coordinates.Change`: a change of coordinates.
* `FurtherTheory.Coordinates.Change.ofEquiv`: the change by a renaming.

## Main statements

* `FurtherTheory.Coordinates.Computes.change`: a theory can be computed in other coordinates.
* `FurtherTheory.Coordinates.Computes.matrix_mul_self`: the matrices of cylinders are projections.
* `FurtherTheory.Coordinates.Computes.rank_matrix`: they have the dimensions of the spaces as ranks.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DefectTQFT
open scoped Matrix

universe u

noncomputable section

namespace FurtherTheory

/-- Coordinates for three-dimensional theories: a finite set for every triangulated surface, a
matrix for every triangulated bordism, and for a disjoint union the elements made of two. -/
structure Coordinates (k : Type u) where
  /-- The finite set of a triangulated surface. -/
  Index : ∀ {X : BordismB.ClosedOrientedManifold 2}, OrderedTriangulation X → Type
  fintype : ∀ {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X),
    Fintype (Index τ)
  /-- The matrix of a triangulated bordism. -/
  matrix : ∀ {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y},
    BordismTriangulation W τ₁ τ₂ → Matrix (Index τ₂) (Index τ₁) k
  /-- An element for a disjoint union is made of one for each part. -/
  IsSum : ∀ {X Y : BordismB.ClosedOrientedManifold 2} {τ₁ : OrderedTriangulation X}
    {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation (X ⊗ Y)},
    (Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices) →
    (Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices) →
    Index τ₁ → Index τ₂ → Index τ → Prop

namespace Coordinates

instance instFintypeIndex {k : Type u} (D : Coordinates.{u} k)
    {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X) : Fintype (D.Index τ) :=
  D.fintype τ

variable {k : Type u} [Field k]

/-- The theory `T` is computed by the matrices of the coordinates `D`: the space of a surface is
embedded in the functions on the sets of its triangulations, as the image of the matrices of the
cylinders, the maps are the matrices, the unit is the function `1`, and the product on a disjoint
union is the product of functions. -/
def Computes (D : Coordinates.{u} k) (T : BordismB.TQFT 2 (ModuleCat.{u} k)) : Prop :=
  letI := T.laxBraided
  ∃ ι : ∀ {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X),
      T.obj X →ₗ[k] (D.Index τ → k),
    (∀ (X : BordismB.ClosedOrientedManifold 2) (τ : OrderedTriangulation X),
      Function.Injective (ι τ)) ∧
    (∀ (X : BordismB.ClosedOrientedManifold 2) (τ : OrderedTriangulation X) (W : BordismB X X)
      (t : BordismTriangulation W τ τ), BordismB.Hom.mk W = 𝟙 X →
        LinearMap.range (ι τ) = LinearMap.range (Matrix.mulVecLin (D.matrix t))) ∧
    (∀ (X Y : BordismB.ClosedOrientedManifold 2) (W : BordismB X Y)
      (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y)
      (t : BordismTriangulation W τ₁ τ₂) (y : T.obj X),
        ι τ₂ ((T.map (BordismB.Hom.mk W)).hom y) = D.matrix t *ᵥ ι τ₁ y) ∧
    (∀ (τ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold 2))) (c : D.Index τ),
      ι τ ((ε T.toFunctor).hom 1) c = 1) ∧
    ∀ (X Y : BordismB.ClosedOrientedManifold 2) (τ₁ : OrderedTriangulation X)
      (τ₂ : OrderedTriangulation Y) (τ : OrderedTriangulation (X ⊗ Y))
      (f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices)
      (f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices),
      τ.IsSum τ₁ τ₂ f₁ f₂ → ∀ a b c, D.IsSum f₁ f₂ a b c → ∀ (y : T.obj X) (z : T.obj Y),
        ι τ ((μ T.toFunctor X Y).hom (y ⊗ₜ z)) c = ι τ₁ y a * ι τ₂ z b

/-- A change of coordinates: it is compatible with the matrices, the unit and the products. -/
structure Change (D : Coordinates.{u} k) (D' : Coordinates.{u} k) where
  /-- The coordinates in the new system. -/
  toEquiv : ∀ {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X),
    (D.Index τ → k) ≃ₗ[k] (D'.Index τ → k)
  matrix_mulVec : ∀ {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)
    (F : D.Index τ₁ → k), D'.matrix t *ᵥ toEquiv τ₁ F = toEquiv τ₂ (D.matrix t *ᵥ F)
  one : ∀ (τ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold 2))) (c : D'.Index τ),
    toEquiv τ (fun _ => 1) c = 1
  mul : ∀ {X Y : BordismB.ClosedOrientedManifold 2} {τ₁ : OrderedTriangulation X}
    {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation (X ⊗ Y)}
    {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
    {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices},
    τ.IsSum τ₁ τ₂ f₁ f₂ → ∀ (F₁ : D.Index τ₁ → k) (F₂ : D.Index τ₂ → k) (F : D.Index τ → k),
    (∀ a b c, D.IsSum f₁ f₂ a b c → F c = F₁ a * F₂ b) →
    ∀ a b c, D'.IsSum f₁ f₂ a b c → toEquiv τ F c = toEquiv τ₁ F₁ a * toEquiv τ₂ F₂ b

/-- A renaming of the elements of the finite sets. -/
def Change.ofEquiv {D D' : Coordinates.{u} k}
    (e : ∀ {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X),
      D'.Index τ ≃ D.Index τ)
    (hmatrix : ∀ {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
      {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)
      (c₂ : D'.Index τ₂) (c₁ : D'.Index τ₁), D'.matrix t c₂ c₁ = D.matrix t (e τ₂ c₂) (e τ₁ c₁))
    (hsum : ∀ {X Y : BordismB.ClosedOrientedManifold 2} {τ₁ : OrderedTriangulation X}
      {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation (X ⊗ Y)}
      {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
      {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices},
      τ.IsSum τ₁ τ₂ f₁ f₂ → ∀ a b c, D'.IsSum f₁ f₂ a b c →
        D.IsSum f₁ f₂ (e τ₁ a) (e τ₂ b) (e τ c)) : Change D D' where
  toEquiv τ := LinearEquiv.funCongrLeft k k (e τ)
  matrix_mulVec t _ := funext fun c₂ =>
    Fintype.sum_equiv (e _) _ _ fun c₁ => congrArg (· * _) (hmatrix t c₂ c₁)
  one _ _ := rfl
  mul h _ _ _ hF a b c hc := hF _ _ _ (hsum h a b c hc)

/-- **Change of coordinates.**  A theory computed in one system is computed in the other. -/
theorem Computes.change {D D' : Coordinates.{u} k} {T : BordismB.TQFT 2 (ModuleCat.{u} k)}
    (h : D.Computes T) (e : Change D D') : D'.Computes T := by
  obtain ⟨ι, hinj, hrange, hmap, hunit, hmul⟩ := h
  refine ⟨fun τ => (e.toEquiv τ).toLinearMap ∘ₗ ι τ,
    fun X τ => (e.toEquiv τ).injective.comp (hinj X τ),
    fun X τ W t ht => ?_, fun X Y W τ₁ τ₂ t y => ?_, fun τ c => ?_,
    fun X Y τ₁ τ₂ τ f₁ f₂ hτ a b c habc y z => ?_⟩
  · rw [LinearMap.range_comp, hrange X τ W t ht, ← LinearMap.range_comp]
    have hcomm : (e.toEquiv τ).toLinearMap ∘ₗ Matrix.mulVecLin (D.matrix t) =
        Matrix.mulVecLin (D'.matrix t) ∘ₗ (e.toEquiv τ).toLinearMap :=
      LinearMap.ext fun F => (e.matrix_mulVec t F).symm
    rw [hcomm, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  · exact (congrArg (e.toEquiv τ₂) (hmap X Y W τ₁ τ₂ t y)).trans (e.matrix_mulVec t _).symm
  · have h1 : ι τ ((ε T.toFunctor).hom 1) = fun _ => 1 := funext fun c => hunit τ c
    exact (congrArg (fun F => e.toEquiv τ F c) h1).trans (e.one τ c)
  · exact e.mul hτ _ _ _ (fun a b c h => hmul X Y τ₁ τ₂ τ f₁ f₂ hτ a b c h y z) a b c habc

/-- **Cylinders.**  The matrix of a triangulated cylinder is a projection. -/
theorem Computes.matrix_mul_self {D : Coordinates.{u} k} {T : BordismB.TQFT 2 (ModuleCat.{u} k)}
    (h : D.Computes T) {X : BordismB.ClosedOrientedManifold 2} {τ : OrderedTriangulation X}
    {W : BordismB X X} (t : BordismTriangulation W τ τ) (hW : BordismB.Hom.mk W = 𝟙 X) :
    D.matrix t * D.matrix t = D.matrix t := by
  classical
  obtain ⟨ι, -, hrange, hmap, -⟩ := h
  refine Matrix.mulVec_injective (funext fun v => ?_)
  obtain ⟨y, hy⟩ := (hrange X τ W t hW).ge ⟨v, rfl⟩
  have h := hmap X X W τ τ t y
  rw [hW, T.map_id] at h
  rw [← Matrix.mulVec_mulVec]
  exact (congrArg _ hy.symm).trans (h.symm.trans hy)

/-- The matrix of a triangulated cylinder has the dimension of the space of the surface as rank. -/
theorem Computes.rank_matrix {D : Coordinates.{u} k} {T : BordismB.TQFT 2 (ModuleCat.{u} k)}
    (h : D.Computes T) {X : BordismB.ClosedOrientedManifold 2} {τ : OrderedTriangulation X}
    {W : BordismB X X} (t : BordismTriangulation W τ τ) (hW : BordismB.Hom.mk W = 𝟙 X) :
    (D.matrix t).rank = Module.finrank k (T.obj X) := by
  obtain ⟨ι, hinj, hrange, -⟩ := h
  rw [← LinearMap.finrank_range_of_inj (hinj X τ), hrange X τ W t hW]
  rfl

end Coordinates

end FurtherTheory

end
