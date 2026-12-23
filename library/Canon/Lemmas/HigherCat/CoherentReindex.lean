import Canon.HigherCat.MonoidalFun

/-!
# Reindexing of homotopy coherent natural transformations

A functor `Φ : D' ⥤ D` turns a homotopy coherent natural transformation of diagrams on `D` into
one of the restricted diagrams on `D'`: the map at a chain of `D'` is the map at its image.
Together with precomposition and postcomposition this gives the maps between the n-uple
simplicial spaces `HigherCat.coherentHom` along a functor of the shapes.

## Main definitions

* `HigherCat.coherentNat.reindex Φ`: restriction along `Φ`.
* `HigherCat.coherentHom.map Φ h α β`: the map of the n-uple simplicial spaces of coherent
  transformations induced by a functor of shapes and two natural transformations.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D D' D'' : Type} [SmallCategory D] [SmallCategory D'] [SmallCategory D'']

/-- The family on the restricted diagrams: its map at a chain of `D'` is the map of the given
family at the image of the chain. -/
def CoherentFamily.reindex (Φ : D' ⥤ D) {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    (φ : CoherentFamily F G K) : CoherentFamily (Φ ⋙ F) (Φ ⋙ G) K :=
  fun n σ => φ n (σ ⋙ Φ)

/-- The restriction of a coherent family is coherent. -/
theorem CoherentFamily.IsCoherent.reindex (Φ : D' ⥤ D) {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    {φ : CoherentFamily F G K} (h : φ.IsCoherent) : (φ.reindex Φ).IsCoherent :=
  fun k n θ σ => h k n θ (σ ⋙ Φ)

/-- Restriction of homotopy coherent natural transformations along a functor of shapes. -/
def coherentNat.reindex (Φ : D' ⥤ D) (F G : D ⥤ SSet.{u}) :
    coherentNat F G ⟶ coherentNat (Φ ⋙ F) (Φ ⋙ G) where
  app _ := ↾fun φ => ⟨φ.1.reindex Φ, φ.2.reindex Φ⟩
  naturality _ _ _ := rfl

/-- Restriction commutes with precomposition. -/
theorem coherentNat.precomp_reindex (Φ : D' ⥤ D) {F F' : D ⥤ SSet.{u}} (α : F' ⟶ F)
    (G : D ⥤ SSet.{u}) :
    coherentNat.precomp α G ≫ coherentNat.reindex Φ F' G =
      coherentNat.reindex Φ F G ≫ coherentNat.precomp (Functor.whiskerLeft Φ α) (Φ ⋙ G) :=
  rfl

/-- Restriction commutes with postcomposition. -/
theorem coherentNat.postcomp_reindex (Φ : D' ⥤ D) (F : D ⥤ SSet.{u}) {G G' : D ⥤ SSet.{u}}
    (β : G ⟶ G') :
    coherentNat.postcomp F β ≫ coherentNat.reindex Φ F G' =
      coherentNat.reindex Φ F G ≫ coherentNat.postcomp (Φ ⋙ F) (Functor.whiskerLeft Φ β) :=
  rfl

/-- Restriction along a composite is the composite of the restrictions. -/
theorem coherentNat.reindex_reindex (Φ : D' ⥤ D) (Ψ : D'' ⥤ D') (F G : D ⥤ SSet.{u}) :
    coherentNat.reindex Φ F G ≫ coherentNat.reindex Ψ (Φ ⋙ F) (Φ ⋙ G) =
      coherentNat.reindex (Ψ ⋙ Φ) F G :=
  rfl

variable {n : ℕ}

/-- The map induced on the n-uple simplicial spaces of coherent transformations by a functor
`Φ : D' ⥤ D` over the multi-indices and natural transformations `α` into the restricted source
and `β` out of the restricted target: a transformation is restricted along `Φ`, then composed
with `α` and `β`. -/
def coherentHom.map {P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ}
    {P' : D' ⥤ (Fin n → SimplexCategory)ᵒᵖ} {F G : D ⥤ SSet.{u}} {F' G' : D' ⥤ SSet.{u}}
    (Φ : D' ⥤ D) (h : Φ ⋙ P = P') (α : F' ⟶ Φ ⋙ F) (β : Φ ⋙ G ⟶ G') :
    coherentHom P F G ⟶ coherentHom P' F' G' where
  app k := coherentNat.reindex Φ _ _ ≫
    coherentNat.precomp
      (α ⊗ₘ Functor.whiskerRight (eqToHom h.symm) ((NUpleSimplicialSpace.cell.{u} n).obj k.unop) :
        F' ⊗ (P' ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k.unop) ⟶
          Φ ⋙ (F ⊗ (P ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k.unop))) _ ≫
    coherentNat.postcomp _ β
  naturality k k' f := by
    subst h
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
    funext m σ
    ext q ⟨⟨x, c⟩, t⟩
    obtain ⟨⟨g⟩⟩ := c
    rfl

end HigherCat
