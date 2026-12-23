import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Grid

/-!
# Grids along a braided functor

A monoidal functor carries chains to chains.  A braided one does so monoidally for the pointwise
products, also for those of the reversed braidings, so it carries grids to grids and gives a map
of the grid diagrams, strictly natural in the multi-indices and faithful when the functor is.

## Main definitions

* `HigherFusion.Chain.map F`: chains along a monoidal functor.
* `HigherFusion.Grid.map F`: grids along a braided functor.
* `HigherFusion.gridDiagramMap F`: the map of the grid diagrams.
-/

universe v' u' v u

open CategoryTheory MonoidalCategory Simplicial Opposite Functor.LaxMonoidal
open Functor.Monoidal (εIso μIso)

noncomputable section

namespace HigherFusion

section Chains

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] {N : Type u'} [Category.{v'} N]
  [MonoidalCategory N] (F : M ⥤ N) [F.Monoidal] {n m : SimplexCategory}

namespace Chain

/-- Chains along a monoidal functor. -/
@[simps]
def map : Chain M n ⥤ Chain N n where
  obj X :=
    { obj := fun h => F.obj (X.obj h)
      unit := fun i => εIso F ≪≫ F.mapIso (X.unit i)
      mul := fun h h' => μIso F _ _ ≪≫ F.mapIso (X.mul h h')
      assoc := fun {i j k l} h h' h'' => by
        simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom,
          comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp, X.assoc, F.map_comp,
          F.map_comp, Functor.LaxMonoidal.associativity_assoc]
      left_unit := fun {i j} h => by
        simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom,
          Functor.Monoidal.εIso_hom, comp_whiskerRight, Category.assoc]
        rw [μ_natural_left_assoc, ← F.map_comp, X.left_unit, ← left_unitality]
      right_unit := fun {i j} h => by
        simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom,
          Functor.Monoidal.εIso_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [μ_natural_right_assoc, ← F.map_comp, X.right_unit, ← right_unitality] }
  map {X Y} f :=
    { app := fun h => F.map (f.app h)
      unit_app := fun i => by
        simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← F.map_comp, f.unit_app]
      mul_app := fun h h' => by
        simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Category.assoc,
          ← F.map_comp, f.mul_app]
        rw [F.map_comp, μ_natural_assoc] }

/-- A faithful functor is faithful on chains. -/
instance faithful_map [F.Faithful] : (map F : Chain M n ⥤ Chain N n).Faithful where
  map_injective h := hom_ext fun h' => F.map_injective (congrArg (fun k => Hom.app k h') h)

end Chain

end Chains

section Braided

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M] {N : Type u'}
  [Category.{v'} N] [MonoidalCategory N] [BraidedCategory N] (F : M ⥤ N) [F.Braided]

namespace Chain

/-- Chains along a braided functor are monoidal for the pointwise products. -/
instance monoidalMap {n : SimplexCategory} : (map F : Chain M n ⥤ Chain N n).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk (fun _ => εIso F)
        (fun i => by
          change 𝟙 (𝟙_ N) ≫ ε F = ε F ≫ F.map (𝟙 (𝟙_ M))
          rw [F.map_id, Category.id_comp, Category.comp_id])
        (fun h h' => by
          change (λ_ (𝟙_ N)).hom ≫ ε F =
            (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ M) (𝟙_ M) ≫ F.map (λ_ (𝟙_ M)).hom
          rw [MonoidalCategory.tensorHom_def', Category.assoc, ← left_unitality,
            leftUnitor_naturality])
      μIso := fun X Y => isoMk (fun h => μIso F (X.obj h) (Y.obj h))
        (fun i => by
          change ((λ_ (𝟙_ N)).inv ≫ ((ε F ≫ F.map (X.unit i).hom) ⊗ₘ
              (ε F ≫ F.map (Y.unit i).hom))) ≫ μ F _ _ =
            ε F ≫ F.map ((λ_ (𝟙_ M)).inv ≫ ((X.unit i).hom ⊗ₘ (Y.unit i).hom))
          rw [← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, μ_natural, F.map_comp]
          simp [MonoidalCategory.tensorHom_def' (ε F)])
        (fun {i j k} h h' => by
          change (tensorμ (F.obj (X.obj h)) (F.obj (Y.obj h)) (F.obj (X.obj h'))
              (F.obj (Y.obj h')) ≫ ((μ F _ _ ≫ F.map (X.mul h h').hom) ⊗ₘ
                (μ F _ _ ≫ F.map (Y.mul h h').hom))) ≫ μ F _ _ =
            (μ F (X.obj h) (Y.obj h) ⊗ₘ μ F (X.obj h') (Y.obj h')) ≫ μ F _ _ ≫
              F.map (tensorμ (X.obj h) (Y.obj h) (X.obj h') (Y.obj h') ≫
                ((X.mul h h').hom ⊗ₘ (Y.mul h h').hom))
          rw [← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, μ_natural,
            tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc, F.map_comp])
      μIso_hom_natural_left := fun {X X'} f Y => hom_ext fun h => by
        change (F.map (f.app h) ⊗ₘ 𝟙 _) ≫ μ F _ _ = μ F _ _ ≫ F.map (f.app h ⊗ₘ 𝟙 (Y.obj h))
        simp
      μIso_hom_natural_right := fun {Y Y'} X f => hom_ext fun h => by
        change (𝟙 _ ⊗ₘ F.map (f.app h)) ≫ μ F _ _ = μ F _ _ ≫ F.map (𝟙 (X.obj h) ⊗ₘ f.app h)
        simp
      associativity := fun X Y Z => hom_ext fun h => by
        change (μ F (X.obj h) (Y.obj h) ⊗ₘ 𝟙 (F.obj (Z.obj h))) ≫ μ F _ _ ≫
          F.map (α_ (X.obj h) (Y.obj h) (Z.obj h)).hom = (α_ _ _ _).hom ≫
            (𝟙 (F.obj (X.obj h)) ⊗ₘ μ F (Y.obj h) (Z.obj h)) ≫ μ F _ _
        simp
      left_unitality := fun X => hom_ext fun h => by
        change (λ_ _).hom = (Functor.LaxMonoidal.ε F ⊗ₘ 𝟙 (F.obj (X.obj h))) ≫ μ F _ _ ≫
          F.map (λ_ (X.obj h)).hom
        simp
      right_unitality := fun X => hom_ext fun h => by
        change (ρ_ _).hom = (𝟙 (F.obj (X.obj h)) ⊗ₘ Functor.LaxMonoidal.ε F) ≫ μ F _ _ ≫
          F.map (ρ_ (X.obj h)).hom
        simp }

end Chain

/-- A braided functor is braided for the reversed braidings. -/
abbrev reverseBraided :
    @Functor.Braided M _ _ (reverseBraiding M) N _ _ (reverseBraiding N) F :=
  @Functor.Braided.mk M _ _ (reverseBraiding M) N _ _ (reverseBraiding N) F _ fun X Y => by
    change μ F X Y ≫ F.map (β_ Y X).inv = (β_ (F.obj Y) (F.obj X)).inv ≫ μ F Y X
    rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← F.map_comp, Iso.hom_inv_id,
      F.map_id, Category.comp_id]

end Braided

section Grids

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  {E' : Type u'} [Category.{v'} E'] [MonoidalCategory E'] [BraidedCategory E'] (F : E ⥤ E')
  [F.Braided] {a a' b b' : SimplexCategory}

/-- Chains of the first direction along a braided functor are monoidal. -/
abbrev rowMapMonoidal (a : SimplexCategory) :
    @Functor.Monoidal (Chain E a) _ (rowMonoidal E a) (Chain E' a) _ (rowMonoidal E' a)
      (Chain.map F) :=
  @Chain.monoidalMap E _ _ (reverseBraiding E) E' _ _ (reverseBraiding E') F (reverseBraided F) a

namespace Grid

/-- Grids along a braided functor. -/
def map : Grid E a b ⥤ Grid E' a b :=
  @Chain.map (Chain E a) _ (rowMonoidal E a) (Chain E' a) _ (rowMonoidal E' a) (Chain.map F)
    (rowMapMonoidal F a) b

/-- A faithful functor is faithful on grids. -/
instance faithful_map [F.Faithful] : (map F : Grid E a b ⥤ Grid E' a b).Faithful :=
  @Chain.faithful_map (Chain E a) _ (rowMonoidal E a) (Chain E' a) _ (rowMonoidal E' a)
    (Chain.map F) (rowMapMonoidal F a) b inferInstance

end Grid

end Grids

section Diagram

variable {E E' : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [Category.{v} E'] [MonoidalCategory E'] [BraidedCategory E'] (F : E ⥤ E') [F.Braided]

/-- The map of the grid diagrams along a braided functor. -/
def gridDiagramMap : gridDiagram E ⟶ gridDiagram E' where
  app k := ((Functor.whiskeringRight (Fin ((k.unop 2).len + 1)) (Grid E (k.unop 0) (k.unop 1))
    (Grid E' (k.unop 0) (k.unop 1))).obj (Grid.map F)).core.toCatHom
  naturality _ _ _ := rfl

/-- The map along a faithful functor is faithful at every level. -/
instance faithful_gridDiagramMap_app [F.Faithful] (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    ((gridDiagramMap F).app k).toFunctor.Faithful :=
  ⟨fun h => Core.hom_ext (((Functor.whiskeringRight _ _ _).obj (Grid.map F)).map_injective
    (congrArg (fun f => f.iso.hom) h))⟩

end Diagram

end HigherFusion
