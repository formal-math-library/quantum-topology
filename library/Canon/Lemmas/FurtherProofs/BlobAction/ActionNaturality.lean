/-
Naturality of the action of the chains of a simplicial group.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.ActionData
import Canon.Lemmas.FurtherProofs.BlobAction.CarriersMap

/-!
# Naturality of actions from complexes of regions

A map of simplicial groups, together with compatible maps of regions and of their complexes, induces
a map of the complexes on which the chains of the simplicial groups act.  It commutes with the
actions up to homotopy.

## Main definitions

* `FurtherProofs.BlobAction.ActionData.Hom`: these maps.

## Main results

* `FurtherProofs.BlobAction.ActionData.IsAction.naturality`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open StatementNotions.SimplicialMonoid

universe v w

noncomputable section

namespace FurtherProofs.BlobAction.ActionData

variable {k : Type (max v w)} [CommRing k] {G G' : SimplicialObject GrpCat.{v}}

/-- Three commutative squares side by side. -/
theorem comp_squares {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : 𝒞} {a₀ : X₀ ⟶ Y₀}
    {a₁ : X₁ ⟶ Y₁} {a₂ : X₂ ⟶ Y₂} {a₃ : X₃ ⟶ Y₃} {q : X₀ ⟶ X₁} {r : X₁ ⟶ X₂} {p : X₂ ⟶ X₃}
    {q' : Y₀ ⟶ Y₁} {r' : Y₁ ⟶ Y₂} {p' : Y₂ ⟶ Y₃} (h₁ : q ≫ a₁ = a₀ ≫ q') (h₂ : r ≫ a₂ = a₁ ≫ r')
    (h₃ : p ≫ a₃ = a₂ ≫ p') : (q ≫ r ≫ p) ≫ a₃ = a₀ ≫ q' ≫ r' ≫ p' := by
  rw [Category.assoc, Category.assoc, h₃, reassoc_of% h₂, reassoc_of% h₁]

/-- Maps of regions and of their complexes, over a map of simplicial groups. -/
structure Hom (D : ActionData.{v, w} k G) (D' : ActionData.{v, w} k G') (θ : G ⟶ G') where
  /-- The map of regions. -/
  region : D.Region →o D'.Region
  region_mem : ∀ a ∈ D.proper, region a ∈ D'.proper
  move_region : ∀ (g : G _⦋0⦌) (a), D'.move (θ.app _ g) (region a) ≤ region (D.move g a)
  app_mem_supp : ∀ {n : SimplexCategoryᵒᵖ} {g : G.obj n} {a}, g ∈ D.actL.supp n a →
    θ.app n g ∈ D'.actL.supp n (region a)
  /-- The map of the complexes. -/
  mapB : CoefficientsHom D.B D'.B region
  /-- The map of the quotients. -/
  mapL : CoefficientsHom D.L D'.L region
  quot_mapB : ∀ (i : ℕ) (a) (x : D.B.X i a), D'.quot.valueMap i (region a) (mapB.app i a x) =
    mapL.app i a (D.quot.valueMap i a x)
  push_mapL : ∀ (i : ℕ) {g a b} (h : D.move g a ≤ b)
    (h' : D'.move (θ.app _ g) (region a) ≤ region b) (x : D.L.X i a),
    D'.actL.push i h' (mapL.app i a x) = mapL.app i b (D.actL.push i h x)

namespace Hom

variable {D : ActionData.{v, w} k G} {D' : ActionData.{v, w} k G'} {θ : G ⟶ G'} (f : D.Hom D' θ)

theorem vertex_app (θ : G ⟶ G') {n : SimplexCategoryᵒᵖ} (j : Fin (n.unop.len + 1)) (g : G.obj n) :
    vertex j (θ.app n g) = θ.app _ (vertex j g) :=
  congr($(θ.naturality (SimplexCategory.const ⦋0⦌ n.unop j).op) g).symm

theorem constant_app (θ : G ⟶ G') (n : SimplexCategoryᵒᵖ) (g : G _⦋0⦌) :
    constant n (θ.app _ g) = θ.app n (constant n g) :=
  congr($(θ.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) g).symm

/-- The map of the simplices that carry regions. -/
def carriers : D.actL.carriers.Hom D'.actL.carriers θ where
  region := f.region
  carries {n g a b} h := by
    refine ⟨?_, ?_⟩
    · rw [vertex_app]
      exact (f.move_region _ a).trans (f.region.monotone h.1)
    · rw [vertex_app, constant_app, ← map_inv, ← map_mul]
      exact f.app_mem_supp h.2
  app i a := f.mapL.app i a
  push_app i n g a b h x := (D'.actL.push_congr i (vertex_app θ 0 g) _
    ((f.move_region _ a).trans (f.region.monotone h.1)) _).trans (f.push_mapL i h.1 _ x)
  d_app i a x := f.mapL.d_app i a x

/-- The map of the strict models. -/
abbrev strictModel : D.actL.strictModel D.proper D.le_top D.supp_top ⟶
    D'.actL.strictModel D'.proper D'.le_top D'.supp_top :=
  f.carriers.model f.region_mem (D.actL.carries_top D.le_top D.supp_top)
    (D'.actL.carries_top D'.le_top D'.supp_top)

/-- The map of the complexes. -/
def complex : D.complex ⟶ D'.complex := f.mapB.complexMap (D'.le_top _)

/-- The map of the strict modules commutes with the actions. -/
theorem modelAct_mapTotal : D.modelAct ≫ mapTotal f.strictModel =
    (((chainAlgebra.{v, w} k).map (Functor.whiskerRight θ (forget₂ GrpCat MonCat))).hom ⊗ₘ
      mapTotal f.strictModel) ≫ D'.modelAct :=
  StrictAction.total_naturality (D.actL.strictAction D.proper D.le_top D.supp_top)
    (D'.actL.strictAction D'.proper D'.le_top D'.supp_top) _ f.strictModel
    fun _ g => f.carriers.model_mul f.region_mem _ _ g

theorem restMap_strictModel :
    D.actL.restMap D.proper D.top (op ⦋0⦌) ≫ f.strictModel.app (op ⦋0⦌) =
      f.mapL.hocolim f.region_mem (D'.le_top _) ≫ D'.actL.restMap D'.proper D'.top (op ⦋0⦌) := by
  have h (a) : f.carriers.place (op ⦋0⦌) (D.actL.rest _ a) = D'.actL.rest _ (f.region a) :=
    Carriers.Place.ext (map_one _) rfl
  exact CoefficientsHom.hocolim_comp_congr (D.actL.restHom _) (f.carriers.placeHom _) f.mapL
    (D'.actL.restHom _) (D.actL.rest_mem _ _) (f.carriers.place_mem f.region_mem _) f.region_mem
    (D'.actL.rest_mem _ _) h (fun i a _ => D'.actL.carriers.push_inv_mul i
      (map_one (θ.app (op ⦋0⦌)).hom) (D'.actL.carriers.le_def.1 (h a).le) _) _ _ _ _

theorem quotMap_mapL : D.quotMap ≫ f.mapL.hocolim f.region_mem (D'.le_top _) =
    f.mapB.hocolim f.region_mem (D'.le_top _) ≫ D'.quotMap :=
  CoefficientsHom.hocolim_comp_congr D.quot f.mapL f.mapB D'.quot (fun _ h => h) f.region_mem
    f.region_mem (fun _ h => h) (fun _ => rfl)
    (fun i a x => (D'.L.res_self i _ _).trans (f.quot_mapB i a x).symm) _ _ _ _

theorem toModel_mapTotal : D.toModel ≫ mapTotal f.strictModel =
    f.mapB.hocolim f.region_mem (D'.le_top _) ≫ D'.toModel :=
  comp_squares f.quotMap_mapL f.restMap_strictModel (pointIncl_mapTotal _ f.strictModel)

/-- Comparison maps are natural. -/
theorem homotopy_complex {ψ : D.complex ⟶ D.model} (hψ : D.IsComparison ψ)
    {ψ' : D'.complex ⟶ D'.model} (hψ' : D'.IsComparison ψ') :
    Nonempty (Homotopy (f.complex ≫ ψ') (ψ ≫ mapTotal f.strictModel)) :=
  homotopy_of_zigzag D.exists_homotopyEquiv_augmentation hψ hψ'
    ⟨Homotopy.ofEq (f.mapB.augmentation_complexMap f.region_mem (D'.le_top _))⟩
    ⟨Homotopy.ofEq f.toModel_mapTotal⟩

end Hom

/-- **Naturality** of the action. -/
theorem IsAction.naturality {D : ActionData.{v, w} k G} {D' : ActionData.{v, w} k G'} {θ : G ⟶ G'}
    (f : D.Hom D' θ) {C C' : ChainComplex (ModuleCat.{max v w} k) ℕ} {φ : C ⟶ D.complex}
    {φ' : C' ⟶ D'.complex} {e e'} (he : D.IsAction φ e) (he' : D'.IsAction φ' e') (γ : C ⟶ C')
    (hγ : Nonempty (Homotopy (γ ≫ φ') (φ ≫ f.complex))) : Nonempty (Homotopy
      ((((chainAlgebra.{v, w} k).map (Functor.whiskerRight θ (forget₂ GrpCat MonCat))).hom ⊗ₘ γ) ≫
        e') (e ≫ γ)) := by
  obtain ⟨ψ, χ, hψ, ⟨h⟩, ⟨he⟩⟩ := he
  obtain ⟨ψ', χ', hψ', ⟨h'⟩, ⟨he'⟩⟩ := he'
  exact _root_.BlobAction.nonempty_homotopy_action_naturality D.modelAct D'.modelAct χ χ'
    ((chainAlgebra.{v, w} k).map (Functor.whiskerRight θ (forget₂ GrpCat MonCat))).hom
    (mapTotal f.strictModel) γ (Homotopy.ofEq f.modelAct_mapTotal.symm)
    ((h'.compLeft γ).trans ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans
      ((hγ.some.compRight ψ').trans ((Homotopy.ofEq (Category.assoc _ _ _)).trans
        (((f.homotopy_complex hψ hψ').some.compLeft φ).trans
          ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans (h.symm.compRight _))))))) he he'

end FurtherProofs.BlobAction.ActionData

end
