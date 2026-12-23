import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeComparison
import Canon.Bridge.Proofs.InfinityCat.Sifted.UliftCoproducts
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ProductCone
import Canon.Lemmas.InfinityCat.CoherentProducts
import Canon.Lemmas.InfinityCat.Descent.RightLimit
import Canon.Lemmas.InfinityCat.PrLLimits.ProductMappingSpaces

/-!
# Products of infinity-categories

A finite product of infinity-categories, taken in simplicial sets, is their product in the
infinity-category of infinity-categories: the maps into it are the families of maps into the
members, also as spaces.

See more: Lurie, *Higher topos theory*, Theorem 4.2.4.1.

## Main results

* `InfinityCat.CatInfty.exists_isFinalCone`: small diagrams of infinity-categories have limits.
* `InfinityCat.CatInfty.isProductCone_morphismEdge`
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite Limits MonoidalCategory

namespace InfinityCat.CatInfty

open CoherentNerve ComplementaryLemmas
open DiscreteDiagram (sset)

/-- Small diagrams of infinity-categories have limits. -/
theorem exists_isFinalCone {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) :
    ∃ (c : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ CatInfty.{u}) (y : CatInfty.{u} _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y :=
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  ⟨_, _, ι₁_coneCylinder _, ι₀_coneCylinder _,
    (isLimitCone_iff_isFinalCone _).1 (CatLimits.universalLimit p).2⟩

/-- The spaces of maps into a product of infinity-categories are the products of those into the
members. -/
theorem bijective_sComp_of_isLimit {ι : Type} {X : CatObj.{u}} {Y : ι → CatObj.{u}}
    (p : ∀ i, X ⟶ Y i) (hp : IsLimit (Fan.mk X.carrier p : Fan fun i => (Y i).carrier))
    (T : CatObj.{u}) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (x : (sHom T X).obj d) i => sComp x (constSimplex (p i) d) :=
  bijective_components_of_isLimit_fan hp (fun x => mem_core_iff_of_isLimit_fan hp x)
    (fun i x => sComp (C := CatObj.{u}) x (constSimplex (p i) d))
    fun _ _ => Functor.functorHom_ext fun _ _ => rfl

/-- **A finite product of infinity-categories is their product in `CatInfty`.** -/
theorem isProductCone_morphismEdge {n : ℕ} {X : CatObj.{u}} {Y : Fin n → CatObj.{u}}
    (p : ∀ i, X ⟶ Y i) (hp : IsLimit (Fan.mk X.carrier p : Fan fun i => (Y i).carrier)) :
    IsProductCone (edgeFan (C := CatInfty.{u}) fun i => morphismEdge (p i)) := by
  have : Quasicategory (SimplicialNerve CatObj.{u}) := quasicategory_catInfty
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  obtain ⟨k, k₀, k₁, hk⟩ := DiscreteDiagram.exists_cone (C := CatInfty.{u})
    fun i : ULift.{u + 1} (Fin n) => morphismEdge (p i.down)
  let e := uliftSsetFinIso.{u + 1, u} n
  obtain ⟨c, y, c₁, c₀, hc⟩ := exists_isFinalCone (e.inv ≫ ι₁ ≫ k)
  have H := bijective_sComp_of_isLimit p hp
  refine (isProductCone_edgeFan_iff_isFinalCone (C := CatInfty.{u}) k₀ k₁ hk).2
    (DiscreteDiagram.isFinalCone_of_isHomotopyProduct hk
      (isHomotopyProduct_morphismEdge (fun i : ULift.{u + 1} (Fin n) => p i.down) fun T d =>
        ⟨fun _ _ h => (H T d).1 (funext fun i => congrFun h ⟨i⟩), fun m => ?_⟩)
      (c := e.hom ▷ Δ[1] ≫ c) ?_ ?_ (IsFinalCone.precomp_iso hc e))
  · exact ((H T d).2 fun i => m ⟨i⟩).imp fun _ h => funext fun i => congrFun h i.down
  · rw [ι₁_comp_assoc, c₁, Iso.hom_inv_id_assoc, k₁]
  · rw [ι₀_comp_assoc, c₀, comp_const]

end InfinityCat.CatInfty
