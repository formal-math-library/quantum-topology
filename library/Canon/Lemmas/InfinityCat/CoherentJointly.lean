import Canon.Lemmas.InfinityCat.CoherentSubcategory

/-!
# Families of simplicial functors that are jointly bijective

If simplicial functors out of one simplicial category are jointly bijective on objects and on
the simplices of mapping objects, then a family of coherent diagrams in their targets comes from
exactly one coherent diagram in the source.

## Main results

* `CoherentNerve.comp_jointly_injective`, `CoherentNerve.exists_comp_eq_family`.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {ι : Type*} {D : ι → Type u}
  [∀ i, Category.{v} (D i)] [∀ i, SimplicialCategory (D i)]
  {G : ∀ i, EnrichedFunctor SSet.{v} C (D i)} {J : Type v} [LinearOrder J]

/-- Coherent diagrams with the same composites with jointly injective simplicial functors are
equal. -/
theorem comp_jointly_injective (hobj : ∀ X Y : C, (∀ i, (G i).obj X = (G i).obj Y) → X = Y)
    (hmap : ∀ X Y d (x y : (sHom X Y).obj d),
      (∀ i, ((G i).map X Y).app d x = ((G i).map X Y).app d y) → x = y)
    {T T' : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}
    (h : ∀ i, T.comp SSet (G i) = T'.comp SSet (G i)) : T = T' := by
  cases T with | mk obj map hid hcomp => ?_
  cases T' with | mk obj' map' hid' hcomp' => ?_
  obtain rfl : obj = obj' := funext fun a => hobj _ _ fun i =>
    congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening J) (D i) => S.obj a) (h i)
  obtain rfl : map = map' := by
    funext a b
    ext d s
    exact hmap _ _ d _ _ fun i => ConcreteCategory.congr_hom
      (congr_app (congrFun₂ (eq_of_heq (EnrichedFunctor.mk.inj (h i)).2) a b) d) s
  rfl

/-- A family of coherent diagrams in the targets comes from a coherent diagram in the source,
when the functors are jointly surjective and jointly injective. -/
theorem exists_comp_eq_family
    (hobj : ∀ Z : ∀ i, D i, ∃ X : C, ∀ i, (G i).obj X = Z i)
    (hinj : ∀ X Y d (x y : (sHom X Y).obj d),
      (∀ i, ((G i).map X Y).app d x = ((G i).map X Y).app d y) → x = y)
    (hsurj : ∀ X Y d (z : ∀ i, (sHom ((G i).obj X) ((G i).obj Y)).obj d),
      ∃ x : (sHom X Y).obj d, ∀ i, ((G i).map X Y).app d x = z i)
    (T : ∀ i, EnrichedFunctor SSet.{v} (SimplicialThickening J) (D i)) :
    ∃ S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C,
      ∀ i, S.comp SSet (G i) = T i := by
  choose obj hobj' using fun a : J => hobj fun i => (T i).obj ⟨a⟩
  choose app happ using fun (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) =>
    hsurj (obj a) (obj b) d fun i =>
      sCast (hobj' a i).symm (hobj' b i).symm (((T i).map ⟨a⟩ ⟨b⟩).app d s)
  let F : Diagram obj :=
    { app := app
      app_map := fun a b d d' θ s => hinj _ _ d' _ _ fun i => by
        rw [happ, NatTrans.naturality_apply ((G i).map (obj a) (obj b)) θ (app a b d s), happ,
          sCast_map]
        exact congrArg (sCast (hobj' a i).symm (hobj' b i).symm)
          (NatTrans.naturality_apply ((T i).map ⟨a⟩ ⟨b⟩) θ s)
      app_id := fun a d => hinj _ _ d _ _ fun i => by
        rw [happ, map_app_id, sCast_sId]
        exact (congrArg (fun φ : 𝟙_ SSet.{v} ⟶ sHom ((G i).obj (obj a)) ((G i).obj (obj a)) =>
          φ.app d PUnit.unit) ((G i).map_id (obj a))).symm
      app_comp := fun a c b d s t => hinj _ _ d _ _ fun i => by
        rw [happ, map_app_sComp, happ, happ, map_app_comp, sComp_sCast] }
  refine ⟨F.toFunctor, fun i => functor_ext_values (fun a => hobj' a i) fun a b d s => ?_⟩
  change sCast (hobj' a i) (hobj' b i) (((G i).map (obj a) (obj b)).app d (app a b d s)) = _
  rw [happ, sCast_sCast]

end CoherentNerve
