import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.CoherentRetract

/-!
# Coherent nerves of simplicial subcategories

A simplicial functor that is injective on objects and on the simplices of mapping objects gives a
monomorphism of coherent nerves, and a simplex of the target is in its image when its objects and
its values on chains of paths are.

## Main results

* `CoherentNerve.functor_ext_values`: simplicial functors out of thickenings agree when they agree
  on objects and on chains of paths.
* `CoherentNerve.comp_injective`: an embedding is injective on functors out of a thickening.
* `CoherentNerve.exists_comp_eq`: functors whose chains of paths lie in the image come from it.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] {J : Type v} [LinearOrder J]

/-- Transporting a simplex along equalities and back gives it again. -/
theorem sCast_sCast {X Y X' Y' : D} (hX : X' = X) (hY : Y' = Y) (hX' : X = X') (hY' : Y = Y')
    {d : SimplexCategoryᵒᵖ} (p : (sHom X' Y').obj d) : sCast hX' hY' (sCast hX hY p) = p := by
  subst hX hY
  rfl

/-- Two simplicial functors out of a thickening are equal when their objects are and their values
on chains of paths are, with sources and targets. -/
theorem functor_ext_values {S S' : EnrichedFunctor SSet.{v} (SimplicialThickening J) D}
    (hobj : ∀ a, S.obj ⟨a⟩ = S'.obj ⟨a⟩)
    (hval : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
      sCast (hobj a) (hobj b) ((S.map ⟨a⟩ ⟨b⟩).app d s) = (S'.map ⟨a⟩ ⟨b⟩).app d s) :
    S = S' := by
  cases S with | mk obj map hid hcomp => ?_
  cases S' with | mk obj' map' hid' hcomp' => ?_
  obtain rfl : obj = obj' := funext fun a => hobj a.as
  obtain rfl : map = map' := by
    funext i j
    ext d s
    exact hval i.as j.as d s
  rfl

variable {G : EnrichedFunctor SSet.{v} C D}

/-- A simplicial functor that is injective on objects and mapping objects is injective on
coherent diagrams. -/
theorem comp_injective (hobj : Function.Injective G.obj)
    (hmap : ∀ X Y d, Function.Injective ((G.map X Y).app d)) :
    Function.Injective fun T : EnrichedFunctor SSet.{v} (SimplicialThickening J) C =>
      T.comp SSet G := by
  intro T T' h
  cases T with | mk obj map hid hcomp => ?_
  cases T' with | mk obj' map' hid' hcomp' => ?_
  obtain rfl : obj = obj' := funext fun a => hobj
    (congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening J) D => S.obj a) h)
  have h' := eq_of_heq (EnrichedFunctor.mk.inj h).2
  obtain rfl : map = map' := by
    funext i j
    ext d s
    exact hmap _ _ d (ConcreteCategory.congr_hom (congr_app (congrFun₂ h' i j) d) s)
  rfl

/-- A coherent diagram whose objects and values on chains come from `C` comes from `C`, with
the given objects. -/
theorem exists_comp_eq_with_obj (hmap : ∀ X Y d, Function.Injective ((G.map X Y).app d))
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) D) (obj : J → C)
    (hobj : ∀ a, S.obj ⟨a⟩ = G.obj (obj a))
    (hval : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
      ∃ w, (G.map (obj a) (obj b)).app d w =
        sCast (hobj a) (hobj b) ((S.map ⟨a⟩ ⟨b⟩).app d s)) :
    ∃ T : EnrichedFunctor SSet.{v} (SimplicialThickening J) C,
      (∀ a, T.obj ⟨a⟩ = obj a) ∧ T.comp SSet G = S := by
  choose app happ using hval
  let F : Diagram obj :=
    { app := app
      app_map := fun a b d d' θ s => hmap _ _ d' (by
        rw [happ, NatTrans.naturality_apply (G.map (obj a) (obj b)) θ (app a b d s), happ,
          sCast_map]
        exact congrArg (sCast (hobj a) (hobj b))
          (NatTrans.naturality_apply (S.map ⟨a⟩ ⟨b⟩) θ s))
      app_id := fun a d => hmap _ _ d (by
        rw [happ, map_app_id, sCast_sId]
        exact (congrArg (fun φ : 𝟙_ SSet.{v} ⟶ sHom (G.obj (obj a)) (G.obj (obj a)) =>
          φ.app d PUnit.unit) (G.map_id (obj a))).symm)
      app_comp := fun a c b d s t => hmap _ _ d (by
        rw [happ, map_app_sComp, happ, happ, map_app_comp, sComp_sCast]) }
  refine ⟨F.toFunctor, fun _ => rfl, functor_ext_values (fun a => (hobj a).symm) fun a b d s => ?_⟩
  change sCast (hobj a).symm (hobj b).symm ((G.map (obj a) (obj b)).app d (app a b d s)) = _
  rw [happ, sCast_sCast]

/-- A coherent diagram whose objects and values on chains come from `C` comes from `C`. -/
theorem exists_comp_eq (hmap : ∀ X Y d, Function.Injective ((G.map X Y).app d))
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) D) (obj : J → C)
    (hobj : ∀ a, S.obj ⟨a⟩ = G.obj (obj a))
    (hval : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
      ∃ w, (G.map (obj a) (obj b)).app d w =
        sCast (hobj a) (hobj b) ((S.map ⟨a⟩ ⟨b⟩).app d s)) :
    ∃ T : EnrichedFunctor SSet.{v} (SimplicialThickening J) C, T.comp SSet G = S :=
  let ⟨T, _, hT⟩ := exists_comp_eq_with_obj hmap S obj hobj hval
  ⟨T, hT⟩

end CoherentNerve
