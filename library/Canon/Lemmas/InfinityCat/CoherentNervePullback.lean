/-
Coherent nerves of fibre products of simplicial categories.
-/
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.InfinityCat.CoherentJointly
import Canon.Lemmas.InfinityCat.CoherentNerveMap

/-!
# Coherent nerves preserve fibre products

A square of simplicial functors that is a fibre product on objects and on the simplices of mapping
objects gives a fibre product of coherent nerves.

## Main results

* `CoherentNerve.isPullback_mapOfEnriched`
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

variable {P A E B : Type u} [Category.{v} P] [SimplicialCategory P] [Category.{v} A]
  [SimplicialCategory A] [Category.{v} E] [SimplicialCategory E] [Category.{v} B]
  [SimplicialCategory B] {F₁ : EnrichedFunctor SSet.{v} P A} {F₂ : EnrichedFunctor SSet.{v} P E}
  {G₁ : EnrichedFunctor SSet.{v} A B} {G₂ : EnrichedFunctor SSet.{v} E B}

/-- Values whose images under a simplicial functor are those of a coherent diagram have images that
are compatible with simplicial operators, identities and composition. -/
theorem map_values_eq {J : Type v} [LinearOrder J] {obj : J → P}
    (T : EnrichedFunctor SSet.{v} (SimplicialThickening J) A) (h : ∀ a, F₁.obj (obj a) = T.obj ⟨a⟩)
    {app : ∀ (a b : J) (d : SimplexCategoryᵒᵖ), (Chains a b).obj d → (sHom (obj a) (obj b)).obj d}
    (happ : ∀ a b d s, (F₁.map _ _).app d (app a b d s) =
      sCast (h a).symm (h b).symm ((T.map ⟨a⟩ ⟨b⟩).app d s)) :
    (∀ (a b : J) (d d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d') (s : (Chains a b).obj d),
      (F₁.map _ _).app d' (app a b d' ((Chains a b).map θ s)) =
        (F₁.map _ _).app d' ((sHom (obj a) (obj b)).map θ (app a b d s))) ∧
    (∀ (a : J) (d : SimplexCategoryᵒᵖ), (F₁.map _ _).app d (app a a d (Chains.id a d)) =
      (F₁.map _ _).app d (sId (obj a) d)) ∧
    ∀ (a c b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a c).obj d) (t : (Chains c b).obj d),
      (F₁.map _ _).app d (app a b d (Chains.comp s t)) =
        (F₁.map _ _).app d (sComp (app a c d s) (app c b d t)) := by
  refine ⟨fun a b d d' θ s => ?_, fun a d => ?_, fun a c b d s t => ?_⟩
  · rw [happ, NatTrans.naturality_apply (F₁.map (obj a) (obj b)) θ (app a b d s), happ, sCast_map]
    exact congrArg (sCast (h a).symm (h b).symm) (NatTrans.naturality_apply (T.map ⟨a⟩ ⟨b⟩) θ s)
  · rw [happ, map_app_id, sCast_sId]
    exact (congrArg (fun φ : 𝟙_ SSet.{v} ⟶ sHom (F₁.obj (obj a)) (F₁.obj (obj a)) =>
      φ.app d PUnit.unit) (F₁.map_id (obj a))).symm
  · rw [happ, map_app_sComp, happ, happ, map_app_comp, sComp_sCast]

variable
  (hobj : ∀ (a : A) (e : E), G₁.obj a = G₂.obj e → ∃ p : P, F₁.obj p = a ∧ F₂.obj p = e)
  (hinj : ∀ X Y d (x y : (sHom X Y).obj d), (F₁.map X Y).app d x = (F₁.map X Y).app d y →
    (F₂.map X Y).app d x = (F₂.map X Y).app d y → x = y)
  (hsurj : ∀ X Y d (a : (sHom (F₁.obj X) (F₁.obj Y)).obj d)
    (e : (sHom (F₂.obj X) (F₂.obj Y)).obj d),
    (⟨_, _, (G₁.map _ _).app d a⟩ : Σ U V : B, (sHom U V).obj d) = ⟨_, _, (G₂.map _ _).app d e⟩ →
      ∃ x : (sHom X Y).obj d, (F₁.map X Y).app d x = a ∧ (F₂.map X Y).app d x = e)

include hobj hinj hsurj in
/-- Two coherent diagrams with the same image come from one in the fibre product. -/
theorem exists_comp_eq_pair {J : Type v} [LinearOrder J]
    (T₁ : EnrichedFunctor SSet.{v} (SimplicialThickening J) A)
    (T₂ : EnrichedFunctor SSet.{v} (SimplicialThickening J) E)
    (h : T₁.comp SSet G₁ = T₂.comp SSet G₂) :
    ∃ S : EnrichedFunctor SSet.{v} (SimplicialThickening J) P,
      S.comp SSet F₁ = T₁ ∧ S.comp SSet F₂ = T₂ := by
  have hG : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
      (⟨_, _, (G₁.map _ _).app d ((T₁.map ⟨a⟩ ⟨b⟩).app d s)⟩ : Σ U V : B, (sHom U V).obj d) =
        ⟨_, _, (G₂.map _ _).app d ((T₂.map ⟨a⟩ ⟨b⟩).app d s)⟩ := fun a b d s =>
    congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening J) B =>
      (⟨S.obj ⟨a⟩, S.obj ⟨b⟩, (S.map ⟨a⟩ ⟨b⟩).app d s⟩ : Σ U V : B, (sHom U V).obj d)) h
  choose obj h₁ h₂ using fun a : J => hobj (T₁.obj ⟨a⟩) (T₂.obj ⟨a⟩)
    (congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening J) B => S.obj ⟨a⟩) h)
  choose app happ₁ happ₂ using fun (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) =>
    hsurj (obj a) (obj b) d (sCast (h₁ a).symm (h₁ b).symm ((T₁.map ⟨a⟩ ⟨b⟩).app d s))
      (sCast (h₂ a).symm (h₂ b).symm ((T₂.map ⟨a⟩ ⟨b⟩).app d s))
      ((congrArg (fun t : Σ X Y : A, (sHom X Y).obj d => (⟨_, _, (G₁.map _ _).app d t.2.2⟩ :
          Σ U V : B, (sHom U V).obj d)) (mk_sCast (h₁ a).symm (h₁ b).symm _)).trans
        ((hG a b d s).trans
          (congrArg (fun t : Σ X Y : E, (sHom X Y).obj d => (⟨_, _, (G₂.map _ _).app d t.2.2⟩ :
            Σ U V : B, (sHom U V).obj d)) (mk_sCast (h₂ a).symm (h₂ b).symm _)).symm))
  obtain ⟨m₁, i₁, c₁⟩ := map_values_eq T₁ h₁ happ₁
  obtain ⟨m₂, i₂, c₂⟩ := map_values_eq T₂ h₂ happ₂
  let F : Diagram obj :=
    { app := app
      app_map := fun a b d d' θ s => hinj _ _ d' _ _ (m₁ a b d d' θ s) (m₂ a b d d' θ s)
      app_id := fun a d => hinj _ _ d _ _ (i₁ a d) (i₂ a d)
      app_comp := fun a c b d s t => hinj _ _ d _ _ (c₁ a c b d s t) (c₂ a c b d s t) }
  refine ⟨F.toFunctor, functor_ext_values (fun a => h₁ a) fun a b d s => ?_,
    functor_ext_values (fun a => h₂ a) fun a b d s => ?_⟩
  · change sCast (h₁ a) (h₁ b) ((F₁.map (obj a) (obj b)).app d (app a b d s)) = _
    rw [happ₁, sCast_sCast]
  · change sCast (h₂ a) (h₂ b) ((F₂.map (obj a) (obj b)).app d (app a b d s)) = _
    rw [happ₂, sCast_sCast]

include hobj hinj hsurj in
/-- **The coherent nerve preserves fibre products.** -/
theorem isPullback_mapOfEnriched (w : F₁.comp SSet G₁ = F₂.comp SSet G₂)
    (hobj' : ∀ p q : P, F₁.obj p = F₁.obj q → F₂.obj p = F₂.obj q → p = q) :
    IsPullback (mapOfEnriched F₁) (mapOfEnriched F₂) (mapOfEnriched G₁) (mapOfEnriched G₂) := by
  refine HigherCat.isPullback_of_forall_app ?_ (fun m S S' h₁ h₂ => ?_) fun m T₁ T₂ h => ?_
  · ext m S
    exact congrArg (fun G : EnrichedFunctor SSet.{v} P B => EnrichedFunctor.comp SSet S G) w
  · obtain ⟨obj, map, hid, hcomp⟩ := S
    obtain ⟨obj', map', hid', hcomp'⟩ := S'
    obtain rfl : obj = obj' := funext fun a => hobj' _ _
      (congrArg (fun T : EnrichedFunctor SSet.{v} (SimplicialThickening _) A => T.obj a) h₁)
      (congrArg (fun T : EnrichedFunctor SSet.{v} (SimplicialThickening _) E => T.obj a) h₂)
    obtain rfl : map = map' := by
      funext a b
      ext d s
      exact hinj _ _ d _ _ (ConcreteCategory.congr_hom
        (congr_app (congrFun₂ (eq_of_heq (EnrichedFunctor.mk.inj h₁).2) a b) d) s)
        (ConcreteCategory.congr_hom
          (congr_app (congrFun₂ (eq_of_heq (EnrichedFunctor.mk.inj h₂).2) a b) d) s)
    rfl
  · exact exists_comp_eq_pair hobj hinj hsurj T₁ T₂ h

end CoherentNerve
