/-
Simplices of the infinity-category of spaces between discrete spaces.
-/
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteDerivation
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.InfinityCat.SpacesPoint

/-!
# Discrete spaces are sets

A map to a discrete space has no homotopies, so the simplices of the infinity-category of spaces
all of whose vertices are discrete spaces are chains of maps of sets.

## Main results

* `CoherentNerve.exists_eq_ofOrderFunctor`: simplicial functors with discrete mapping objects.
* `InfinityCat.exists_discreteMap_eq`: simplices with discrete vertices.
* `DerivedGeometry.exists_comp_discretePresheaves`: diagrams of functors with discrete values.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve
  DerivedGeometry

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {J : Type v} [LinearOrder J]

/-- A simplicial functor from a thickening all of whose values on mapping objects are constant
simplices is given by an ordinary functor. -/
theorem exists_eq_ofOrderFunctor (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (hS : ∀ (i j : SimplicialThickening J) (d : SimplexCategoryᵒᵖ)
      (s : (sHom (S.obj i) (S.obj j)).obj d), ∃ f : S.obj i ⟶ S.obj j, s = constSimplex f d) :
    ∃ x : J ⥤ C, S = ofOrderFunctor x := by
  have hv : ∀ {i j : SimplicialThickening J} (p : i ⟶ j),
      (S.map i j).app _ (homEquiv' i j p) =
        homEquiv' (S.obj i) (S.obj j) ((underlying S).map p) := fun {i j} p => by
    rw [underlying_map]
    exact (Equiv.apply_symm_apply _ _).symm
  have hp : ∀ {i j : SimplicialThickening J} (p : i ⟶ j),
      (underlying S).map p = (underlying S).map
        (edgePath i.as j.as (SimplicialThickening.Path.le p)) := fun {i j} p => by
    have h : edgePath i.as j.as (SimplicialThickening.Path.le p) ⟶ p := by
      refine ⟨⟨⟨?_⟩⟩⟩
      intro t ht
      rcases ht with rfl | rfl
      · exact p.left
      · exact p.right
    obtain ⟨f, hf⟩ := hS i j _ ((S.map i j).app (op ⦋1⦌) (ComposableArrows.mk₁ h))
    have key (l : Fin 2) : (S.map i j).app (op ⦋0⦌) ((i ⟶[SSet] j).δ l (ComposableArrows.mk₁ h)) =
        constSimplex f (op ⦋0⦌) :=
      (SSet.δ_naturality_apply (S.map i j) l (ComposableArrows.mk₁ h)).trans
        ((congrArg ((sHom (S.obj i) (S.obj j)).δ l) hf).trans (map_constSimplex f _))
    have h₁ : (S.map i j).app (op ⦋0⦌) ((i ⟶[SSet] j).δ 1 (ComposableArrows.mk₁ h)) =
        (S.map i j).app (op ⦋0⦌)
          (homEquiv' i j (edgePath i.as j.as (SimplicialThickening.Path.le p))) :=
      congrArg _ (ComposableArrows.ext₀ rfl)
    have h₀ : (S.map i j).app (op ⦋0⦌) ((i ⟶[SSet] j).δ 0 (ComposableArrows.mk₁ h)) =
        (S.map i j).app (op ⦋0⦌) (homEquiv' i j p) :=
      congrArg _ (ComposableArrows.ext₀ rfl)
    refine (homEquiv' (S.obj i) (S.obj j)).injective ((hv _).symm.trans (Eq.trans ?_ (hv _)))
    exact h₀.symm.trans ((key 0).trans ((key 1).symm.trans h₁))
  let x : J ⥤ C :=
    { obj := fun i => S.obj ⟨i⟩
      map := fun {i j} f => (underlying S).map (edgePath i j (leOfHom f))
      map_id := fun i => by
        rw [edgePath_self]
        exact (underlying S).map_id _
      map_comp := fun {i j k} f g =>
        (hp (edgePath i j (leOfHom f) ≫ edgePath j k (leOfHom g))).symm.trans
          ((underlying S).map_comp _ _) }
  refine ⟨x, EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_⟩
  ext d σ
  obtain ⟨f, hf⟩ := hS i j d ((S.map i j).app d σ)
  have h₀ := (NatTrans.naturality_apply (S.map i j) (SimplexCategory.const ⦋0⦌ d.unop 0).op σ).trans
    ((congrArg _ hf).trans ((map_constSimplex f _).trans (constSimplex_zero f)))
  refine hf.trans (congrArg (fun g => constSimplex g d) ?_)
  refine (homEquiv' (S.obj i) (S.obj j)).injective (h₀.symm.trans ?_)
  have h₁ : (S.map i j).app (op ⦋0⦌) ((i ⟶[SSet] j).map (SimplexCategory.const ⦋0⦌ d.unop 0).op σ) =
      (S.map i j).app (op ⦋0⦌) (homEquiv' i j ((σ : ComposableArrows (i ⟶ j) d.unop.len).obj 0)) :=
    congrArg _ (ComposableArrows.ext₀ rfl)
  exact h₁.trans ((hv _).trans (congrArg _ (hp _)))

end CoherentNerve

namespace InfinityCat

/-- A simplex of a discrete space is determined by its component. -/
theorem eq_of_comp_eq {U : Type u} {d : SimplexCategoryᵒᵖ}
    {y y' : (discreteKanComplex.obj U).obj.obj d}
    (h : NerveComponents.comp (discreteKanComplex.obj U).obj y =
      NerveComponents.comp (discreteKanComplex.obj U).obj y') : y = y' := by
  have key : ∀ z : (discreteKanComplex.obj U).obj.obj d,
      componentsConstantIso.hom.app U (NerveComponents.comp (discreteKanComplex.obj U).obj z) = z :=
    fun z => by
      rw [← NerveComponents.comp_map (SimplexCategory.const ⦋0⦌ d.unop 0).op z,
        NerveComponents.comp_vertex]
      rfl
  rw [← key y, h, key]

/-- A simplex of the maps to a discrete space is constant. -/
theorem exists_eq_constSimplex {X : Kan.{u}} {U : Type u} {d : SimplexCategoryᵒᵖ}
    (s : (sHom X (discreteKanComplex.obj U)).obj d) :
    ∃ f : X ⟶ discreteKanComplex.obj U, s = constSimplex f d := by
  let f := (homEquiv' X (discreteKanComplex.obj U)).symm
    ((sHom X (discreteKanComplex.obj U)).map (SimplexCategory.const ⦋0⦌ d.unop 0).op s)
  have himg : ∀ a, NerveComponents.image (A := X.obj) (Y := (discreteKanComplex.obj U).obj)
      (constSimplex f d) a = NerveComponents.image (A := X.obj) s a := fun a => by
    refine (NerveComponents.image_map _ _ a).trans ?_
    refine Eq.trans ?_ (NerveComponents.image_map (SimplexCategory.const ⦋0⦌ d.unop 0).op s a)
    exact congrArg (fun t => NerveComponents.image (A := X.obj) t a) (Equiv.apply_symm_apply _ _)
  refine ⟨f, Functor.functorHom_ext fun e g => ?_⟩
  ext a
  refine eq_of_comp_eq ?_
  refine (NerveComponents.comp_app (A := X.obj) s g a (SimplexCategory.const ⦋0⦌ e.unop 0).op).trans
    ((himg _).symm.trans (NerveComponents.comp_app (A := X.obj) _ g a _).symm)

instance full_discreteKanComplex : discreteKanComplex.{u}.Full where
  map_surjective f := ⟨f.hom.app (op ⦋0⦌), ObjectProperty.hom_ext _ (NatTrans.ext (funext fun d =>
    f.hom.naturality (SimplexCategory.const ⦋0⦌ d.unop 0).op))⟩

instance faithful_discreteKanComplex : discreteKanComplex.{u}.Faithful where
  map_injective h := congrArg (fun g => g.hom.app (op ⦋0⦌)) h

/-- A functor with objects in the image of a fully faithful functor factors through it. -/
theorem exists_eq_comp {J A B : Type*} [Category J] [Category A] [Category B] (F : A ⥤ B) [F.Full]
    [F.Faithful] (x : J ⥤ B) (h : ∀ j, ∃ a, x.obj j = F.obj a) : ∃ c : J ⥤ A, x = c ⋙ F := by
  choose U hU using h
  refine ⟨{ obj := U
            map := fun {i j} f => F.preimage (eqToHom (hU i).symm ≫ x.map f ≫ eqToHom (hU j))
            map_id := fun i => F.map_injective (by simp)
            map_comp := fun f g => F.map_injective (by simp) },
    CategoryTheory.Functor.ext hU fun i j f => by simp⟩

/-- A simplex of the infinity-category of spaces with discrete vertices is a chain of maps of
sets. -/
theorem exists_discreteMap_eq {d : SimplexCategoryᵒᵖ} (σ : SSet.infinityCategoryOfSpaces.{u}.obj d)
    (h : ∀ v : ⦋0⦌ ⟶ d.unop, ∃ U : Type u, SSet.infinityCategoryOfSpaces.{u}.map v.op σ =
      discreteMap.app (op ⦋0⦌) (ComposableArrows.mk₀ U)) :
    ∃ c, discreteMap.app d c = σ := by
  let S : EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) Kan.{u} := σ
  have hobj : ∀ i, ∃ U : Type u, S.obj i = discreteKanComplex.obj U := fun ⟨⟨i⟩⟩ =>
    (h (SimplexCategory.const ⦋0⦌ d.unop i)).imp fun U hU =>
      congrArg (fun T : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin 1))) Kan.{u} => T.obj ⟨⟨0⟩⟩) hU
  have hS : ∀ (i j) (e : SimplexCategoryᵒᵖ) (s : (sHom (S.obj i) (S.obj j)).obj e),
      ∃ f : S.obj i ⟶ S.obj j, s = constSimplex f e := fun i j e => by
    obtain ⟨U, hU⟩ := hobj j
    rw [hU]
    exact exists_eq_constSimplex
  obtain ⟨x, hx⟩ := exists_eq_ofOrderFunctor S hS
  obtain ⟨c, hc⟩ := exists_eq_comp discreteKanComplex x fun j => by
    obtain ⟨U, hU⟩ := hobj ⟨j⟩
    exact ⟨U, (congrArg (fun T => T.obj ⟨j⟩) hx).symm.trans hU⟩
  refine ⟨up.{u} _ ⋙ c, ?_⟩
  refine Eq.trans ?_ hx.symm
  rw [hc]
  rfl

/-- The embedding of sets in spaces is injective on simplices. -/
theorem discreteMap_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective (discreteMap.{u}.app d) := fun _ _ h =>
  congrArg (fun x : ComposableArrows Kan.{u} d.unop.len =>
      x ⋙ ObjectProperty.ι _ ⋙ (evaluation _ (Type u)).obj (op ⦋0⦌))
    (ofNerve_app_injective Kan.{u} d h)

instance mono_discreteMap : Mono discreteMap.{u} := by
  have : ∀ d, Mono (discreteMap.{u}.app d) := fun d =>
    (mono_iff_injective _).2 (discreteMap_app_injective d)
  exact NatTrans.mono_of_mono_app _

end InfinityCat

namespace DerivedGeometry

open CartesianMonoidalCategory MonoidalClosed InfinityCat InfinityCat.FunctorNerve

variable {C : Type} [Category.{u} C] {K : SSet.{u + 1}}

/-- A family of functors to spaces with discrete values is a family of presheaves of sets. -/
theorem exists_comp_discretePresheaves
    (G : K ⟶ (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u})
    (hG : ∀ x : K _⦋0⦌, ∃ F : Cᵒᵖ ⥤ Type u,
      G.app _ x = (discretePresheaves C).app (op ⦋0⦌) (ComposableArrows.mk₀ F)) :
    ∃ H : K ⟶ nerve (Cᵒᵖ ⥤ Type u), H ≫ discretePresheaves C = G := by
  have hr : Subcomplex.range (MonoidalClosed.uncurry G) ≤ Subcomplex.range discreteMap.{u} := by
    rintro d _ ⟨⟨p, x⟩, rfl⟩
    refine exists_discreteMap_eq _ fun v => ?_
    obtain ⟨F, hF⟩ := hG (K.map v.op x)
    let R : (opIndex C) _⦋0⦌ := (opIndex C).map v.op p
    let c : ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) 0 := R
    refine ⟨F.obj (AsSmall.down.obj (c.obj 0)), ?_⟩
    refine (NatTrans.naturality_apply (MonoidalClosed.uncurry G) v.op _).symm.trans ?_
    refine (uncurry_app_vertex G R (K.map v.op x)).trans ?_
    rw [hF, discretePresheaves_vertex, SSet.homOfVertex_diagramVertex_eq]
    exact SpacesPoint.vertex_ext _ _ rfl
  let L : opIndex C ⊗ K ⟶ nerve (Type u) :=
    Subcomplex.lift (MonoidalClosed.uncurry G) hr ≫ inv (Subcomplex.toRange discreteMap.{u})
  have hL : L ≫ discreteMap = MonoidalClosed.uncurry G := by
    have h : inv (Subcomplex.toRange discreteMap.{u}) ≫ discreteMap =
        (Subcomplex.range discreteMap.{u}).ι := by simp
    rw [Category.assoc, h, Subcomplex.lift_ι]
  refine ⟨MonoidalClosed.curry L ≫ toFunctorNerve Cᵒᵖ (Type u), ?_⟩
  rw [discretePresheaves, Category.assoc, reassoc_of% (toFunctorNerve_ofFunctorNerve (A := Cᵒᵖ)
    (D := Type u)), ← curry_natural_right, hL, curry_uncurry]

end DerivedGeometry

end
