import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.LocalOver
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Sections of a map of nerves are the nerve of the category of sections

For functors `p : X ⥤ C` and `D : K ⥤ C` the maps over the nerve of `C` from the nerve of `K` to
the nerve of `X` form the nerve of the category of sections of `p` along `D`.  So restriction
along a functor is an equivalence of mapping spaces as soon as it is one of categories of
sections.

## Main definitions and results

* `InfinityCat.SectionCat p D`: the category of sections.
* `InfinityCat.sectionsToMapOver`: its nerve is the simplicial set of maps over the base.
* `InfinityCat.isLocalOver_nerveMap_of_sections`: the criterion for locality.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {K K' X C : Type w} [SmallCategory K] [SmallCategory K'] [SmallCategory X]
  [SmallCategory C] (p : X ⥤ C) (D : K ⥤ C)

/-- A section of `p` along `D`. -/
structure SectionCat : Type w where
  /-- The functor. -/
  toFunctor : K ⥤ X
  /-- It lies over `D`. -/
  comp_eq : toFunctor ⋙ p = D

namespace SectionCat

variable {p D}

/-- The objects of a section lie over those of `D`. -/
theorem obj_eq (s t : SectionCat p D) (k : K) :
    p.obj (s.toFunctor.obj k) = p.obj (t.toFunctor.obj k) :=
  congrArg (fun F : K ⥤ C => F.obj k) (s.comp_eq.trans t.comp_eq.symm)

/-- A morphism of sections: a transformation over the identity. -/
@[ext]
structure Hom (s t : SectionCat p D) : Type w where
  /-- The transformation. -/
  app : s.toFunctor ⟶ t.toFunctor
  /-- It lies over the identity. -/
  w : ∀ k, p.map (app.app k) = eqToHom (obj_eq s t k)

instance category : SmallCategory (SectionCat p D) where
  Hom := Hom
  id s := ⟨𝟙 _, fun k => (p.map_id _).trans rfl⟩
  comp f g := ⟨f.app ≫ g.app, fun k => by
    rw [NatTrans.comp_app, p.map_comp, f.w, g.w, eqToHom_trans]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- The transformation of an identity. -/
@[simp]
theorem id_app (s : SectionCat p D) : (𝟙 s : s ⟶ s).app = 𝟙 s.toFunctor :=
  rfl

/-- The transformation of a composite. -/
@[simp]
theorem comp_app {s t r : SectionCat p D} (f : s ⟶ t) (g : t ⟶ r) :
    (f ≫ g).app = f.app ≫ g.app :=
  rfl

/-- The transformation of an equality. -/
theorem eqToHom_app_app {s t : SectionCat p D} (q : s = t) (k : K) :
    (eqToHom q).app.app k = eqToHom (congrArg (fun r => r.toFunctor.obj k) q) := by
  subst q
  rfl

variable (p D)

/-- Restriction of sections along a functor. -/
@[simps]
def restrict (ι : K' ⥤ K) : SectionCat p D ⥤ SectionCat p (ι ⋙ D) where
  obj s := ⟨ι ⋙ s.toFunctor, congrArg (ι ⋙ ·) s.comp_eq⟩
  map f := ⟨Functor.whiskerLeft ι f.app, fun k => f.w (ι.obj k)⟩

/-- Evaluation of sections. -/
def evalFunctor : K × SectionCat p D ⥤ X where
  obj a := a.2.toFunctor.obj a.1
  map {a b} f := a.2.toFunctor.map f.1 ≫ f.2.app.app b.1
  map_id a := by
    change a.2.toFunctor.map (𝟙 a.1) ≫ (𝟙 a.2.toFunctor : _ ⟶ _).app a.1 = _
    simp
  map_comp {a b c} f g := by
    change a.2.toFunctor.map (f.1 ≫ g.1) ≫ (f.2.app ≫ g.2.app).app c.1 =
      (a.2.toFunctor.map f.1 ≫ f.2.app.app b.1) ≫ b.2.toFunctor.map g.1 ≫ g.2.app.app c.1
    rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc,
      ← f.2.app.naturality_assoc]

/-- Evaluation lies over `D`. -/
theorem evalFunctor_comp :
    evalFunctor p D ⋙ p = CategoryTheory.Prod.fst K (SectionCat p D) ⋙ D := by
  refine CategoryTheory.Functor.ext (fun a => congrArg (fun F : K ⥤ C => F.obj a.1) a.2.comp_eq)
    fun a b f => ?_
  change p.map (a.2.toFunctor.map f.1 ≫ f.2.app.app b.1) = _ ≫ D.map f.1 ≫ _
  rw [p.map_comp, f.2.w]
  have h : p.map (a.2.toFunctor.map f.1) = eqToHom _ ≫ D.map f.1 ≫ eqToHom _ :=
    Functor.congr_hom a.2.comp_eq f.1
  rw [h]
  simp
  rfl

end SectionCat

/-- The nerve of the sections, as maps over the nerve of the base. -/
def sectionsToMapOver : nerve (SectionCat p D) ⟶ mapOver (nerveMap D) (nerveMap p) :=
  mapOver.curry _ _
    ((nerveProdIso K (SectionCat p D)).inv ≫ nerveMap (SectionCat.evalFunctor p D))
    (by
      rw [Category.assoc, Iso.inv_comp_eq]
      change nerveMap (SectionCat.evalFunctor p D ⋙ p) = _
      rw [SectionCat.evalFunctor_comp]
      rfl)

/-- The map classified by a chain of sections is the nerve of the functor it gives. -/
theorem whiskerLeft_yonedaEquiv_symm_eq {n : ℕ} (c : ComposableArrows (SectionCat p D) n) :
    (nerveProdIso K (ULift.{w} (Fin (n + 1)))).hom ≫ (nerve K ◁ (stdSimplex.isoNerve n).inv) ≫
        ((sectionsToMapOver p D).app (op ⦋n⦌) c).1 =
      nerveMap ((𝟭 K).prod (ULift.orderIso.monotone.functor ⋙ c) ⋙
        SectionCat.evalFunctor p D) :=
  rfl

/-- The nerve of the category of sections is the simplicial set of maps over the base. -/
theorem bijective_sectionsToMapOver_app (n : ℕ) :
    Function.Bijective ((sectionsToMapOver p D).app (op ⦋n⦌)) := by
  let e := (nerveProdIso K (ULift.{w} (Fin (n + 1)))).hom ≫
    (nerve K ◁ (stdSimplex.isoNerve n).inv)
  have : IsIso e := inferInstance
  let hN := nerveFunctor.fullyfaithful.{w}
  refine ⟨fun c c' h => ?_, fun h => ?_⟩
  · have h' : nerveMap ((𝟭 K).prod (ULift.orderIso.monotone.functor ⋙ c) ⋙
        SectionCat.evalFunctor p D) = nerveMap ((𝟭 K).prod
          (ULift.orderIso.monotone.functor ⋙ c') ⋙ SectionCat.evalFunctor p D) := by
      rw [← whiskerLeft_yonedaEquiv_symm_eq p D c, ← whiskerLeft_yonedaEquiv_symm_eq p D c', h]
    have h'' := congrArg Cat.Hom.toFunctor (hN.map_injective (X := Cat.of _) (Y := Cat.of X)
      (f := Functor.toCatHom _) (g := Functor.toCatHom _) h')
    have key : ∀ (d : ComposableArrows (SectionCat p D) n) (i : Fin (n + 1)) (k : K),
        ((𝟭 K).prod (ULift.orderIso.monotone.functor ⋙ d) ⋙ SectionCat.evalFunctor p D).obj
          (k, ULift.up i) = (d.obj i).toFunctor.obj k := fun _ _ _ => rfl
    have hobj : ∀ i, c.obj i = c'.obj i := fun i => by
      have : (c.obj i).toFunctor = (c'.obj i).toFunctor := by
        refine CategoryTheory.Functor.ext (fun k => congrArg
          (fun F : K × ULift.{w} (Fin (n + 1)) ⥤ X => F.obj (k, ULift.up i)) h'')
          fun k l g => ?_
        have hg := Functor.congr_hom h''
          ((g, 𝟙 (ULift.up i)) : (k, ULift.up i) ⟶ (l, ULift.up i))
        change (c.obj i).toFunctor.map g ≫ (c.map (𝟙 i)).app.app l =
          _ ≫ ((c'.obj i).toFunctor.map g ≫ (c'.map (𝟙 i)).app.app l) ≫ _ at hg
        rw [c.map_id, c'.map_id] at hg
        simp at hg
        exact hg.trans rfl
      generalize c.obj i = s, c'.obj i = t at this ⊢
      obtain ⟨s, _⟩ := s
      obtain ⟨t, _⟩ := t
      obtain rfl : s = t := this
      rfl
    refine CategoryTheory.Functor.ext hobj fun i j f => ?_
    refine SectionCat.Hom.ext (NatTrans.ext (funext fun k => ?_))
    have hf := Functor.congr_hom h''
      ((𝟙 k, homOfLE (show ULift.up.{w} i ≤ ULift.up j from (leOfHom f : i ≤ j))) :
        (k, ULift.up i) ⟶ (k, ULift.up j))
    change (c.obj i).toFunctor.map (𝟙 k) ≫ (c.map f).app.app k =
      _ ≫ ((c'.obj i).toFunctor.map (𝟙 k) ≫ (c'.map f).app.app k) ≫ _ at hf
    rw [(c.obj i).toFunctor.map_id, (c'.obj i).toFunctor.map_id, Category.id_comp,
      Category.id_comp] at hf
    rw [hf]
    change _ = ((eqToHom (hobj i)) ≫ c'.map f ≫ eqToHom (hobj j).symm).app.app k
    rw [SectionCat.comp_app, SectionCat.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      SectionCat.eqToHom_app_app, SectionCat.eqToHom_app_app]
    rfl
  · let G : K × ULift.{w} (Fin (n + 1)) ⥤ X :=
      (hN.preimage (X := Cat.of (K × ULift.{w} (Fin (n + 1)))) (Y := Cat.of X)
        (e ≫ h.1)).toFunctor
    have hG : nerveMap G = e ≫ h.1 := hN.map_preimage (X := Cat.of _) (Y := Cat.of X) _
    have hGp : G ⋙ p = CategoryTheory.Prod.fst K _ ⋙ D := by
      refine congrArg Cat.Hom.toFunctor (hN.map_injective (X := Cat.of _) (Y := Cat.of C)
        (f := (G ⋙ p).toCatHom) (g := (CategoryTheory.Prod.fst K _ ⋙ D).toCatHom) ?_)
      change nerveMap G ≫ nerveMap p = _
      rw [hG, Category.assoc, h.2]
      rfl
    let c : ComposableArrows (SectionCat p D) n :=
      { obj i := ⟨CategoryTheory.Prod.sectL K (ULift.up i) ⋙ G,
          (congrArg (CategoryTheory.Prod.sectL K (ULift.up i) ⋙ ·) hGp).trans rfl⟩
        map {i j} f := ⟨{ app k := G.map ((𝟙 k, homOfLE
                (show ULift.up.{w} i ≤ ULift.up j from (leOfHom f : i ≤ j))) :
                (k, ULift.up i) ⟶ (k, ULift.up j))
                          naturality k l g := (G.map_comp _ _).symm.trans
                            ((congrArg G.map (Prod.ext
                              ((Category.comp_id g).trans (Category.id_comp g).symm)
                              (Subsingleton.elim _ _))).trans (G.map_comp _ _)) },
          fun k => (Functor.congr_hom hGp _).trans (by
            change _ ≫ D.map (𝟙 k) ≫ _ = _
            exact (whisker_eq _ ((eq_whisker (D.map_id k) _).trans (Category.id_comp _))).trans
              (eqToHom_trans _ _))⟩
        map_id i := SectionCat.Hom.ext (NatTrans.ext (funext fun k => G.map_id _))
        map_comp {i j l} f g := SectionCat.Hom.ext (NatTrans.ext (funext fun k =>
          (congrArg G.map (Prod.ext (Category.comp_id _).symm (Subsingleton.elim _ _))).trans
            (G.map_comp _ _))) }
    refine ⟨c, Subtype.ext ((cancel_epi e).1 ?_)⟩
    rw [← hG]
    refine (Category.assoc _ _ _).trans ((whiskerLeft_yonedaEquiv_symm_eq p D c).trans
      (congrArg nerveMap (CategoryTheory.Functor.ext (fun a => rfl) fun a b f => ?_)))
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine (G.map_comp _ _).symm.trans (congrArg G.map
      (Prod.ext (Category.comp_id _) (Subsingleton.elim _ _)))

/-- The comparison of sections and maps over the base is an isomorphism. -/
instance isIso_sectionsToMapOver : IsIso (sectionsToMapOver p D) := by
  have : ∀ d, IsIso ((sectionsToMapOver p D).app d) := fun d => by
    obtain ⟨d⟩ := d
    induction d using SimplexCategory.rec with | _ n => ?_
    exact (isIso_iff_bijective _).2 (bijective_sectionsToMapOver_app p D n)
  exact NatIso.isIso_of_isIso_app _

/-- Restriction of sections is restriction of maps over the base. -/
theorem sectionsToMapOver_precomp (ι : K' ⥤ K) :
    sectionsToMapOver p D ≫ mapOver.precomp (nerveMap ι) rfl (nerveMap p) =
      nerveMap (SectionCat.restrict p D ι) ≫ sectionsToMapOver p (ι ⋙ D) := by
  ext n c
  exact Subtype.ext rfl

/-- **Locality from sections**: a nerve is local along a functor when restriction of sections
along it is an equivalence of categories. -/
theorem isLocalOver_nerveMap_of_sections (ι : K' ⥤ K)
    [(SectionCat.restrict p D ι).IsEquivalence]
    (hp : leftFibrations (nerveMap p)) :
    IsLocalOver (Over.mk (nerveMap p)) (nerveMap ι) (nerveMap D) := by
  have := hp.kanComplex_mapOver (nerveMap D)
  refine (isLocalAlong_iff_isEquivalence_precomp _ _).2 ?_
  have h := CoherentNerve.isEquivalence_nerveMap (SectionCat.restrict p D ι).asEquivalence
  have e := h.iso_comp_iso (asIso (sectionsToMapOver p D)).symm
    (asIso (sectionsToMapOver p (ι ⋙ D)))
  rw [Iso.symm_hom, Functor.asEquivalence_functor, asIso_inv, asIso_hom,
    ← sectionsToMapOver_precomp] at e
  erw [IsIso.inv_hom_id_assoc] at e
  exact e

end InfinityCat
