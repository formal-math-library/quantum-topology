import Canon.Lemmas.InfinityCat.CoherentPathLift
import Canon.Lemmas.InfinityCat.CoherentBottomMap

/-!
# Families of maps in a simplicial category

For a simplicial set `K` and a simplicial category `C` the maps `K ⟶ C(X, Y)` are the maps of a
simplicial category `Power K C` with the objects of `C`, and it is natural in `K`.  Maps to its
coherent nerve are glued from compatible families of maps to the coherent nerves at the simplices
of `K`, since a simplicial functor on a simplicial thickening is a family of simplices of mapping
objects.

## Main definitions and results

* `FurtherTheory.AnimatedEquivalence.Power`: the simplicial category of families.
* `FurtherTheory.AnimatedEquivalence.Power.exists_nerve_glue`: gluing of maps to its coherent
  nerve.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SSet SimplicialCategory CoherentNerve

noncomputable section

namespace FurtherTheory.AnimatedEquivalence

/-- An object of `C`, to be read in the simplicial category of families of maps over `K`. -/
structure Power (K : SSet.{v}) (C : Type u) : Type u where
  /-- The object. -/
  obj : C

namespace Power

variable {K K' : SSet.{v}} {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The families of maps between two objects. -/
abbrev space (X Y : Power K C) : SSet.{v} :=
  (ihom K).obj (sHom X.obj Y.obj)

/-- Simplices of families are known by their values. -/
theorem space_ext {M : SSet.{v}} {d : SimplexCategoryᵒᵖ} {p q : ((ihom K).obj M).obj d}
    (h : ∀ (c : SimplexCategoryᵒᵖ) (θ : d ⟶ c) (x : K.obj c), p.app c θ x = q.app c θ x) :
    p = q :=
  Functor.HomObj.ext (funext fun c => funext fun θ => ConcreteCategory.hom_ext _ _ (h c θ))

/-- The values of a simplex of families are natural. -/
theorem map_app {M : SSet.{v}} {d : SimplexCategoryᵒᵖ} (p : ((ihom K).obj M).obj d)
    {c c' : SimplexCategoryᵒᵖ} (f : c ⟶ c') (θ : d ⟶ c) (x : K.obj c) :
    p.app c' (θ ≫ f) (K.map f x) = M.map f (p.app c θ x) :=
  ConcreteCategory.congr_hom (p.naturality f θ) x

/-- The composite of two families. -/
def comp (X Y Z : Power K C) : space X Y ⊗ space Y Z ⟶ space X Z where
  app _ := ↾fun p =>
    { app := fun c θ => ↾fun x => sComp (p.1.app c θ x) (p.2.app c θ x)
      naturality := fun f θ => ConcreteCategory.hom_ext _ _ fun x =>
        (congrArg₂ sComp (map_app p.1 f θ x) (map_app p.2 f θ x)).trans (sComp_map f _ _).symm }
  naturality _ _ _ := rfl

/-- The family of identities. -/
def identity (X : Power K C) : 𝟙_ SSet.{v} ⟶ space X X where
  app _ := ↾fun _ =>
    { app := fun c _ => ↾fun _ => sId X.obj c
      naturality := fun f _ => ConcreteCategory.hom_ext _ _ fun _ =>
        (NatTrans.naturality_apply (eId SSet X.obj) f PUnit.unit) }
  naturality _ _ _ := rfl

instance category : Category.{v} (Power K C) where
  Hom X Y := (space X Y) _⦋0⦌
  id X := (identity X).app _ PUnit.unit
  comp {X Y Z} f g := (comp X Y Z).app _ (f, g)
  id_comp _ := space_ext fun _ _ _ => sId_comp _
  comp_id _ := space_ext fun _ _ _ => sComp_id _
  assoc _ _ _ := space_ext fun _ _ _ => sComp_assoc _ _ _

instance simplicialCategory : SimplicialCategory (Power K C) where
  Hom := space
  id := identity
  comp := comp
  id_comp _ _ := by
    ext
    exact space_ext fun _ _ _ => sId_comp _
  comp_id _ _ := by
    ext
    exact space_ext fun _ _ _ => sComp_id _
  assoc _ _ _ _ := by
    ext
    exact space_ext fun _ _ _ => sComp_assoc _ _ _
  homEquiv {X Y} := (SSet.unitHomEquiv (space X Y)).symm
  homEquiv_id X := by
    refine (SSet.unitHomEquiv _).injective ?_
    rw [Equiv.apply_symm_apply]
    rfl
  homEquiv_comp {X Y Z} f g := by
    refine (SSet.unitHomEquiv _).injective ?_
    rw [Equiv.apply_symm_apply]
    exact congrArg₂ (fun a b => (comp X Y Z).app _ (a, b))
      ((SSet.unitHomEquiv (space X Y)).apply_symm_apply f).symm
      ((SSet.unitHomEquiv (space Y Z)).apply_symm_apply g).symm

/-- Restriction of families along a map of the parameters, on mapping objects. -/
def restrictMap (φ : K ⟶ K') (M : SSet.{v}) : (ihom K').obj M ⟶ (ihom K).obj M where
  app _ := ↾fun p =>
    { app := fun c θ => φ.app c ≫ p.app c θ
      naturality := fun f θ => by
        rw [← Category.assoc, φ.naturality, Category.assoc, p.naturality, Category.assoc] }
  naturality _ _ _ := rfl

/-- The restriction is the one of the closed structure. -/
theorem restrictMap_eq_pre (φ : K ⟶ K') (M : SSet.{v}) :
    restrictMap φ M = (MonoidalClosed.pre φ).app M := by
  ext d p
  refine space_ext fun c θ x => ?_
  exact congrArg (fun χ => p.app c χ (φ.app c x)) (by simp)

/-- Restriction of families along a map of the parameters. -/
def restrict (φ : K ⟶ K') : EnrichedFunctor SSet.{v} (Power K' C) (Power K C) where
  obj X := ⟨X.obj⟩
  map X Y := restrictMap φ (sHom X.obj Y.obj)
  map_id _ := rfl
  map_comp _ _ _ := rfl

variable (K) in
/-- The constant families. -/
def constant : EnrichedFunctor SSet.{v} C (Power K C) where
  obj X := ⟨X⟩
  map X Y :=
    { app := fun _ => ↾fun p =>
        { app := fun _ θ => ↾fun _ => (sHom X Y).map θ p
          naturality := fun f θ => ConcreteCategory.hom_ext _ _ fun _ =>
            (sHom X Y).map_comp_apply θ f p }
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun p =>
        space_ext fun _ χ _ => ((sHom X Y).map_comp_apply θ χ p).symm }
  map_id X := by
    ext d ⟨⟩
    exact space_ext fun _ θ _ => (NatTrans.naturality_apply (eId SSet X) θ PUnit.unit).symm
  map_comp X Y Z := by
    ext d p
    exact space_ext fun _ θ _ => sComp_map θ _ _

/-- Simplicial functors to families agree when their objects and their restrictions to simplices
do. -/
theorem functor_ext {J : Type*} [Category.{v} J] [SimplicialCategory J]
    {S T : EnrichedFunctor SSet.{v} J (Power K C)} (hobj : S.obj = T.obj)
    (h : ∀ (c : SimplexCategoryᵒᵖ) (x : K.obj c),
      S.comp SSet (restrict (SSet.yonedaEquiv (n := c.unop).symm x)) =
        T.comp SSet (restrict (SSet.yonedaEquiv (n := c.unop).symm x))) : S = T := by
  match S, T with
  | .mk S_obj S_map _ _, .mk T_obj T_map _ _ =>
    obtain rfl : S_obj = T_obj := hobj
    congr
    ext i j d s
    refine space_ext fun c θ x => ?_
    have h₁ := eq_of_heq (EnrichedFunctor.mk.inj (h c x)).2
    have h₂ := congrArg
      (fun m => ((m i j).app d s).app c θ (SSet.stdSimplex.objEquiv.symm (𝟙 _))) h₁
    have hx : (SSet.yonedaEquiv (n := c.unop).symm x).app c
        (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = x := by
      rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
      exact K.map_id_apply c x
    exact (congrArg (((S_map i j).app d s).app c θ) hx).symm.trans
      (h₂.trans (congrArg (((T_map i j).app d s).app c θ) hx))

section Glue

variable {J : Type v} [LinearOrder J] (ob : J → C)
  (S : ∀ (c : SimplexCategoryᵒᵖ), K.obj c →
    EnrichedFunctor SSet.{v} (SimplicialThickening J) (Power (SSet.stdSimplex.obj c.unop) C))
  (hob : ∀ c x i, (S c x).obj ⟨i⟩ = ⟨ob i⟩)

/-- The values of the member at a simplex. -/
def member {c : SimplexCategoryᵒᵖ} (x : K.obj c) :
    Diagram (fun i => (⟨ob i⟩ : Power (SSet.stdSimplex.obj c.unop) C)) :=
  Diagram.ofFunctor (S c x) (hob c x)

variable (hS : ∀ {c c' : SimplexCategoryᵒᵖ} (f : c ⟶ c') (x : K.obj c),
    S c' (K.map f x) = (S c x).comp SSet (restrict (SSet.stdSimplex.map f.unop)))

include hS in
/-- The values of the members are natural in the simplex. -/
theorem member_map {c c' : SimplexCategoryᵒᵖ} (f : c ⟶ c') (x : K.obj c) (i j : J)
    {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) :
    (member ob S hob (K.map f x)).app i j d s =
      (restrictMap (SSet.stdSimplex.map f.unop) _).app d ((member ob S hob x).app i j d s) := by
  refine Eq.trans ?_ (map_app_sCast (restrict (C := C) (SSet.stdSimplex.map f.unop))
    (hob c x i) (hob c x j) (((S c x).map ⟨i⟩ ⟨j⟩).app d s)).symm
  refine sCast_eq_of_sigma_eq _ _ _ _ _ _ ?_
  rw [hS f x]
  rfl

/-- The diagram of families with the given members. -/
def glued : Diagram (fun i => (⟨ob i⟩ : Power K C)) where
  app i j d s :=
    { app := fun c θ => ↾fun x => ((member ob S hob x).app i j d s).app c θ
        (SSet.stdSimplex.objEquiv.symm (𝟙 _))
      naturality := fun {c c'} f θ => ConcreteCategory.hom_ext _ _ fun x => by
        refine (congrArg (fun p => p.app c' (θ ≫ f) (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
          (member_map ob S hob hS f x i j s)).trans ?_
        refine Eq.trans ?_ (map_app ((member ob S hob x).app i j d s) f θ
          (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
        exact congrArg (((member ob S hob x).app i j d s).app c' (θ ≫ f))
          (congrArg SSet.stdSimplex.objEquiv.symm ((Category.id_comp f.unop).trans
            (Category.comp_id f.unop).symm)) }
  app_map i j _ _ θ s := space_ext fun c χ x =>
    congrArg (fun p => p.app c χ (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
      ((member ob S hob x).app_map i j θ s)
  app_id i d := space_ext fun c χ x =>
    congrArg (fun p => p.app c χ (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
      ((member ob S hob x).app_id i d)
  app_comp i e j d s t := space_ext fun c χ x =>
    congrArg (fun p => p.app c χ (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
      ((member ob S hob x).app_comp i e j d s t)

/-- The glued diagram has the given members. -/
theorem glued_restrict {c : SimplexCategoryᵒᵖ} (x : K.obj c) :
    (glued ob S hob hS).toFunctor.comp SSet
      (restrict (SSet.yonedaEquiv (n := c.unop).symm x)) = S c x := by
  refine enrichedFunctor_ext_of_sigma fun i j d s => ?_
  refine Eq.trans ?_ (mk_sCast (hob c x i.as) (hob c x j.as) (((S c x).map i j).app d s))
  refine congrArg (fun p => (⟨⟨ob i.as⟩, ⟨ob j.as⟩, p⟩ :
    Σ A B : Power (SSet.stdSimplex.obj c.unop) C, (sHom A B).obj d)) ?_
  refine space_ext fun e θ z => ?_
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective z
  change ((member ob S hob ((SSet.yonedaEquiv (n := c.unop).symm x).app e
    (SSet.stdSimplex.objEquiv.symm g))).app i.as j.as d s).app e θ
      (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = _
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  refine (congrArg (fun p => p.app e θ (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
    (member_map ob S hob hS g.op x i.as j.as s)).trans ?_
  exact congrArg (((member ob S hob x).app i.as j.as d s).app e θ)
    (congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp g))

end Glue

/-- Maps to the coherent nerve of families agree when their objects and their restrictions to
simplices do. -/
theorem nerve_hom_ext {T : SSet.{max u v}} {G G' : T ⟶ SimplicialNerve (Power K C)}
    (hobj : ∀ (d : SimplexCategoryᵒᵖ) (σ : T.obj d), (G.app d σ).obj = (G'.app d σ).obj)
    (h : ∀ (c : SimplexCategoryᵒᵖ) (x : K.obj c),
      G ≫ mapOfEnriched (restrict (SSet.yonedaEquiv (n := c.unop).symm x)) =
        G' ≫ mapOfEnriched (restrict (SSet.yonedaEquiv (n := c.unop).symm x))) : G = G' := by
  ext d σ
  exact functor_ext (hobj d σ) fun c x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (h c x) d) σ

/-- **Compatible families of maps to the nerves of simplices of maps are maps to the nerve of
families.** -/
theorem exists_nerve_glue {T : SSet.{max u v}}
    (ob : ∀ (d : SimplexCategoryᵒᵖ), T.obj d → ULift.{v} (Fin (d.unop.len + 1)) → C)
    (hob : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (σ : T.obj d) (i),
      ob d' (T.map θ σ) i = ob d σ (θ.unop.toOrderHom.uliftMap i))
    (g : ∀ (c : SimplexCategoryᵒᵖ), K.obj c →
      (T ⟶ SimplicialNerve (Power (SSet.stdSimplex.obj c.unop) C)))
    (hg : ∀ {c c' : SimplexCategoryᵒᵖ} (f : c ⟶ c') (x : K.obj c),
      g c' (K.map f x) = g c x ≫ mapOfEnriched (restrict (SSet.stdSimplex.map f.unop)))
    (hgob : ∀ c x d σ i, ((g c x).app d σ).obj ⟨i⟩ = ⟨ob d σ i⟩) :
    ∃ G : T ⟶ SimplicialNerve (Power K C), (∀ d σ i, (G.app d σ).obj ⟨i⟩ = ⟨ob d σ i⟩) ∧
      ∀ c x, G ≫ mapOfEnriched (restrict (SSet.yonedaEquiv (n := c.unop).symm x)) = g c x := by
  have hS : ∀ (d : SimplexCategoryᵒᵖ) (σ : T.obj d) {c c' : SimplexCategoryᵒᵖ} (f : c ⟶ c')
      (x : K.obj c), (g c' (K.map f x)).app d σ =
        ((g c x).app d σ).comp SSet (restrict (SSet.stdSimplex.map f.unop)) :=
    fun d σ _ _ f x => ConcreteCategory.congr_hom (NatTrans.congr_app (hg f x) d) σ
  let F (d : SimplexCategoryᵒᵖ) (σ : T.obj d) :=
    (glued (ob d σ) (fun c x => (g c x).app d σ) (fun c x i => hgob c x d σ i) (hS d σ)).toFunctor
  have hF : ∀ d σ c (x : K.obj c), (F d σ).comp SSet
      (restrict (SSet.yonedaEquiv (n := c.unop).symm x)) = (g c x).app d σ := fun d σ c x =>
    glued_restrict (ob d σ) (fun c x => (g c x).app d σ) (fun c x i => hgob c x d σ i) (hS d σ) x
  refine ⟨{ app := fun d => ↾(F d), naturality := fun d d' θ => ?_ }, fun _ _ _ => rfl,
    fun c x => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun σ => functor_ext ?_ fun c x => ?_
    · exact funext fun i => congrArg Power.mk (hob θ σ i.as)
    · refine (hF d' (T.map θ σ) c x).trans ?_
      refine (NatTrans.naturality_apply (g c x) θ σ).trans ?_
      exact congrArg ((SimplicialNerve _).map θ) (hF d σ c x).symm
  · ext d σ
    exact hF d σ c x

end Power

end FurtherTheory.AnimatedEquivalence
