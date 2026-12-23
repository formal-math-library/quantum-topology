import Canon.Lemmas.InfinityCat.CatLimits.ConeLifting
import Canon.Lemmas.InfinityCat.CatLimits.StrictCone
import Canon.Lemmas.InfinityCat.CoherentApexNerve
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# The universal strict cone over a diagram of infinity-categories

The simplicial set of cones over a diagram of infinity-categories is an infinity-category, so it
is a vertex of the infinity-category of infinity-categories, and the values of the universal
cone at the paths from the new least element form a strict cone from it.

## Main definitions and results

* `InfinityCat.CatObj.simplexOfFamily`: a simplex of a mapping space from its values.
* `InfinityCat.coneApex p`, `InfinityCat.coneVertex p`: the infinity-category of cones as an
  object and as a vertex.
* `InfinityCat.coneStrictCone p`: the universal strict cone.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

namespace CatObj

variable {X Y : CatObj.{u}} {d : SimplexCategoryᵒᵖ}

/-- A simplex of maps whose values at every vertex have invertible edges lies in the mapping
space. -/
theorem mem_mappingSpace {w : (sHom X.carrier Y.carrier).obj d}
    (h : ∀ x : X.carrier _⦋0⦌,
      w.app d (𝟙 d) (X.carrier.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x) ∈
        (core Y.carrier).obj d) : w ∈ (mappingSpace X Y).obj d := fun e => by
  refine (isInvertibleEdge_iff_edge
    (Edge.mk' (X := (ihom X.carrier).obj Y.carrier) ((sHom X.carrier Y.carrier).map e.op w))).2
      (isInvertibleEdge_of_components _ fun x => ?_)
  refine cast (congrArg Y.carrier.IsInvertibleEdge ?_) ((isInvertibleEdge_iff_edge _).1 (h x e))
  have hn := ConcreteCategory.congr_hom (w.naturality e.op (𝟙 d))
    (X.carrier.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x)
  have hc : X.carrier.map e.op (X.carrier.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x) =
      X.carrier.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x := by
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl
  refine hn.symm.trans ?_
  change w.app _ _ (X.carrier.map e.op _) = _
  rw [hc]
  rfl

/-- A simplex of a mapping space from its values after every simplicial operator. -/
def simplexOfFamily (f : ∀ d', (d ⟶ d') → X.carrier.obj d' → Y.carrier.obj d')
    (hf : ∀ {d' d'' : SimplexCategoryᵒᵖ} (θ : d' ⟶ d'') (φ : d ⟶ d') (x : X.carrier.obj d'),
      f d'' (φ ≫ θ) (X.carrier.map θ x) = Y.carrier.map θ (f d' φ x))
    (hcore : ∀ x : X.carrier _⦋0⦌,
      f d (𝟙 d) (X.carrier.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x) ∈
        (core Y.carrier).obj d) :
    (sHom X Y).obj d :=
  ⟨{ app := fun d' φ => ↾(f d' φ)
     naturality := fun θ φ => by ext x; exact hf θ φ x },
    mem_mappingSpace hcore⟩

/-- The values of a simplex given by its values. -/
theorem act_map_simplexOfFamily (f : ∀ d', (d ⟶ d') → X.carrier.obj d' → Y.carrier.obj d')
    (hf : ∀ {d' d'' : SimplexCategoryᵒᵖ} (θ : d' ⟶ d'') (φ : d ⟶ d') (x : X.carrier.obj d'),
      f d'' (φ ≫ θ) (X.carrier.map θ x) = Y.carrier.map θ (f d' φ x))
    (hcore : ∀ x : X.carrier _⦋0⦌,
      f d (𝟙 d) (X.carrier.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x) ∈
        (core Y.carrier).obj d) {d' : SimplexCategoryᵒᵖ} (φ : d ⟶ d') (x : X.carrier.obj d') :
    act ((sHom X Y).map φ (simplexOfFamily f hf hcore)) x = f d' φ x := by
  change f d' (φ ≫ 𝟙 d') x = f d' φ x
  rw [Category.comp_id]

end CatObj

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The infinity-category of cones over a diagram as an object of infinity-categories. -/
noncomputable def coneApex : CatObj.{u} :=
  (⟨coneLim p, coneLim.quasicategory p⟩ : SSet.QCat.{u})

/-- The infinity-category of cones over a diagram as a vertex of the infinity-category of
infinity-categories. -/
noncomputable def coneVertex : CatInfty.{u} _⦋0⦌ :=
  CoherentNerve.vertexOf (coneApex p)

/-- The universal strict cone: the values of the universal cone at the paths from the new least
element. -/
noncomputable def coneStrictCone : StrictCone p (coneApex p) where
  app {e} σ j {d} s := CatObj.simplexOfFamily
    (fun d' φ x => (coneUniv p).leg σ j (BotStages.ofChain ((Chains _ _).map φ s)) x)
    (fun {d' d''} θ φ x => by
      rw [Functor.map_comp_apply, BotStages.ofChain_map]
      exact (coneUniv p).leg_map σ j θ _ x)
    fun x => (coneUniv p).leg_mem_core σ j _ x
  app_map {e} σ j {d d'} θ s := by
    refine CatObj.ext_act fun d'' φ x => (CatObj.act_map_simplexOfFamily _ _ _ φ x).trans
      (Eq.trans ?_ (congrArg (CatObj.act · x) (Functor.map_comp_apply (sHom _ _) θ φ _)))
    refine Eq.trans ?_ (CatObj.act_map_simplexOfFamily _ _ _ (θ ≫ φ) x).symm
    rw [Functor.map_comp_apply]
  app_comp {e} σ i j {d} s w := by
    refine CatObj.ext_act fun d' φ x => (CatObj.act_map_simplexOfFamily _ _ _ φ x).trans
      (Eq.trans ?_ (congrArg (CatObj.act · x) (sComp_map φ _ _)).symm)
    refine Eq.trans ?_ ((CatObj.act_sComp _ _ _).trans (congrArg (CatObj.act _)
      (CatObj.act_map_simplexOfFamily _ _ _ φ x))).symm
    refine Eq.trans ?_ (congrArg (CatObj.act · _)
      (NatTrans.naturality_apply ((simplexValue p σ).map ⟨i⟩ ⟨j⟩) φ w))
    refine Eq.trans ?_ ((coneUniv p).leg_comp σ i j _ _ x)
    exact congrArg (fun v => (coneUniv p).leg σ j v x)
      (BotStages.ext (fun _ => rfl) fun _ => rfl)
  app_push {e e'} φ σ j {d} s := by
    have key : ∀ {Y Y' : CatObj.{u}} {w : (sHom (coneApex p) Y).obj d}
        {w' : (sHom (coneApex p) Y').obj d}, Y = Y' →
        (∀ (d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d') (x : (coneApex p).carrier.obj d'),
          (⟨Y, CatObj.act ((sHom _ _).map θ w) x⟩ : Σ Z : CatObj.{u}, Z.carrier.obj d') =
            ⟨Y', CatObj.act ((sHom _ _).map θ w') x⟩) →
        (⟨Y, w⟩ : Σ b : CatObj.{u}, (sHom (coneApex p) b).obj d) = ⟨Y', w'⟩ := by
      rintro Y _ w w' rfl h
      exact congrArg (Sigma.mk Y) (CatObj.ext_act fun d' θ x => CatObj.eq_of_sigma_eq (h d' θ x))
    refine key ((congrArg (fun F => F.obj ⟨j⟩) (simplexValue_map p φ σ)).trans rfl)
      fun d' θ x => ?_
    refine (congrArg (fun z => (⟨_, z⟩ : Σ Z : CatObj.{u}, Z.carrier.obj d'))
      (CatObj.act_map_simplexOfFamily _ _ _ θ x)).trans (Eq.trans ?_
        (congrArg (fun z => (⟨_, z⟩ : Σ Z : CatObj.{u}, Z.carrier.obj d'))
          (CatObj.act_map_simplexOfFamily _ _ _ θ x)).symm)
    refine ((coneUniv p).leg_push φ σ j _ x).trans ((coneUniv p).leg_congr rfl ?_ x)
    exact BotStages.sigma_ext rfl (fun _ => rfl) fun _ => rfl

end InfinityCat
