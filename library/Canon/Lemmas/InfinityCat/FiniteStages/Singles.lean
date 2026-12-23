import Canon.Lemmas.CobordismProgram.Bisimplicial.DiagonalMono
import Canon.Lemmas.HigherCat.SigmaWeakEquivalence
import Canon.Lemmas.InfinityCat.FiniteStages.Column

/-!
# Values at single indices

For a functor `H` on formal coproducts with values in simplicial sets, the coproduct over the
indices of a formal coproduct of the values at the single members is natural and maps to the
value.  For the nerves of finite stages, this map is, in each degree of the nerves, the inclusion
of the chains with constant indices into all chains.

## Main definitions

* `InfinityCat.FiniteStages.singles`, `InfinityCat.FiniteStages.singlesι`
* `InfinityCat.FiniteStages.singleValues`, `InfinityCat.FiniteStages.values`,
  `InfinityCat.FiniteStages.singleValuesι`
* `InfinityCat.FiniteStages.isIso_singleChains`, `InfinityCat.FiniteStages.isIso_allChains`
-/

universe u v w

open CategoryTheory Limits Simplicial Opposite CobordismProgram.Bisimplicial

noncomputable section

namespace InfinityCat.FiniteStages

variable {C : Type v} [Category.{w} C]

/-- A member of a formal coproduct. -/
abbrev single (X : FormalCoproduct.{u} C) (σ : X.I) : FormalCoproduct.{u} C :=
  restrict X fun _ : PUnit.{u + 1} => σ

theorem restrictHom_id (X : FormalCoproduct.{u} C) {ι : Type u} (s : ι → X.I) :
    restrictHom (𝟙 X) s = 𝟙 (restrict X s) :=
  rfl

theorem restrictHom_comp {X Y Z : FormalCoproduct.{u} C} (f : X ⟶ Y) (g : Y ⟶ Z) {ι : Type u}
    (s : ι → X.I) : restrictHom (f ≫ g) s = restrictHom f s ≫ restrictHom g (f.f ∘ s) :=
  rfl

/-- The coproducts of the values at the members. -/
def singles (H : FormalCoproduct.{u} C ⥤ SSet.{u}) : FormalCoproduct.{u} C ⥤ SSet.{u} where
  obj X := HigherCat.sigmaSSet fun σ : X.I => H.obj (single X σ)
  map {X Y} f := HigherCat.sigmaDesc fun σ =>
    H.map (restrictHom f _) ≫ HigherCat.sigmaInj (fun τ : Y.I => H.obj (single Y τ)) (f.f σ)
  map_id X := by
    ext n ⟨σ, x⟩
    exact congrArg (Sigma.mk σ) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (H.map_id (single X σ)) n) x)
  map_comp f g := by
    ext n ⟨σ, x⟩
    exact congrArg (Sigma.mk _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (H.map_comp (restrictHom f fun _ : PUnit.{u + 1} => σ)
        (restrictHom g _)) n) x)

/-- The map from the coproduct of the values at the members to the value. -/
def singlesι (H : FormalCoproduct.{u} C ⥤ SSet.{u}) : singles H ⟶ H where
  app X := HigherCat.sigmaDesc fun σ => H.map (restrictι X _)
  naturality X Y f := by
    ext n ⟨σ, x⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (((H.map_comp (restrictHom f fun _ : PUnit.{u + 1} => σ) (restrictι Y _)).symm.trans
        (congrArg H.map (restrictHom_ι f _))).trans (H.map_comp _ f)) n) x

/-- A map of functors acts on the coproducts of the values at the members. -/
def singlesMap {H H' : FormalCoproduct.{u} C ⥤ SSet.{u}} (α : H ⟶ H') : singles H ⟶ singles H' where
  app X := HigherCat.sigmaMap fun σ => α.app (single X σ)
  naturality X Y f := by
    ext n ⟨σ, x⟩
    exact congrArg (Sigma.mk (f.f σ)) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (α.naturality (restrictHom f fun _ : PUnit.{u + 1} => σ)) n) x)

theorem singlesMap_ι {H H' : FormalCoproduct.{u} C ⥤ SSet.{u}} (α : H ⟶ H') :
    singlesMap α ≫ singlesι H' = singlesι H ≫ α := by
  ext X n ⟨σ, x⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (α.naturality (restrictι X fun _ : PUnit.{u + 1} => σ)) n) x).symm

variable (G : FormalCoproduct.{u} C ⥤ Type u) (𝕏 : SimplexCategoryᵒᵖ ⥤ FormalCoproduct.{u} C)

/-- The values of a functor on a simplicial formal coproduct. -/
abbrev values : SSet.{u} :=
  𝕏 ⋙ G

/-- The values at the single members of a simplicial formal coproduct. -/
def singleValues : SSet.{u} where
  obj n := Σ σ : (𝕏.obj n).I, G.obj (single (𝕏.obj n) σ)
  map θ := ↾fun d => ⟨(𝕏.map θ).f d.1, G.map (restrictHom (𝕏.map θ) _) d.2⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    rw [𝕏.map_id]
    exact congrArg (Sigma.mk d.1) (Functor.map_id_apply G _ d.2)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    rw [𝕏.map_comp]
    exact congrArg (Sigma.mk _) (map_restrictHom_comp G (𝕏.map θ) (𝕏.map θ') _ d.2)

/-- The map to the values. -/
def singleValuesι : singleValues G 𝕏 ⟶ values G 𝕏 where
  app n := ↾fun d => G.map (restrictι (𝕏.obj n) _) d.2
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    exact ((Functor.map_comp_apply G _ _ d.2).symm.trans
      (congrArg (fun h => G.map h d.2) (restrictHom_ι (𝕏.map θ) _))).trans
      (Functor.map_comp_apply G _ (𝕏.map θ) d.2)

variable (r : SimplexCategoryᵒᵖ)

/-- The map from the chains at the members to the chains with constant indices. -/
def singleChains : ((𝕏 ⋙ singles (stagesNerve G)).flip.obj r : SSet.{u}) ⟶
    HigherCat.sigmaSSet fun c : ComposableArrows Arity.{u} r.unop.len => diagColumn G 𝕏 c where
  app n := ↾fun d => ⟨(toChainData G d.2).1, d.1, (toChainData G d.2).2.2⟩
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    exact congrArg (fun t => (⟨t.1, (𝕏.map θ).f d.1, t.2.2⟩ :
      Σ c : ComposableArrows Arity.{u} r.unop.len, (diagColumn G 𝕏 c).obj m))
      (toChainData_push G (restrictHom (𝕏.map θ) fun _ : PUnit.{u + 1} => d.1) d.2)

/-- The map from the chains to their data. -/
def allChains : ((𝕏 ⋙ stagesNerve G).flip.obj r : SSet.{u}) ⟶
    HigherCat.sigmaSSet fun c : ComposableArrows Arity.{u} r.unop.len => column G 𝕏 c where
  app n := ↾fun e => toChainData G e
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    exact toChainData_push G (𝕏.map θ) e

instance isIso_singleChains : IsIso (singleChains G 𝕏 r) := by
  have : ∀ n, IsIso ((singleChains G 𝕏 r).app n) := fun n =>
    (CategoryTheory.isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun y => ⟨y.2.1, (chainEquiv G (single (𝕏.obj n) y.2.1) r.unop.len).symm
          ⟨y.1, fun _ => PUnit.unit, y.2.2⟩⟩,
        fun d => congrArg (Sigma.mk d.1)
          ((chainEquiv G (single (𝕏.obj n) d.1) r.unop.len).left_inv d.2),
        fun y => congrArg (fun t : Σ c : ComposableArrows Arity.{u} r.unop.len,
            ChainData G c (single (𝕏.obj n) y.2.1) => (⟨t.1, y.2.1, t.2.2⟩ :
          Σ c : ComposableArrows Arity.{u} r.unop.len, (diagColumn G 𝕏 c).obj n))
          ((chainEquiv G (single (𝕏.obj n) y.2.1) r.unop.len).right_inv
            ⟨y.1, fun _ => PUnit.unit, y.2.2⟩)⟩)
  exact NatIso.isIso_of_isIso_app _

instance isIso_allChains : IsIso (allChains G 𝕏 r) := by
  have : ∀ n, IsIso ((allChains G 𝕏 r).app n) := fun n =>
    (CategoryTheory.isIso_iff_bijective _).2 (chainEquiv G (𝕏.obj n) r.unop.len).bijective
  exact NatIso.isIso_of_isIso_app _

theorem singleChains_incl :
    singleChains G 𝕏 r ≫ HigherCat.sigmaMap (fun c => diagColumnIncl G 𝕏 c) =
      ((flipFunctor _ _ _).map (Functor.whiskerLeft 𝕏 (singlesι (stagesNerve G)))).app r ≫
        allChains G 𝕏 r := by
  ext n d
  refine Eq.trans ?_ (toChainData_push G (restrictι (𝕏.obj n) fun _ : PUnit.{u + 1} => d.1) d.2).symm
  exact congrArg (fun u => (⟨(toChainData G d.2).1, fun _ => d.1, u⟩ :
    Σ c : ComposableArrows Arity.{u} r.unop.len, ChainData G c (𝕏.obj n)))
    (Functor.map_id_apply G _ _).symm

end InfinityCat.FiniteStages
