import Canon.Lemmas.InfinityCat.Proofs.CoherentDiagramMaps
import Canon.Lemmas.InfinityCat.Proofs.LimitComparison
import Canon.Lemmas.InfinityCat.Proofs.TowerSectionsLimit

/-!
# Maps from a point into a tower with a cone

Let `G` be a functor from a thin category with an initial object `z` to the category underlying
a simplicial category with Kan mapping objects, and `F : ℕᵒᵖ ⥤ J` a tower in it.  If the maps
out of a vertex `x` into the tower map levelwise by weak equivalences to a tower of Kan fibrations
to whose limit the maps into `G z` map by a weak equivalence, then restriction from the diagram to
the tower is a weak equivalence of maps into the arrows out of `x`.

## Main results

* `CoherentNerve.isWeakEquivalence_tower_precomp`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet Limits HomotopicalAlgebra InfinityCat InfinityCat.LeftLocalization
open SSet.modelCategoryQuillen
open SSet.coneSlice (point homSpace)

noncomputable section

namespace CoherentNerve

open TowerSections (stage index top)

variable {J : Type} [SmallCategory J] [Quiver.IsThin J] (F : ℕᵒᵖ ⥤ J)

/-- The index of towers in the nerve of a category with a tower. -/
abbrev towerIncl : index.{v} ⟶ nerve (AsSmall.{v} J) :=
  nerveMap (AsSmall.down ⋙ F ⋙ AsSmall.up)

/-- A stage of the index in the universe of the nerve. -/
def stageUnlift (m : ℕ) : (stage.{max u v} m : SSet.{max u v}) ⟶
    SSet.uliftFunctor.{max u v, v}.obj (stage.{v} m : SSet.{v}) where
  app d := ↾fun y => ULift.up
    (⟨(y.1 : ComposableArrows (AsSmall.{max u v} ℕᵒᵖ) d.unop.len) ⋙ AsSmall.down ⋙ AsSmall.up,
      (TowerSections.mem_stage_iff _ m).2 ((TowerSections.mem_stage_iff y.1 m).1 y.2)⟩ :
      (stage.{v} m : SSet.{v}).obj d)
  naturality _ _ _ := rfl

omit [Quiver.IsThin J] in
/-- The stage in the nerve of the category, in the universe of the nerve. -/
theorem stageUnlift_comp (m : ℕ) :
    stageUnlift.{v, u} m ≫ SSet.uliftFunctor.map ((stage.{v} m).ι ≫ towerIncl.{v} F) =
      ((stage.{max u v} m).ι ≫ towerIncl.{max u v} F) ≫ nerveUnlift.{v, u} := by
  ext d y
  exact ULift.ext _ _ (by rfl)

omit [Quiver.IsThin J] in
/-- The value at a number is under its stage. -/
theorem isUnder_stage (m : ℕ) :
    IsUnder ((stage.{v} m).ι ≫ towerIncl.{v} F) (F.obj (op m)) := fun σ j =>
  ⟨F.map ((homOfLE ((TowerSections.number_le
    ((σ.1 : ComposableArrows (AsSmall.{v} ℕᵒᵖ) _).map (homOfLE (Fin.zero_le j)))).trans
      ((TowerSections.mem_stage_iff σ.1 m).1 σ.2))).op :)⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  [∀ X Y : C, KanComplex (sHom X Y)] (G : J ⥤ C) (x : (SimplicialNerve C) _⦋0⦌)

/-- **A tower with a cone.** If the maps out of `x` into the tower map levelwise by weak
equivalences to a tower of Kan fibrations with the maps into `G z` weakly equivalent to its limit,
then restriction to the tower is a weak equivalence of maps into the arrows out of `x`. -/
theorem isWeakEquivalence_tower_precomp {z : J} (hz : IsInitial z) {Y : ℕᵒᵖ ⥤ SSet.{v}}
    (hY : ∀ m, KanComplex (Y.obj m))
    (hp : ∀ m : ℕ, Fibration (Y.map (homOfLE (Nat.le_succ m)).op))
    (ε : ∀ m : ℕᵒᵖ, sHom (point x) (G.obj (F.obj m)) ⟶ Y.obj m)
    (hε : ∀ {m n : ℕᵒᵖ} (f : m ⟶ n),
      eHomWhiskerLeft SSet (point x) (G.map (F.map f)) ≫ ε n = ε m ≫ Y.map f)
    (hεw : ∀ m, HigherCat.IsWeakEquivalence (ε m)) {c : Cone Y} (hc : IsLimit c)
    (β : sHom (point x) (G.obj z) ⟶ c.pt)
    (hβ : ∀ m, β ≫ c.π.app m = eHomWhiskerLeft SSet (point x) (G.map (hz.to (F.obj m))) ≫ ε m)
    (hβw : HigherCat.IsWeakEquivalence β)
    (g : index.{max u v} ⟶ SimplicialNerve C) (hg : towerIncl F ≫ liftedDiagram G = g) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (towerIncl F) hg (sliceEnd x) :
      mapOver (liftedDiagram G) (sliceEnd x) ⟶ mapOver g (sliceEnd x)) := by
  subst hg
  have hW := leftFibrations_sliceEnd x
  have := kanComplex_homSpace x
  have hlift : ∀ {A A' : SSet.{v}} (f : A ⟶ A'), HigherCat.IsWeakEquivalence f →
      HigherCat.IsWeakEquivalence (SSet.uliftFunctor.{u, v}.map f) := fun f hf =>
    (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
      ((SSet.Ulift.isWeakEquivalence_map_iff f).2
        ((SSet.Ulift.isWeakEquivalence_iff_higherCat f).2 hf))
  -- all of the maps: the cone point
  have hall : IsUnder (𝟙 (nerve (AsSmall.{v} J))) z := fun _ _ => ⟨hz.to _⟩
  have eid : nerveUnlift.{v, u} ≫ SSet.uliftFunctor.map (𝟙 (nerve (AsSmall.{v} J))) =
      𝟙 _ ≫ nerveUnlift.{v, u} := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  let κ : homSpace x (diagramVertex G z) ⟶ mapOver (liftedDiagram G) (sliceEnd x) :=
    natMap G x eid z hall
  have hκ : HigherCat.IsWeakEquivalence κ := by
    have : Mono (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj z)) :
        (Δ[0] : SSet.{max u v}) ⟶ nerve (AsSmall.{max u v} J)) :=
      stdSimplex.isTerminalObj₀.mono_from _
    exact isWeakEquivalence_natMap_of_leftAnodyne G x eid hall
      (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj z))) (leftAnodyne_const_asSmall hz)
      (shapeVertex z) (Category.comp_id _) (shapeUnlift_comp_vertex z).symm (Category.comp_id _)
  -- the stages
  let L := SSet.uliftFunctor.{u, v}
  let h : index.{max u v} ⟶ SimplicialNerve C := towerIncl F ≫ liftedDiagram G
  let T := TowerSections.tower h (sliceEnd x)
  let Y' : ℕᵒᵖ ⥤ SSet.{max u v} :=
    { obj := fun m => homSpace x (diagramVertex G (F.obj m))
      map := fun f => whiskerArrow G x (F.map f)
      map_id := fun m => (congrArg (whiskerArrow G x) (F.map_id m)).trans
        (whiskerArrow_id G x _)
      map_comp := fun f f' => (congrArg (whiskerArrow G x) (F.map_comp f f')).trans
        (whiskerArrow_comp G x _ _) }
  let η : Y' ⟶ T :=
    { app := fun m => natMap G x (stageUnlift_comp F m.unop) (F.obj m) (isUnder_stage F m.unop)
      naturality := fun m n f => by
        have hf : n.unop ≤ m.unop := leOfHom f.unop
        have hn : IsUnder ((stage.{v} n.unop).ι ≫ towerIncl.{v} F) (F.obj m) := fun σ j =>
          ⟨F.map f ≫ (isUnder_stage F n.unop σ j).some⟩
        refine (natMap_of_hom G x (stageUnlift_comp F n.unop) (F.map f) hn
          (isUnder_stage F n.unop)).symm.trans ?_
        exact (natMap_restrict G x (stageUnlift_comp F m.unop) (isUnder_stage F m.unop)
          (stageUnlift_comp F n.unop) hn (Subcomplex.homOfLE (TowerSections.stage_mono hf)) rfl
          (Subcomplex.homOfLE (TowerSections.stage_mono hf)) (by rfl) rfl).symm }
  have hη : ∀ m, HigherCat.IsWeakEquivalence (η.app m) := fun ⟨m⟩ => by
    have := TowerSections.mono_top.{max u v} m
    refine isWeakEquivalence_natMap_of_leftAnodyne G x (stageUnlift_comp F m) (isUnder_stage F m)
      (SSet.yonedaEquiv.symm (top.{max u v} m)) (TowerSections.leftAnodyne_top m)
      (SSet.yonedaEquiv.symm (top.{v} m)) ?_ ?_ ?_
    · exact SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)
    · exact SSet.yonedaEquiv.injective (ULift.ext _ _ (Subtype.ext (ComposableArrows.ext₀ rfl)))
    · exact SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)
  let gY : Y' ⟶ Y ⋙ L :=
    { app := fun m => L.map (ε m)
      naturality := fun m n f => (L.map_comp _ _).symm.trans
        ((congrArg L.map (hε f)).trans (L.map_comp _ _)) }
  have : PreservesLimitsOfShape ℕᵒᵖ L :=
    inferInstanceAs (PreservesLimitsOfShape ℕᵒᵖ
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{u, v}))
  let s : Cone Y' :=
    { pt := homSpace x (diagramVertex G z)
      π :=
        { app := fun m => whiskerArrow G x (hz.to (F.obj m))
          naturality := fun m n f => by
            refine (Category.id_comp _).trans ?_
            exact (congrArg (whiskerArrow G x) (hz.hom_ext _ _)).trans
              (whiskerArrow_comp G x (hz.to (F.obj m)) (F.map f)) } }
  let γ := κ ≫ mapOver.precomp (towerIncl F) rfl (sliceEnd x)
  suffices hγ : HigherCat.IsWeakEquivalence γ from HigherCat.IsWeakEquivalence.of_comp_left hκ hγ
  refine InfinityCat.isWeakEquivalence_limit_of_span gY η (fun _ => inferInstance)
    (Canon.isInjectivelyFibrant_of_fibrations
      (fun m => (SSet.Ulift.kanComplex_iff.{u} _).2 (hY m))
      fun m => @SSet.Ulift.fibration_map.{u, v} _ _ _ (hp m))
    (Canon.isInjectivelyFibrant_of_fibrations (TowerSections.kanComplex_tower hW)
      (TowerSections.fibration_tower hW))
    (fun m => hlift _ (hεw m)) hη s (isLimitOfPreserves L hc)
    (TowerSections.isLimitCone h (sliceEnd x)) (L.map β)
    (fun m => (L.map_comp _ _).symm.trans
      ((congrArg L.map (hβ m)).trans (L.map_comp _ _))) (hlift _ hβw) γ fun m => ?_
  have hn : IsUnder ((stage.{v} m.unop).ι ≫ towerIncl.{v} F) z := fun _ _ => ⟨hz.to _⟩
  refine Eq.trans ?_ (natMap_of_hom G x (stageUnlift_comp F m.unop) (hz.to (F.obj m)) hn
    (isUnder_stage F m.unop))
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans (congrArg (κ ≫ ·) ?_) (natMap_restrict G x eid hall
    (stageUnlift_comp F m.unop) hn ((stage.{v} m.unop).ι ≫ towerIncl.{v} F) (Category.comp_id _)
    ((stage.{max u v} m.unop).ι ≫ towerIncl.{max u v} F) (stageUnlift_comp F m.unop).symm
    (Category.comp_id _))
  exact SSet.ArrowRetraction.precomp_comp (sliceEnd x) (towerIncl F) rfl (stage m.unop).ι rfl

end CoherentNerve

end
