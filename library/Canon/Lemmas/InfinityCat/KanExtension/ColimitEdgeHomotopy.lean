import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdgeNerve

/-!
# Homotopies between colimit cones

Let a homotopy of maps on the nerve of a category `J` to the source of a coCartesian fibration
over the nerve of a category restrict along a cone in `J` at both ends to colimit cones.  If its
components on the index category are coCartesian, so is its component at the apex (Lurie, *Higher
topos theory*, Proposition 4.3.1.9).

## Main results

* `InfinityCat.NerveCone.isCoCartesianEdge_component_apex`
-/

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.NerveCone

/-- The two times, as a category in any universe. -/
def Times : Type u := ULift.{u} (Fin 2)

/-- A time. -/
def Times.mk (i : Fin 2) : Times.{u} := ULift.up i

/-- The value of a time. -/
def Times.val (t : Times.{u}) : Fin 2 := ULift.down t

instance : Category.{0} Times.{u} :=
  inferInstanceAs (Category.{0} (InducedCategory (Fin 2) Times.val.{u}))

/-- Chains of times as simplices of the interval. -/
def timesChains : nerve Times.{u} ⟶ (Δ[1] : SSet.{u}) where
  app d := ↾fun y ↦ stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun i ↦ ((y : ComposableArrows Times.{u} d.unop.len).obj i).val, fun _ _ h ↦
      leOfHom ((y : ComposableArrows Times.{u} d.unop.len).map (homOfLE h)).hom⟩)
  naturality _ _ _ := rfl

variable {K J D : Type u} [Category.{0} K] [Category.{0} J] [Category.{0} D] {X : SSet.{u}}
  {p : X ⟶ nerve D}

/-- **A homotopy between colimit cones is coCartesian at the apex** when it is so on the index
category. -/
theorem isCoCartesianEdge_component_apex (hp : IsCoCartesianFibration p)
    (Γ : Join K (Fin 1) ⥤ J) (H : nerve J ⊗ Δ[1] ⟶ X)
    (h₀ : IsColimitOver p (nerveMap Γ ≫ ι₀ ≫ H)) (h₁ : IsColimitOver p (nerveMap Γ ≫ ι₁ ≫ H))
    (hleft : ∀ k : K, IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (Γ.obj (.left k)))) (𝟙 Δ[1]) ≫ H))) :
    IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (Γ.obj (.right 0)))) (𝟙 Δ[1]) ≫ H)) := by
  let F : nerve (J × Times.{u}) ⟶ X :=
    lift (nerveMap (CategoryTheory.Prod.fst J Times.{u}))
      (nerveMap (CategoryTheory.Prod.snd J Times.{u}) ≫ timesChains) ≫ H
  let t : (Times.mk 0) ⟶ ⟨1⟩ := InducedCategory.homMk (homOfLE (Fin.zero_le _))
  let τ : Γ ⋙ Prod.sectL J (Times.mk 0) ⟶ Γ ⋙ Prod.sectL J (Times.mk 1) :=
    { app := fun z ↦ (𝟙 _, t)
      naturality := fun z z' f ↦ Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        (InducedCategory.hom_ext (Subsingleton.elim _ _)) }
  have hcomp : ∀ z, F.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app z)) = SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (Γ.obj z))) (𝟙 Δ[1]) ≫ H) := fun z ↦ by
    refine congrArg (H.app (op ⦋1⦌)) (Prod.ext ?_ (stdSimplex.ext _ _ fun i ↦ ?_))
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · fin_cases i <;> rfl
  have h := isCoCartesianEdge_app_apex τ hp F
    (Eq.mp (congrArg (IsColimitOver p) ?_) h₀) (Eq.mp (congrArg (IsColimitOver p) ?_) h₁)
    fun k ↦ (congrArg (IsCoCartesianEdge p) (hcomp (.left k))).mpr (hleft k)
  · exact (congrArg (IsCoCartesianEdge p) (hcomp (.right 0))).mp h
  · refine congrArg (· ≫ H) ?_ |>.trans (Category.assoc _ _ _) |>.symm |>.trans
      (Category.assoc _ _ _) |>.symm
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · ext d x
      rfl
    · ext d x
      exact stdSimplex.ext _ _ fun i ↦ rfl
  · refine congrArg (· ≫ H) ?_ |>.trans (Category.assoc _ _ _) |>.symm |>.trans
      (Category.assoc _ _ _) |>.symm
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · ext d x
      rfl
    · ext d x
      exact stdSimplex.ext _ _ fun i ↦ rfl

end InfinityCat.NerveCone
