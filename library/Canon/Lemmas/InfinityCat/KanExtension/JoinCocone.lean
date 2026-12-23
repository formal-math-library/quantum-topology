import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdgeNerve
import Canon.Lemmas.InfinityCat.NFinIsofibration

/-!
# Functors on a join with a point and cocones

A functor on the join of a category with a point is a functor on the category with a cocone.

## Main definitions and results

* `InfinityCat.NerveCone.coconeOfJoin`, `InfinityCat.NerveCone.coneOfCocone`
* `InfinityCat.NerveCone.isCoCartesianEdge_of_isColimitOver`: an arrow out of the apex of a colimit
  cone is coCartesian if the cone stays a colimit cone when it is composed with the arrow.
-/

universe u

open CategoryTheory Simplicial SSet Opposite

noncomputable section

namespace InfinityCat.NerveCone

section

variable {K A : Type*} [Category* K] [Category* A]

/-- The cocone of a functor on a join with a point. -/
def coconeOfJoin (Γ : Join K (Fin 1) ⥤ A) :
    Join.inclLeft K (Fin 1) ⋙ Γ ⟶ (Functor.const K).obj (Γ.obj (Join.right 0)) where
  app a := Γ.map (Join.edge a 0)
  naturality _ _ _ := (Γ.map_comp _ _).symm.trans (Category.comp_id _).symm

/-- The functor on a join with a point of a cocone. -/
def coneOfCocone {F : K ⥤ A} {Y : A} (c : F ⟶ (Functor.const K).obj Y) : Join K (Fin 1) ⥤ A :=
  Join.mkFunctor F ((Functor.const (Fin 1)).obj Y)
    { app := fun a => c.app a.1
      naturality := fun _ _ f => c.naturality f.1 }

variable {Γ : Join K (Fin 1) ⥤ A} {F : K ⥤ A} {Y : A} {c : F ⟶ (Functor.const K).obj Y}

/-- A map of cocones as a transformation of functors on the join. -/
def toConeOfCocone (α : Join.inclLeft K (Fin 1) ⋙ Γ ⟶ F) (f : Γ.obj (Join.right 0) ⟶ Y)
    (h : ∀ a, Γ.map (Join.edge a 0) ≫ f = α.app a ≫ c.app a) : Γ ⟶ coneOfCocone c where
  app
    | .left a => α.app a
    | .right i => Γ.map ((Join.inclRight K (Fin 1)).map (homOfLE (Subsingleton.elim i 0).le)) ≫ f
  naturality x y g := by
    cases g with
    | left x y g => exact α.naturality g
    | right x y g =>
      refine (Γ.map_comp_assoc _ _ _).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
      exact congrArg (Γ.map · ≫ f) (ULift.ext _ _ (Subsingleton.elim _ _))
    | edge x y =>
      refine (Γ.map_comp_assoc _ _ _).symm.trans (Eq.trans ?_ (h x))
      exact congrArg (Γ.map · ≫ f) (Subsingleton.elim (α := PUnit) _ _)

theorem toConeOfCocone_app_right (α : Join.inclLeft K (Fin 1) ⋙ Γ ⟶ F)
    (f : Γ.obj (Join.right 0) ⟶ Y) (h : ∀ a, Γ.map (Join.edge a 0) ≫ f = α.app a ≫ c.app a) :
    (toConeOfCocone α f h).app (.right 0) = f :=
  (congrArg (· ≫ f) (Γ.map_id _)).trans (Category.id_comp f)

end

variable {K B D : Type u} [Category.{0} K] [Category.{0} B] [Category.{0} D] {X : SSet.{u}}
  {p : X ⟶ nerve D}

/-- Isomorphisms go to coCartesian edges. -/
theorem isCoCartesianEdge_app_of_isIso [InnerFibration p] (F : nerve B ⟶ X) {a b : B} (f : a ⟶ b)
    [IsIso f] : IsCoCartesianEdge p (F.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
  isCoCartesianEdge_of_invStruct p
    ((nerve.nonempty_invStruct_edgeMk f).map fun I ↦ (I.map F).ofEq rfl)

/-- **An arrow out of the apex of a colimit cone is coCartesian** if the cone stays a colimit cone
when it is composed with the arrow. -/
theorem isCoCartesianEdge_of_isColimitOver (hp : IsCoCartesianFibration p) (Γ : Join K (Fin 1) ⥤ B)
    {c : B} (f : Γ.obj (.right 0) ⟶ c) (F : nerve B ⟶ X) (h₀ : IsColimitOver p (nerveMap Γ ≫ F))
    (h₁ : IsColimitOver p
      (nerveMap (coneOfCocone (coconeOfJoin Γ ≫ (Functor.const K).map f)) ≫ F)) :
    IsCoCartesianEdge p (F.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have := hp.1
  have h := isCoCartesianEdge_app_apex (toConeOfCocone (Γ := Γ) (𝟙 _) f fun a ↦
    (Category.id_comp _).symm) hp F h₀ h₁ fun k ↦
      isCoCartesianEdge_app_of_isIso F (𝟙 (Γ.obj (.left k)))
  exact (congrArg (fun f ↦ IsCoCartesianEdge p (F.app _ (ComposableArrows.mk₁ f)))
    (toConeOfCocone_app_right _ _ _)).mp h

end InfinityCat.NerveCone
