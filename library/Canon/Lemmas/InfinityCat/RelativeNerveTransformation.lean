import Canon.Lemmas.InfinityCat.CoherentRetract
import Canon.Lemmas.InfinityCat.RelativeNerveArrows
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Natural transformations as strict families of arrows

A natural transformation of functors to the category underlying a simplicial category is a family
of strict arrows indexed by the constant diagram at a point.  Its cylinder, read over the nerve of
the source category, sends a chain to the chain of the functor on the product with an interval.

## Main definitions and results

* `CoherentNerve.StrictArrows.ofNatTrans α`, `CoherentNerve.transformationCylinder α`;
* `CoherentNerve.lift_zero_transformationCylinder`, `lift_one_transformationCylinder`;
* `CoherentNerve.transformationCylinder_app`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace CoherentNerve

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
  {I : Type (u + 1)} [SmallCategory I] {S T : I ⥤ C}

/-- A natural transformation, as strict arrows indexed by a point. -/
def StrictArrows.ofNatTrans (α : S ⟶ T) :
    StrictArrows S T ((Functor.const I).obj (Δ[0] : SSet.{u + 1})) where
  app i := SSet.const (ULift.up (homEquiv' _ _ (α.app i)))
  natural {i j} g d _ :=
    (sComp_constSimplex (S.map g) (α.app j) d).trans
      ((congrArg (constSimplex · d) (α.naturality g)).trans
        (sComp_constSimplex (α.app i) (T.map g) d).symm)

variable (I) in
/-- The nerve, as the relative nerve of the constant diagram at a point. -/
def pointSection : nerve I ⟶ relativeNerve ((Functor.const I).obj (Δ[0] : SSet.{u + 1})) where
  app d := ↾fun x => (show RelativeNerveSimplex _ d.unop from
    { chain := x
      family := fun k _ => SSet.stdSimplex.objEquiv.symm (SimplexCategory.const k ⦋0⦌ 0)
      compat := fun k l ψ θ => by
        have : Subsingleton ((Δ[0] : SSet.{u + 1}).obj (op l)) :=
          (SSet.stdSimplex.objEquiv (n := ⦋0⦌) (m := op l)).subsingleton
        exact this.elim _ _ })
  naturality _ _ _ := rfl

/-- It lies over the nerve. -/
theorem pointSection_proj :
    pointSection I ≫ relativeNerve.proj ((Functor.const I).obj (Δ[0] : SSet.{u + 1})) = 𝟙 _ :=
  rfl

/-- The cylinder of a natural transformation. -/
def transformationCylinder (α : S ⟶ T) : (Δ[1] : SSet.{u + 1}) ⊗ nerve I ⟶ SimplicialNerve C :=
  Δ[1] ◁ pointSection I ≫ (StrictArrows.ofNatTrans α).cylinder

variable (α : S ⟶ T)

/-- The cylinder starts at the source. -/
theorem lift_zero_transformationCylinder :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ transformationCylinder α =
      nerveToCoherent S := by
  have h := congrArg (pointSection I ≫ ·) (StrictArrows.ofNatTrans α).lift_zero_cylinder
  rw [← Category.assoc, ← Category.assoc, pointSection_proj, Category.id_comp] at h
  rw [transformationCylinder, ← Category.assoc, lift_whiskerLeft, Category.id_comp, ← h]
  refine congrArg (· ≫ _) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.comp_const]

/-- The cylinder ends at the target. -/
theorem lift_one_transformationCylinder :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ transformationCylinder α =
      nerveToCoherent T := by
  have h := congrArg (pointSection I ≫ ·) (StrictArrows.ofNatTrans α).lift_one_cylinder
  rw [← Category.assoc, ← Category.assoc, pointSection_proj, Category.id_comp] at h
  rw [transformationCylinder, ← Category.assoc, lift_whiskerLeft, Category.id_comp, ← h]
  refine congrArg (· ≫ _) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.comp_const]

/-- The cylinder sends a chain to that of the functor on the product with the interval. -/
theorem transformationCylinder_app {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u + 1}).obj d)
    (x : ComposableArrows I d.unop.len) :
    (transformationCylinder α).app d (t, x) = ofOrderFunctor (down.{u} _ ⋙
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor.prod' x ⋙
        Functor.uncurry.obj (ComposableArrows.mk₁ α)) := by
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' w => ?_
  have hab : a.down ≤ b.down := StrictArrows.down_le w
  have key : ∀ (s s' : Fin 2) (h : s ≤ s') {i j : I} (g : i ⟶ j)
      (z : s = 0 → s' = 1 → (((Functor.const I).obj (Δ[0] : SSet.{u + 1})).obj j).obj d'),
      (⟨_, _, (StrictArrows.ofNatTrans α).endApp s s' h g z⟩ :
          Σ X Y : C, (sHom X Y).obj d') =
        ⟨_, _, constSimplex ((Functor.uncurry.obj (ComposableArrows.mk₁ α)).map
          (X := (s, i)) (Y := (s', j)) (homOfLE h, g)) d'⟩ := by
    intro s s' h i j g z
    fin_cases s <;> fin_cases s'
    · exact congrArg (fun f => (⟨_, _, constSimplex f d'⟩ : Σ X Y : C, (sHom X Y).obj d'))
        (Category.id_comp (S.map g)).symm
    · refine congrArg (fun f => (⟨_, _, f⟩ : Σ X Y : C, (sHom X Y).obj d')) ?_
      exact (sComp_constSimplex (S.map g) (α.app j) d').trans
        (congrArg (constSimplex · d') (α.naturality g))
    · exact absurd h (by decide)
    · exact congrArg (fun f => (⟨_, _, constSimplex f d'⟩ : Σ X Y : C, (sHom X Y).obj d'))
        (Category.id_comp (T.map g)).symm
  refine (key (SSet.stdSimplex.asOrderHom t a.down) (SSet.stdSimplex.asOrderHom t b.down)
    ((SSet.stdSimplex.asOrderHom t).monotone hab) (x.map (homOfLE hab)) _).trans ?_
  exact congrArg (fun f => (⟨_, _, f⟩ : Σ X Y : C, (sHom X Y).obj d'))
    (constMap_app (down.{u} _ ⋙
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor.prod' x ⋙
        Functor.uncurry.obj (ComposableArrows.mk₁ α)) ⟨a⟩ ⟨b⟩
      (SimplicialThickening.Path.le (w.obj 0)) d' w).symm

end CoherentNerve

end
