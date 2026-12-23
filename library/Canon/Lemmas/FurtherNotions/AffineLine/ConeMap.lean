import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.FurtherNotions.AffineLine.Line
import Canon.Lemmas.FurtherNotions.AffineLine.PushToStar

/-!
# Elements of a family of algebras over a constant one, as edges of the affine line

For a family of simplicial algebras with maps to a constant one, the elements of the members give
edges of the affine line, from themselves to their images.

## Main definitions and results

* `FurtherNotions.coneMap τ`: the edges.
* `FurtherNotions.coneMap_proj`: they lie over the maps of the algebras.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat CoherentNerve DerivedGeometry InfinityFoundations
open FurtherTheory.AnimatedEquivalence (animatedValue)
open InfinityCat.Monadicity (valueIncl nerveMapNat)
open InfinityCat.RelativeLocalization (nerveDownIso liftFunctor)
open Export (relativeNerve)

noncomputable section

namespace FurtherNotions

section

variable {A A' : Type (u + 1)} [Category.{u} A] [Category.{u} A'] {P : A ⥤ A'} {Z : A'}
  (τ : P ⟶ (Functor.const A).obj Z)

/-- The chains of a cone are those of the transformation. -/
theorem nerveHomotopy_eq :
    (nerveDownIso A).hom ▷ Δ[1] ≫ nerveHomotopy τ =
      chainProd ≫ nerveMap (liftFunctor (collapse A)) ≫ nerveMap (liftFunctor (coneDiagram τ)) ≫
        (nerveDownIso A').hom := by
  have h : nerveHomotopy τ = (show nerve A ⊗ Δ[1] ⟶ nerve A' from
    { app := fun n => ↾fun σt =>
        ((SimplexCategory.toCat.map (stdSimplex.objEquiv σt.2)).toFunctor.prod' σt.1) ⋙
          collapse A ⋙ coneDiagram τ
      naturality := fun _ _ _ => rfl }) := by
    ext n x
    exact congrArg (fun H => _ ⋙ H) (collapse_coneDiagram τ).symm
  rw [h]
  rfl

end

variable {k : Type u} [CommRing k]

section

variable {A : Type (u + 1)} [Category.{u} A] {P : A ⥤ SimplicialObject (CommAlgCat.{u} k)}
  {Z : SimplicialObject (CommAlgCat.{u} k)} (τ : P ⟶ (Functor.const A).obj Z)

/-- The elements of the algebras of a cone. -/
abbrev coneElements : ULiftHom.{u + 1} (WithTerminal A) ⥤ SSet.{u + 1} :=
  liftFunctor (coneDiagram τ) ⋙ elementSpaces k

/-- The elements of a family of algebras with a map to a constant one, as edges of the line. -/
def coneMap : relativeNerve (baseDiagram (coneElements τ)) ⊗ Δ[1] ⟶ (affineLine k).points :=
  pushToStar (coneElements τ) ≫ reindex (liftFunctor (coneDiagram τ)) (elementSpaces k) ≫
    elementsMap k

/-- These edges lie over the maps of the algebras. -/
theorem coneMap_proj : coneMap τ ≫ (affineLine k).proj =
    (relativeNerve.proj _ ≫ (nerveDownIso A).hom) ▷ Δ[1] ≫ nerveHomotopy τ ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k := by
  rw [comp_whiskerRight, Category.assoc, ← Category.assoc (_ ▷ Δ[1]) (nerveHomotopy τ),
    nerveHomotopy_eq, coneMap, Category.assoc, Category.assoc, elementsMap_proj]
  rfl

variable (a : A)

/-- The elements of one member of the family, in the relative nerve. -/
def memberIncl : (elementSpaces k).obj (ULiftHom.up.obj (P.obj a)) ⟶
    relativeNerve (baseDiagram (coneElements τ)) :=
  valueIncl (baseDiagram (coneElements τ)) (ULiftHom.up.obj a)

/-- The edges of the elements of one member of the family. -/
def coneEdges : (Δ[1] : SSet.{u + 1}) ⊗ (elementSpaces k).obj (ULiftHom.up.obj (P.obj a)) ⟶
    (affineLine k).points :=
  (β_ _ _).hom ≫ memberIncl τ a ▷ Δ[1] ≫ coneMap τ

/-- The edges lie over the map of the algebra. -/
theorem coneEdges_proj : coneEdges τ a ≫ (affineLine k).proj =
    fst _ _ ≫ lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌)) ≫ (β_ _ _).hom ≫
      nerveHomotopy τ ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k := by
  have e : memberIncl τ a ≫ relativeNerve.proj _ ≫ (nerveDownIso A).hom =
      SSet.const (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (nerveDownIso A).hom)
      (Monadicity.valueIncl_proj _)).trans (const_comp _ _))
  have h : (β_ _ _).hom ≫ memberIncl τ a ▷ Δ[1] ≫
      (relativeNerve.proj _ ≫ (nerveDownIso A).hom) ▷ Δ[1] =
        fst _ _ ≫ lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌)) ≫
          (β_ _ _).hom := by
    rw [← comp_whiskerRight, e]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, braiding_hom_fst,
        lift_snd]
      exact (comp_const _ _).trans (comp_const _ _).symm
    · simp
  have h' := congrArg (· ≫ nerveHomotopy τ ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k) h
  simp only [Category.assoc] at h'
  rw [coneEdges, Category.assoc, Category.assoc, coneMap_proj]
  exact h'

/-- The edges start at the elements. -/
theorem lift_zero_coneEdges :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ coneEdges τ a =
      elementsFibre (P.obj a) ≫ pullback.fst _ _ := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ coneEdges τ a =
      ι₀ ≫ memberIncl τ a ▷ Δ[1] ≫ coneMap τ := by
    rw [coneEdges, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  have h' := congrArg (· ≫ reindex (liftFunctor (coneDiagram τ)) (elementSpaces k) ≫ elementsMap k)
    (ι₀_valueIncl_pushToStar (coneElements τ) a)
  simp only [Category.assoc] at h'
  refine h.trans (h'.trans (Eq.trans ?_ (elementsFibre_fst (P.obj a)).symm))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ elementsMap k)
    (valueIncl_reindex (liftFunctor (coneDiagram τ)) (elementSpaces k) _))

/-- The edges end at the images of the elements. -/
theorem lift_one_coneEdges :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ coneEdges τ a =
      (elementSpaces k).map (ULiftHom.up.map (τ.app a)) ≫ elementsFibre Z ≫ pullback.fst _ _ := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ coneEdges τ a =
      memberIncl τ a ≫ starValue (coneElements τ) ≫ valueIncl (coneElements τ) _ ≫
        reindex (liftFunctor (coneDiagram τ)) (elementSpaces k) ≫ elementsMap k := by
    rw [← reassoc_of% ι₁_pushToStar, ← coneMap, ← ι₁_comp_assoc, coneEdges, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  refine h.trans ?_
  rw [reassoc_of% valueIncl_reindex, elementsFibre_fst]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (valueIncl_starValue (coneElements τ) a))

end

end FurtherNotions
