import Canon.InfinityFoundations.CoCartesianFibrationCategory
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.InfinityCat.StronglyFinalFibre
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The points of a simplicial set over a nerve with a morphism to an object

For `X` over the nerve of `I` the simplices of `X` with a cocone from their chain to `a` form a
simplicial set `X ×_{N I} N(I/a)`, functorial in `a`.  When `X` is a left fibration it is weakly
equivalent to the fibre over `a`, as `a` is terminal in `I/a`.

See more: Lurie, *Higher topos theory*, Section 3.2.5.

## Main definitions and results

* `InfinityCat.DiagramRectification.overPointsFunctor`: the diagram `a ↦ X ×_{N I} N(I/a)`.
* `InfinityCat.DiagramRectification.fibreIncl`: the inclusion of the fibre.
* `InfinityCat.DiagramRectification.isWeakEquivalence_fibreIncl`: it is a weak equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityFoundations

noncomputable section

namespace InfinityCat.DiagramRectification

variable {I : Type u} [SmallCategory I]

/-- The map of nerves that forgets the morphism to `a`. -/
abbrev overForget (a : I) : (nerve (Over a) : SSet.{u}) ⟶ nerve I :=
  nerveMap (Over.forget a)

/-- The identity of `a`, as a vertex of the nerve of the objects over `a`. -/
abbrev overTop (a : I) : (nerve (Over a) : SSet.{u}) _⦋0⦌ :=
  nerveEquiv.symm (Over.mk (𝟙 a))

theorem isStronglyFinal_overTop (a : I) : IsStronglyFinal (overTop a) :=
  isStronglyFinal_nerve_of_isTerminal Over.mkIdTerminal

variable (X : Over (nerve I : SSet.{u}))

/-- Composing the morphisms to `a` with one out of `a`. -/
def overPointsMap {a b : I} (f : a ⟶ b) :
    (fibreProduct (overForget a) X : SSet.{u}) ⟶ fibreProduct (overForget b) X where
  app n := ↾fun p => ⟨(p.1.1, (nerveMap (Over.map f)).app n p.1.2), p.2⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (Prod.ext rfl (NatTrans.naturality_apply (nerveMap (Over.map f)) θ p.1.2))

/-- The diagram `a ↦ X ×_{N I} N(I/a)`. -/
def overPoints : I ⥤ SSet.{u} where
  obj a := fibreProduct (overForget a) X
  map f := overPointsMap X f
  map_id a := SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun p => by
    refine Subtype.ext (Prod.ext rfl ?_)
    exact congrArg (fun G : Over a ⥤ Over a => (nerveMap G).app n p.1.2) (Over.mapId_eq a)
  map_comp f g := SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun p => by
    refine Subtype.ext (Prod.ext rfl ?_)
    exact congrArg (fun G => (nerveMap G).app n p.1.2) (Over.mapComp_eq f g)

variable {X} in
/-- Points with a morphism to an object are equal when their two components are. -/
theorem overPoints_ext {a : I} {n : SimplexCategoryᵒᵖ} {p q : ((overPoints X).obj a).obj n}
    (h₁ : p.1.1 = q.1.1) (h₂ : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

variable {X} in
/-- A map over the nerve moves points with a morphism to an object. -/
def overPointsNat {Y : Over (nerve I : SSet.{u})} (f : X ⟶ Y) : overPoints X ⟶ overPoints Y where
  app a :=
    { app := fun n => ↾fun p => ⟨(f.left.app n p.1.1, p.1.2),
        show Y.hom.app n (f.left.app n p.1.1) = (overForget a).app n p.1.2 from
          (ConcreteCategory.congr_hom (congr_app (Over.w f) n) p.1.1).trans
            (show X.hom.app n p.1.1 = (overForget a).app n p.1.2 from p.2)⟩
      naturality := fun n m θ => ConcreteCategory.hom_ext _ _ fun p =>
        by refine Subtype.ext (Prod.ext ?_ ?_); exacts [NatTrans.naturality_apply f.left θ p.1.1, rfl] }
  naturality _ _ _ := rfl

/-- The diagrams of points with a morphism to an object. -/
def overPointsFunctor : Over (nerve I : SSet.{u}) ⥤ I ⥤ SSet.{u} where
  obj X := overPoints X
  map f := overPointsNat f
  map_id _ := NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => by refine overPoints_ext ?_ ?_ <;> rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => by refine overPoints_ext ?_ ?_ <;> rfl)

variable (a : I)

/-- A point over `a` has the identity of `a` as its morphism to `a`. -/
def fibreIncl :
    pullback X.hom (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve I) ⟶
      (overPoints X).obj a :=
  Subfunctor.lift (lift (pullback.fst _ _) (SSet.const (overTop a))) (by
    rintro n _ ⟨q, rfl⟩
    refine (ConcreteCategory.congr_hom (congr_app (pullback.condition (f := X.hom)
      (g := (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve I))) n) q).trans ?_
    rfl)

variable {X} in
/-- The inclusions of the fibres are natural. -/
theorem pullbackFibreMap_fibreIncl {Y : Over (nerve I : SSet.{u})} (f : X ⟶ Y) :
    pullbackFibreMap f.left (Over.w f) _ ≫ fibreIncl Y a =
      fibreIncl X a ≫ (overPointsNat f).app a := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun q => ?_
  refine overPoints_ext ?_ ?_
  swap
  · rfl
  exact ConcreteCategory.congr_hom (congr_app (pullbackFibreMap_fst f.left (Over.w f) _) n) q

variable {X}

/-- **The fibre of a left fibration is weakly equivalent to its points over the objects over
the vertex.** -/
theorem isWeakEquivalence_fibreIncl (hX : SSet.leftFibrations X.hom) :
    HigherCat.IsWeakEquivalence (fibreIncl X a) := by
  refine SSet.leftFibrations.isWeakEquivalence_of_isPullback_isStronglyFinal
    (leftFibrations_pullbackOver (overForget a) hX) (isStronglyFinal_overTop a)
    (IsPullback.of_right (v₁₁ := pullback.snd _ _)
      (h₁₂ := (fibreProduct (overForget a) X).ι ≫ fst _ _) ?_ ?_
      (isPullback_fibreProduct (overForget a) X))
  · rw [show (SSet.const (overTop a) : (Δ[0] : SSet.{u}) ⟶ _) ≫ overForget a =
      SSet.const (nerveEquiv.symm a) from (const_comp _ _).trans
        (congrArg SSet.const (ComposableArrows.ext₀ rfl))]
    exact IsPullback.of_hasPullback X.hom
      (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve I)
  · exact (comp_const _ _).symm

end InfinityCat.DiagramRectification

end
