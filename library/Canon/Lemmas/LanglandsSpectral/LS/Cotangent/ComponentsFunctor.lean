import Canon.Lemmas.InfinityCat.FibreTransports
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Types.Basic

/-!
# The functor of components of a left fibration over a category

The components of the fibres of a left fibration over the nerve of a category `C` form a functor
on `C`, by transport along the edges of the arrows, and a map of left fibrations gives a natural
transformation.

## Main definitions

* `LanglandsSpectral.componentsFunctor`: the functor, with `componentsMap`.

## Main results

* `LanglandsSpectral.componentsFunctor_map_mk`: its maps are the transports.
-/

universe v u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {C : Type u} [Category.{v} C]

/-- An object, as a vertex of the nerve. -/
abbrev objectVertex (x : C) : (nerve C : SSet.{max u v}) _⦋0⦌ := ComposableArrows.mk₀ x

/-- The class of the edge of an arrow. -/
abbrev arrowClass {x y : C} (f : x ⟶ y) :
    hoObj (objectVertex x) ⟶ hoObj (objectVertex y) :=
  edgeClass (nerve.edgeMk f)

/-- The class of an identity is one. -/
theorem arrowClass_id (x : C) : arrowClass (𝟙 x) = 𝟙 _ := by
  rw [arrowClass, nerve.edgeMk_id]
  exact Truncated.HomotopyCategory.homMk_id _

/-- The class of a composite is the composite. -/
theorem arrowClass_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    arrowClass (f ≫ g) = arrowClass f ≫ arrowClass g :=
  ((TwoCells.nonempty_compStruct_iff _ _ _).1
    ⟨Edge.CompStruct.mk (ComposableArrows.mk₂ f g) (nerve.δ₂_mk₂_eq f g) (nerve.δ₀_mk₂_eq f g)
      (nerve.δ₁_mk₂_eq f g)⟩).symm

/-- The fibre of a map to a nerve at an object. -/
abbrev objectFibre (D : Over (nerve C : SSet.{max u v})) (x : C) : SSet.{max u v} :=
  pullback D.hom (SSet.const (X := Δ[0]) (objectVertex x))

variable {D D' : Over (nerve C : SSet.{max u v})} (hD : leftFibrations D.hom)

/-- **The functor of components**: an arrow takes a component to that of a transport. -/
def componentsFunctor : C ⥤ Type (max u v) where
  obj x := π₀ (objectFibre D x)
  map {x y} f := ↾fun c =>
    π₀.mk (Transports.exists_right hD (arrowClass f) (π₀.mk_surjective c).choose).choose
  map_id x := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    have h := (Transports.exists_right hD (arrowClass (𝟙 x))
      (π₀.mk_surjective c).choose).choose_spec
    exact ((transports_id_iff hD).1 (arrowClass_id x ▸ h)).symm.trans
      (π₀.mk_surjective c).choose_spec
  map_comp {x y z} f g := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    let y₁ := (Transports.exists_right hD (arrowClass f) (π₀.mk_surjective c).choose).choose
    have h₁ : Transports (arrowClass f) (π₀.mk_surjective c).choose y₁ :=
      (Transports.exists_right hD (arrowClass f) (π₀.mk_surjective c).choose).choose_spec
    have h₂ := ((Transports.exists_right hD (arrowClass g)
      (π₀.mk_surjective (π₀.mk y₁)).choose).choose_spec).congr hD
      (π₀.mk_surjective _).choose_spec rfl
    exact (Transports.exists_right hD (arrowClass (f ≫ g))
      (π₀.mk_surjective c).choose).choose_spec.π₀_mk_eq hD
      ((arrowClass_comp f g).symm ▸ h₁.trans hD h₂)

/-- **The maps of the functor are the transports.** -/
theorem componentsFunctor_map_mk {x y : C} (f : x ⟶ y) {a : (objectFibre D x) _⦋0⦌}
    {b : (objectFibre D y) _⦋0⦌} (h : Transports (arrowClass f) a b) :
    (componentsFunctor hD).map f (π₀.mk a) = π₀.mk b :=
  ((Transports.exists_right hD (arrowClass f)
    (π₀.mk_surjective (π₀.mk a)).choose).choose_spec.congr hD
    (π₀.mk_surjective _).choose_spec rfl).π₀_mk_eq hD h

/-- A value of a map of the functor comes with a transport. -/
theorem exists_transports_of_map_eq {x y : C} (f : x ⟶ y) {a : (objectFibre D x) _⦋0⦌}
    {b : (objectFibre D y) _⦋0⦌} (h : (componentsFunctor hD).map f (π₀.mk a) = π₀.mk b) :
    Transports (arrowClass f) a b := by
  obtain ⟨b', hb'⟩ := Transports.exists_right hD (arrowClass f) a
  exact hb'.congr hD rfl ((componentsFunctor_map_mk hD f hb').symm.trans h)

variable (hD' : leftFibrations D'.hom)

/-- The natural transformation of a map of left fibrations. -/
def componentsMap (φ : D ⟶ D') : componentsFunctor hD ⟶ componentsFunctor hD' where
  app x := ↾SSet.mapπ₀ (overFibreMap φ (objectVertex x))
  naturality {x y} f := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    obtain ⟨a, rfl⟩ := π₀.mk_surjective c
    obtain ⟨b, hb⟩ := Transports.exists_right hD (arrowClass f) a
    exact (congrArg (SSet.mapπ₀ _) (componentsFunctor_map_mk hD f hb)).trans
      ((componentsFunctor_map_mk hD' f (hb.map φ)).symm)

/-- The value of the transformation. -/
theorem componentsMap_app_mk (φ : D ⟶ D') (x : C) (a : (objectFibre D x) _⦋0⦌) :
    (componentsMap hD hD' φ).app x (π₀.mk a) =
      π₀.mk ((overFibreMap φ (objectVertex x)).app _ a) :=
  SSet.mapπ₀_mk _ a

end LanglandsSpectral

end
