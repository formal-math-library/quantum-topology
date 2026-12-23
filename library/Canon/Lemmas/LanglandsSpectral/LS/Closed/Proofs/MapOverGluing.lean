import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.GluingSpaces
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver

/-!
# Gluing of maps over a square

For a square of left fibrations over `B` and a square `θ` in `B`, the spaces of maps over the
shapes of `θ` have gluing of components: every component at the apex is glued into exactly one
at the end as soon as the left fibrations have contractible fibres at the two feet of `θ` and
form a homotopy pullback at its end.

## Main definitions

* `LanglandsSpectral.gluingSquare`: a commutative square, as a functor.
* `LanglandsSpectral.mapsOver`: spaces of maps over a base, as a functor of both arguments;
* `LanglandsSpectral.squareSpaces`: the spaces of maps over the shapes of a square.

## Main results

* `LanglandsSpectral.bijective_apexRestriction`, `LanglandsSpectral.bijective_liftedToLegs`,
  `LanglandsSpectral.bijective_endLift`.
* `LanglandsSpectral.exists_isGluedFrom_squareSpaces`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
open CartesianMonoidalCategory
open HigherCat (hoPullback IsWeakEquivalence IsHomotopyPullback)
open SSet (leftFibrations overFibreMap mapπ₀ π₀ exists_leg_vertices)

noncomputable section

namespace LanglandsSpectral

section Square

variable {C : Type*} [Category* C] {D X U W : C} {a : D ⟶ X} {c : D ⟶ U} {f : X ⟶ W} {g : U ⟶ W}

/-- A commutative square, as a functor. -/
def gluingSquare (h : a ≫ f = c ≫ g) : WithInitial WalkingCospan ⥤ C :=
  WithInitial.lift (cospan f g)
    (fun v => match v with
      | WalkingCospan.left => a
      | WalkingCospan.right => c
      | WalkingCospan.one => a ≫ f)
    (by
      rintro _ _ (⟨⟩ | _ | _)
      · exact (congrArg (_ ≫ ·) ((cospan f g).map_id _)).trans (Category.comp_id _)
      · rfl
      · exact h.symm)

end Square

variable {B : SSet.{u + 1}}

/-- The spaces of maps over a base, in both arguments. -/
def mapsOver : Over B ⥤ (Over B)ᵒᵖ ⥤ SSet.{u + 1} where
  obj D :=
    { obj := fun A => mapOver A.unop.hom D.hom
      map := fun m => mapOver.precomp m.unop.left (Over.w m.unop) D.hom
      map_id := fun A => SSet.precomp_id A.unop D
      map_comp := fun {_ _ _} m m' => SSet.precomp_comp m'.unop m.unop D }
  map r :=
    { app := fun A => mapOver.postcomp _ r.left (Over.w r)
      naturality := fun {_ _} m =>
        (mapOver.postcomp_precomp m.unop.left (Over.w m.unop) r.left (Over.w r)).symm }
  map_id D := by
    ext A : 2
    exact mapOver.postcomp_id _ (𝟙 D : D ⟶ D).left (Over.w _) rfl
  map_comp r r' := by
    ext A : 2
    exact (mapOver.postcomp_comp _ r.left (Over.w r) r'.left (Over.w r')).symm

variable (θ : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) ⟶ B)

/-- The spaces of maps over the shapes of a square. -/
def squareSpaces : Over B ⥤
    (Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}))ᵒᵖ ⥤
      SSet.{u + 1} :=
  mapsOver ⋙ (Functor.whiskeringLeft _ _ _).obj (Over.map θ).op

variable {D X U W : Over B} {a : D ⟶ X} {c : D ⟶ U} {f : X ⟶ W} {g : U ⟶ W} (h : a ≫ f = c ≫ g)

/-- The spaces of maps from a shape of the square to a left fibration are Kan complexes. -/
theorem kanComplex_squareSpaces {V : Over B} (hV : leftFibrations V.hom)
    (j : (Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}))ᵒᵖ) :
    SSet.KanComplex (((squareSpaces θ).obj V).obj j) :=
  show SSet.KanComplex (mapOver (j.unop.hom ≫ θ) V.hom) from hV.kanComplex_mapOver _

/-- **The value at the apex** is bijective on components. -/
theorem bijective_apexRestriction {V : Over B} (hV : leftFibrations V.hom) :
    Function.Bijective (mapπ₀ (((squareSpaces θ).obj V).map (toWholeShape apexShape).op)) :=
  (hV.isWeakEquivalence_precomp (SSet.const squareApex)
    (CategoryTheory.leftAnodyne_const_asSmall WithInitial.starInitial)
    (show SSet.const (X := Δ[0]) squareApex ≫ (𝟙 _ ≫ θ) = SSet.const squareApex ≫ θ by
      rw [Category.id_comp])).bijective_mapπ₀

/-- Maps over the left leg are contractible when the fibre at its foot is. -/
theorem isWeakEquivalence_toUnit_leftShape {V : Over B} (hV : leftFibrations V.hom)
    (hl : IsWeakEquivalence (toUnit (pullback V.hom (SSet.const (X := Δ[0])
      (θ.app (op ⦋0⦌) (footVertex WalkingCospan.left)))))) :
    IsWeakEquivalence (toUnit (((squareSpaces θ).obj V).obj (op leftShape))) := by
  obtain ⟨⟨v, hv, hanodyne⟩, -, -⟩ := exists_leg_vertices.{u + 1}
  have hb : (leftShape.{u}.hom ≫ θ).app (op ⦋0⦌) v =
      θ.app (op ⦋0⦌) (footVertex WalkingCospan.left) := by
    refine congrArg (θ.app (op ⦋0⦌)) ?_
    exact (congrArg (cospanShape.app (op ⦋0⦌)) hv).trans (ComposableArrows.ext₀ rfl)
  exact (HigherCat.isWeakEquivalence_toUnit_iff
    (mapOver.isWeakEquivalence_evalTo hV hb hanodyne)).2 hl

/-- Maps over the right leg are contractible when the fibre at its foot is. -/
theorem isWeakEquivalence_toUnit_rightShape {V : Over B} (hV : leftFibrations V.hom)
    (hr : IsWeakEquivalence (toUnit (pullback V.hom (SSet.const (X := Δ[0])
      (θ.app (op ⦋0⦌) (footVertex WalkingCospan.right)))))) :
    IsWeakEquivalence (toUnit (((squareSpaces θ).obj V).obj (op rightShape))) := by
  obtain ⟨-, ⟨v, hv, hanodyne⟩, -⟩ := exists_leg_vertices.{u + 1}
  have hb : (rightShape.{u}.hom ≫ θ).app (op ⦋0⦌) v =
      θ.app (op ⦋0⦌) (footVertex WalkingCospan.right) := by
    refine congrArg (θ.app (op ⦋0⦌)) ?_
    exact (congrArg (cospanShape.app (op ⦋0⦌)) hv).trans (ComposableArrows.ext₀ rfl)
  exact (HigherCat.isWeakEquivalence_toUnit_iff
    (mapOver.isWeakEquivalence_evalTo hV hb hanodyne)).2 hr

variable (hX : leftFibrations X.hom) (hU : leftFibrations U.hom) (hW : leftFibrations W.hom)

include hX hU hW in
/-- **Lifts of legs are bijective on components** when the fibres at the feet are contractible. -/
theorem bijective_liftedToLegs
    (hXl : IsWeakEquivalence (toUnit (pullback X.hom (SSet.const (X := Δ[0])
      (θ.app (op ⦋0⦌) (footVertex WalkingCospan.left))))))
    (hUr : IsWeakEquivalence (toUnit (pullback U.hom (SSet.const (X := Δ[0])
      (θ.app (op ⦋0⦌) (footVertex WalkingCospan.right))))))
    (hWl : IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (θ.app (op ⦋0⦌) (footVertex WalkingCospan.left))))))
    (hWr : IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (θ.app (op ⦋0⦌) (footVertex WalkingCospan.right)))))) :
    Function.Bijective (mapπ₀ (liftedToLegs (gluingSquare h ⋙ squareSpaces θ))) := by
  have := kanComplex_squareSpaces θ hX
  have := kanComplex_squareSpaces θ hU
  have := kanComplex_squareSpaces θ hW
  have : SSet.KanComplex (((gluingSquare h ⋙ squareSpaces θ).obj leftCorner).obj (op leftShape)) :=
    kanComplex_squareSpaces θ hX _
  have : SSet.KanComplex
      (((gluingSquare h ⋙ squareSpaces θ).obj rightCorner).obj (op rightShape)) :=
    kanComplex_squareSpaces θ hU _
  have : ∀ j, SSet.KanComplex (((gluingSquare h ⋙ squareSpaces θ).obj overlapCorner).obj j) :=
    kanComplex_squareSpaces θ hW
  refine (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence ?_ ?_
    (HigherCat.isWeakEquivalence_id _) _ _).bijective_mapπ₀
  · exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_toUnit_leftShape θ hW hWl)
      ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mp
        (isWeakEquivalence_toUnit_leftShape θ hX hXl))
  · exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_toUnit_rightShape θ hW hWr)
      ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mp
        (isWeakEquivalence_toUnit_rightShape θ hU hUr))

include hX hU hW in
/-- **The images of an end are bijective on components** at a homotopy pullback. -/
theorem bijective_endLift {b : B _⦋0⦌} (hb : endShape.{u}.hom ≫ θ = SSet.const b)
    (hD : leftFibrations D.hom)
    (hsq : IsHomotopyPullback (overFibreMap a b) (overFibreMap c b) (overFibreMap f b)
      (overFibreMap g b)) :
    Function.Bijective (mapπ₀ (endLift (gluingSquare h ⋙ squareSpaces θ))) := by
  have key : ∀ (p : Δ[0] ⟶ B), p = SSet.const b → IsHomotopyPullback
      (mapOver.postcomp p a.left (Over.w a)) (mapOver.postcomp p c.left (Over.w c))
      (mapOver.postcomp p f.left (Over.w f)) (mapOver.postcomp p g.left (Over.w g)) := by
    rintro p rfl
    refine hsq.of_isIso (mapOver.pointIso D.hom b).inv (mapOver.pointIso X.hom b).inv
      (mapOver.pointIso U.hom b).inv (mapOver.pointIso W.hom b).inv ?_ ?_ ?_ ?_ <;>
    · rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (mapOver.pointIso_hom_naturality _ _ _).symm
  have hp := key _ hb
  have := hD.kanComplex_mapOver (endShape.{u}.hom ≫ θ)
  have := hX.kanComplex_mapOver (endShape.{u}.hom ≫ θ)
  have := hU.kanComplex_mapOver (endShape.{u}.hom ≫ θ)
  have := hW.kanComplex_mapOver (endShape.{u}.hom ≫ θ)
  exact ((HigherCat.isHomotopyPullback_iff hp.w).1 hp).bijective_mapπ₀

include hX hU hW in
/-- **Every component at the apex is glued into one at the end.** -/
theorem exists_isGluedFrom_squareSpaces
    (hXl : IsWeakEquivalence (toUnit (pullback X.hom (SSet.const (X := Δ[0])
      (θ.app (op ⦋0⦌) (footVertex WalkingCospan.left))))))
    (hUr : IsWeakEquivalence (toUnit (pullback U.hom (SSet.const (X := Δ[0])
      (θ.app (op ⦋0⦌) (footVertex WalkingCospan.right))))))
    (hWl : IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (θ.app (op ⦋0⦌) (footVertex WalkingCospan.left))))))
    (hWr : IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (θ.app (op ⦋0⦌) (footVertex WalkingCospan.right))))))
    {b : B _⦋0⦌} (hb : endShape.{u}.hom ≫ θ = SSet.const b) (hD : leftFibrations D.hom)
    (hsq : IsHomotopyPullback (overFibreMap a b) (overFibreMap c b) (overFibreMap f b)
      (overFibreMap g b))
    (x : π₀ (((squareSpaces θ).obj W).obj (op apexShape))) :
    ∃ z, IsGluedFrom (gluingSquare h ⋙ squareSpaces θ) x z :=
  exists_isGluedFrom (bijective_apexRestriction θ hW).2
    (bijective_liftedToLegs θ h hX hU hW hXl hUr hWl hWr).2
    (bijective_endLift θ h hX hU hW hb hD hsq).2 x

end LanglandsSpectral

end
