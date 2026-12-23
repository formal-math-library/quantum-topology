import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.CategoryTheory.Category.ULift

/-!
# A category in the homotopy category of its nerve

A category maps to the homotopy category of its nerve by the classes of its arrows.  For a functor
`P`, whose source has morphisms one universe below its objects and whose target has small
morphisms, an arrow that is strongly
cocartesian for `P` is a coCartesian edge for the map of nerves of `P`; so along a map over it that
keeps coCartesian edges it goes to a strongly cocartesian arrow.

## Main definitions and results

* `InfinityCat.nerveToHo`: the functor.
* `InfinityCat.nerveToHo_comp_indexFunctor`: it lies over the base.
* `InfinityCat.isCoCartesianEdge_mk₁_of_isStronglyCocartesian`: coCartesian edges.
* `InfinityCat.isStronglyCocartesian_map_nerveToHo`: preservation.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

section

variable {C : Type u} [Category.{v} C]

/-- The class of an arrow in the homotopy category of the nerve. -/
def nerveToHo : C ⥤ ((truncation 2).obj (nerve C)).HomotopyCategory where
  obj c := HomotopyCategory.mk (nerveEquiv.symm c)
  map f := HomotopyCategory.homMk (nerve.edgeMk f).toTruncated
  map_id c := by
    rw [nerve.edgeMk_id]
    exact HomotopyCategory.homMk_id _
  map_comp f g := (HomotopyCategory.homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.toTruncated).symm

end

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{0} D] {P : C ⥤ D} {π : nerve C ⟶ nerve D}
  (hπ : ∀ (n : SimplexCategoryᵒᵖ) (F : (nerve C).obj n),
    (π.app n F : ComposableArrows D n.unop.len) = F ⋙ P)

include hπ in
/-- The image of the edge of an arrow. -/
theorem app_mk₁_of_eq_comp {a b : C} (f : a ⟶ b) :
    π.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (P.map f) :=
  (hπ (op ⦋1⦌) _).trans (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

include hπ in
/-- A strongly cocartesian arrow is a coCartesian edge. -/
theorem isCoCartesianEdge_mk₁_of_isStronglyCocartesian {R S : D} {f : R ⟶ S} {a b : C}
    {φ : a ⟶ b} (hφ : P.IsStronglyCocartesian f φ) :
    IsCoCartesianEdge π (ComposableArrows.mk₁ φ) := by
  have := hφ.toIsHomLift
  subst_hom_lift P f φ
  let i : nerve (ULiftHom.{u + 1} C) ≅ nerve C :=
    { hom := { app := fun _ => ↾fun X => (X ⋙ ULiftHom.down : ComposableArrows C _) }
      inv := { app := fun _ => ↾fun X =>
        (X ⋙ ULiftHom.up : ComposableArrows (ULiftHom.{u + 1} C) _) }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let j : nerve (ULiftHom.{u + 1} D) ≅ nerve D :=
    { hom := { app := fun _ => ↾fun X => (X ⋙ ULiftHom.down : ComposableArrows D _) }
      inv := { app := fun _ => ↾fun X =>
        (X ⋙ ULiftHom.up : ComposableArrows (ULiftHom.{u + 1} D) _) }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let P' : ULiftHom.{u + 1} C ⥤ ULiftHom.{u + 1} D :=
    ULiftHom.down ⋙ P ⋙ ULiftHom.up
  have hsq : i.hom ≫ π = nerveMap P' ≫ j.hom := by
    ext n F
    exact hπ n (i.hom.app n F)
  have hinv : i.inv ≫ nerveMap P' = π ≫ j.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let e := (ULiftHom.up : C ⥤ ULiftHom.{u + 1} C).map φ
  have he : IsCoCartesianEdge (nerveMap P') (ComposableArrows.mk₁ e) := by
    refine (isCoCartesianEdge_nerveMap_mk₁_iff P' e).2 fun z χ w hw => ?_
    have hw' := congrArg ULift.down hw
    change P.map φ ≫ w.down = P.map χ.down at hw'
    have hlift : P.IsHomLift (P.map φ ≫ w.down) χ.down := hw'.symm ▸ IsHomLift.map P χ.down
    obtain ⟨h, ⟨hh, he⟩, huniq⟩ := @Functor.IsStronglyCocartesian.universal_property _ _ _ _ P
      _ _ _ _ (P.map φ) φ hφ _ _ w.down _ rfl χ.down hlift
    exact ⟨⟨h⟩, ⟨ULift.ext _ _ (@IsHomLift.eq_of_isHomLift _ _ _ _ P _ _ w.down h hh).symm,
      ULift.ext _ _ he⟩,
      fun h' hh' => ULift.ext _ _ (huniq h'.down
        ⟨(congrArg ULift.down hh'.1) ▸ IsHomLift.map P h'.down, congrArg ULift.down hh'.2⟩)⟩
  intro n σ τ hτ hσ
  obtain ⟨l, h₁, h₂⟩ := he n (σ ≫ i.inv) (τ ≫ j.inv)
    (by rw [Category.assoc, hinv, ← Category.assoc, hτ, Category.assoc])
    ((congrArg (fun y => i.inv.app _ y) hσ).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  refine ⟨l ≫ i.hom, ?_, ?_⟩
  · rw [← Category.assoc, h₁, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [Category.assoc, hsq, ← Category.assoc, h₂, Category.assoc, Iso.inv_hom_id, Category.comp_id]

include hπ in
/-- The classes of arrows lie over their images. -/
theorem nerveToHo_comp_indexFunctor : nerveToHo ⋙ indexFunctor π = P := by
  refine CategoryTheory.Functor.ext
    (fun c => congrArg (fun F : ComposableArrows D 0 => F.obj 0) (hπ (op ⦋0⦌) _)) fun a b f => ?_
  refine (indexFunctor_map π (nerve.edgeMk f)).trans ?_
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1
    (ComposableArrows.arrowEquiv.symm.injective (a₁ := Arrow.mk _) (a₂ := Arrow.mk _)
      ((mk₁_arrowBelow π (nerve.edgeMk f)).trans (app_mk₁_of_eq_comp hπ f)))
  exact h

variable {X : SSet.{u + 1}} [Quasicategory X] {p : X ⟶ nerve D}

include hπ in
/-- A map over the base that keeps coCartesian edges keeps strongly cocartesian arrows. -/
theorem isStronglyCocartesian_map_nerveToHo (g : nerve C ⟶ X) (hg : g ≫ p = π)
    (hge : ∀ e, IsCoCartesianEdge π e → IsCoCartesianEdge p (g.app _ e))
    {R S : D} (f : R ⟶ S) {a b : C} (φ : a ⟶ b) (hφ : P.IsStronglyCocartesian f φ) :
    (indexFunctor p).IsStronglyCocartesian f
      ((nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map g)).map φ) := by
  have := hφ.toIsHomLift
  subst_hom_lift P f φ
  refine (hge _ (isCoCartesianEdge_mk₁_of_isStronglyCocartesian hπ hφ)).isStronglyCocartesian_homMk
    (e := (nerve.edgeMk φ).map g) (P.map φ) ?_
  exact (congrArg (fun F : nerve C ⟶ nerve D => F.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) hg).trans
    (app_mk₁_of_eq_comp hπ φ)

end InfinityCat
