/-
Cones over the identity of `Δ` and what adjoining an end object does to it.
-/
import Canon.InfinityCat.NDelta
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Cones over the identity of `Δ`

No object of `Δ` maps to all objects in a natural way, as the two vertices of `[1]` differ.  So
the identity of `Δᵒᵖ` has no cocone, and the inclusion of `Δᵒᵖ` in the category with a terminal
object adjoined has that object as colimit; dually for `Δ`.

## Main results

* `InfinityCat.DeltaN.isEmpty_cone_id`, `InfinityCat.DeltaN.isEmpty_cocone_id`
* `InfinityCat.DeltaN.isColimitStarCocone`, `InfinityCat.DeltaN.isLimitStarCone`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace InfinityCat.DeltaN

/-- No family of maps from one object to all objects is natural. -/
theorem false_of_natural (d : DeltaN.{u} 1) (π : ∀ X, d ⟶ X)
    (h : ∀ {X Y : DeltaN.{u} 1} (g : X ⟶ Y), π X ≫ g = π Y) : False := by
  let p : DeltaN.{u} 1 := DeltaN.of fun _ => ⦋0⦌
  let q : DeltaN.{u} 1 := DeltaN.of fun _ => ⦋1⦌
  let δ : Fin 2 → (p ⟶ q) := fun i _ => SimplexCategory.δ i
  have e := congrArg (fun f => (f 0).toOrderHom 0) ((h (δ 0)).trans (h (δ 1)).symm)
  have hp : ((π p) 0).toOrderHom 0 = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (((π p) 0).toOrderHom 0) =
    (SimplexCategory.δ (1 : Fin 2)).toOrderHom (((π p) 0).toOrderHom 0) at e
  rw [hp] at e
  exact absurd e (by decide)

/-- The identity of `Δ` has no cone. -/
theorem isEmpty_cone_id : IsEmpty (Cone (𝟭 (DeltaN.{u} 1))) :=
  ⟨fun c => false_of_natural c.pt c.π.app fun g => c.w g⟩

/-- The identity of `Δᵒᵖ` has no cocone. -/
theorem isEmpty_cocone_id : IsEmpty (Cocone (𝟭 (DeltaN.{u} 1)ᵒᵖ)) :=
  ⟨fun c => false_of_natural c.pt.unop (fun X => (c.ι.app (op X)).unop) fun g =>
    congrArg Quiver.Hom.unop (c.w g.op)⟩

/-- Under the inclusion of `Δᵒᵖ` every cocone has the adjoined object as apex. -/
theorem cocone_pt_eq_star (s : Cocone (WithTerminal.incl (C := (DeltaN.{u} 1)ᵒᵖ))) :
    s.pt = .star := by
  obtain ⟨pt, ι⟩ := s
  cases pt with
  | star => rfl
  | of d =>
    exact (false_of_natural d.unop (fun X => (WithTerminal.down (ι.app (op X))).unop) fun g =>
      congrArg Quiver.Hom.unop ((congrArg WithTerminal.down (ι.naturality g.op)).trans
        (Category.comp_id _))).elim

/-- Over the inclusion of `Δ` every cone has the adjoined object as apex. -/
theorem cone_pt_eq_star (s : Cone (WithInitial.incl (C := DeltaN.{u} 1))) : s.pt = .star := by
  obtain ⟨pt, π⟩ := s
  cases pt with
  | star => rfl
  | of d =>
    exact (false_of_natural d (fun X => WithInitial.down (π.app X)) fun g =>
      ((congrArg WithInitial.down (π.naturality g)).symm.trans (Category.id_comp _))).elim

/-- The adjoined terminal object as a cocone under the inclusion of `Δᵒᵖ`. -/
def starCocone : Cocone (WithTerminal.incl (C := (DeltaN.{u} 1)ᵒᵖ)) where
  pt := .star
  ι :=
    { app := fun _ => WithTerminal.starTerminal.from _
      naturality := fun _ _ _ => WithTerminal.starTerminal.hom_ext _ _ }

/-- The adjoined terminal object is the colimit of the inclusion of `Δᵒᵖ`. -/
def isColimitStarCocone : IsColimit starCocone.{u} where
  desc s := eqToHom (cocone_pt_eq_star s).symm
  fac s _ := (WithTerminal.starTerminal.ofIso (eqToIso (cocone_pt_eq_star s).symm)).hom_ext _ _
  uniq s _ _ := (WithTerminal.starTerminal.ofIso (eqToIso (cocone_pt_eq_star s).symm)).hom_ext _ _

/-- The adjoined initial object as a cone over the inclusion of `Δ`. -/
def starCone : Cone (WithInitial.incl (C := DeltaN.{u} 1)) where
  pt := .star
  π :=
    { app := fun _ => WithInitial.starInitial.to _
      naturality := fun _ _ _ => WithInitial.starInitial.hom_ext _ _ }

/-- The adjoined initial object is the limit of the inclusion of `Δ`. -/
def isLimitStarCone : IsLimit starCone.{u} where
  lift s := eqToHom (cone_pt_eq_star s)
  fac s _ := (WithInitial.starInitial.ofIso (eqToIso (cone_pt_eq_star s).symm)).hom_ext _ _
  uniq s _ _ := (WithInitial.starInitial.ofIso (eqToIso (cone_pt_eq_star s).symm)).hom_ext _ _

end InfinityCat.DeltaN
