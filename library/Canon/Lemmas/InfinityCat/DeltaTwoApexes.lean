import Canon.Lemmas.InfinityCat.DeltaCocones
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Join.Basic

/-!
# Two apexes over `Δ`

With two objects adjoined on the right of `Δᵒᵖ`, the inclusion of `Δᵒᵖ` has a cocone at each of
them and no colimit, as neither maps to the other; dually on the left of `Δ`.

## Main results

* `InfinityCat.DeltaN.cocone_not_isColimit_twoApexes`
* `InfinityCat.DeltaN.cone_not_isLimit_twoApexes`
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace InfinityCat.DeltaN

/-- An adjoined object as a cocone under `Δᵒᵖ`. -/
def rightApexCocone (b : Bool) : Cocone (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Discrete Bool)) where
  pt := .right ⟨b⟩
  ι :=
    { app := fun X => Join.edge X (⟨b⟩ : Discrete Bool)
      naturality := fun _ _ _ => rfl }

/-- An adjoined object as a cone over `Δ`. -/
def leftApexCone (b : Bool) : Cone (Join.inclRight (Discrete Bool) (DeltaN.{u} 1)) where
  pt := .left ⟨b⟩
  π :=
    { app := fun X => Join.edge (⟨b⟩ : Discrete Bool) X
      naturality := fun _ _ _ => rfl }

/-- No cocone under `Δᵒᵖ` is a colimit when two objects are adjoined. -/
theorem cocone_not_isColimit_twoApexes
    (c : Cocone (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Discrete Bool))) : IsEmpty (IsColimit c) := by
  refine ⟨fun hc => ?_⟩
  obtain ⟨pt, ι⟩ := c
  cases pt with
  | left d =>
    exact false_of_natural d.unop (fun X => (ι.app (op X)).down.unop) fun g =>
      congrArg Quiver.Hom.unop
        ((congrArg ULift.down (ι.naturality g.op)).trans (Category.comp_id _))
  | right b =>
    obtain ⟨b⟩ := b
    have e := Discrete.eq_of_hom (hc.desc (rightApexCocone !b) :
      ULift.{0} (Discrete.mk b ⟶ Discrete.mk !b)).down
    revert e
    cases b <;> decide

/-- No cone over `Δ` is a limit when two objects are adjoined. -/
theorem cone_not_isLimit_twoApexes
    (c : Cone (Join.inclRight (Discrete Bool) (DeltaN.{u} 1))) : IsEmpty (IsLimit c) := by
  refine ⟨fun hc => ?_⟩
  obtain ⟨pt, π⟩ := c
  cases pt with
  | right d =>
    exact false_of_natural d (fun X => (π.app X).down) fun g =>
      (congrArg ULift.down (π.naturality g)).symm.trans (Category.id_comp _)
  | left b =>
    obtain ⟨b⟩ := b
    have e := Discrete.eq_of_hom (hc.lift (leftApexCone !b) :
      ULift.{0} (Discrete.mk (!b) ⟶ Discrete.mk b)).down
    revert e
    cases b <;> decide

end InfinityCat.DeltaN
