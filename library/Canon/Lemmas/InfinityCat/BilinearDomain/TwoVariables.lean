import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.BilinearDomain.Bilinear
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner

/-!
# Functors of two variables that preserve colimits in each

Composites with functors that preserve small colimits preserve them in each variable.  A functor of
two variables that preserves small colimits in each of them is zero where a variable is.

## Main results

* `InfinityCat.PreservesColimitsInEachVariable.tensorHom_comp`
* `InfinityCat.PreservesColimitsInEachVariable.isZeroVertex_of_fst`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.PreservesColimitsInEachVariable

/-- **Composites**: functors that preserve small colimits may be applied to each variable and to the
value. -/
theorem tensorHom_comp {X X' Y Y' Z Z' : SSet.{u}} {H : X ⊗ Y ⟶ Z}
    (hH : PreservesColimitsInEachVariable.{w} H) {a : X' ⟶ X} {b : Y' ⟶ Y} {c : Z ⟶ Z'}
    (ha : SSet.PreservesSmallColimits.{w} a) (hb : SSet.PreservesSmallColimits.{w} b)
    (hc : SSet.PreservesSmallColimits.{w} c) :
    PreservesColimitsInEachVariable.{w} ((a ⊗ₘ b) ≫ H ≫ c) := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have h := PresentableObj.preservesSmallColimits_comp
      (PresentableObj.preservesSmallColimits_comp ha (hH.1 (b.app _ y))) hc
    refine (congrArg SSet.PreservesSmallColimits.{w} ?_).mpr h
    rw [lift_map_assoc, ← Category.assoc a, comp_lift, Category.id_comp, Category.comp_id,
      const_comp, comp_const, Category.assoc]
  · have h := PresentableObj.preservesSmallColimits_comp
      (PresentableObj.preservesSmallColimits_comp hb (hH.2 (a.app _ x))) hc
    refine (congrArg SSet.PreservesSmallColimits.{w} ?_).mpr h
    rw [lift_map_assoc, ← Category.assoc b, comp_lift, Category.id_comp, Category.comp_id,
      const_comp, comp_const, Category.assoc]

/-- The value is zero where the first variable is initial, if the target has a zero object. -/
theorem isZeroVertex_of_fst {P X Y Z : SSet.{u}} [Quasicategory X] [Quasicategory Z] {H : X ⊗ Y ⟶ Z}
    (hH : PreservesColimitsInEachVariable.{w} H) (hZ : ∃ z, IsZeroVertex Z z) {F : P ⟶ Z}
    {E : P ⟶ X ⊗ Y} (hF : AreNaturallyEquivalent F (E ≫ H)) {p : P _⦋0⦌}
    (hp : IsHomInitial X ((E ≫ fst _ _).app _ p)) : IsZeroVertex Z (F.app _ p) := by
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hF p
  refine isZeroVertex_of_iso i.symm
    (isZeroVertex_of_isStronglyInitial hZ (isStronglyInitial_of_isHomInitial ?_))
  have h := isHomInitial_app_of_preservesSmallColimits (hH.1 ((E ≫ snd _ _).app _ p)) hp
  refine (congrArg (IsHomInitial Z) ?_).mp h
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  refine congrArg (H.app _) (Prod.ext rfl ?_)
  exact SSet.const_app_vertex _ _

end InfinityCat.PreservesColimitsInEachVariable
