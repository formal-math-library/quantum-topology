/-
A module 2-functor whose value at an object has the unit as a direct summand.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.DualityZero
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearComposite
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.FreeRetraction
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor
import Canon.Lemmas.HigherFusion.FusionTwo.RegularModule

/-!
# The unit as a direct summand of a value

Let a module 2-category over a fusion 2-category `C` have a free retraction.  For every object that
is not zero there is a linear module 2-functor to `C` whose value has the unit as a direct summand.

## Main results

* `FurtherProofs.EmergentFermions.exists_unit_summand`
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction Limits

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)]
  {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)]

/-- The value of the forgetful 2-functor of a free retraction at an object that is not zero. -/
theorem not_isZero_id_forget_obj [LocallyLinear k M] (R : FreeRetraction k A) {m : M}
    (hm : ¬ IsZero (𝟙 m)) : ¬ IsZero (𝟙 (R.forget.obj m)) := by
  intro h
  let s : m ⟶ R.free.obj (R.forget.obj m) := R.sect.trans.app m
  let t : R.free.obj (R.forget.obj m) ⟶ m := R.retr.trans.app m
  let r : Retract (𝟙 m) (s ≫ t) :=
    ⟨R.incl.1.as.app m, R.proj.1.as.app m, congrArg (fun Γ => Γ.1.as.app m) R.incl_proj⟩
  have := R.free_isLinear
  have := Pseudofunctor.IsLinear.additive (k := k) (F := R.free.toPseudofunctor)
    (R.forget.obj m) (R.forget.obj m)
  have h1 : IsZero (𝟙 (R.free.obj (R.forget.obj m))) :=
    ((R.free.mapFunctor _ _).map_isZero h).of_iso (R.free.mapId _).symm
  exact hm (isZero_of_retract r ((isZero_comp_left k (isZero_comp_right k s h1) t).of_iso
    (whiskerRightIso (ρ_ s).symm t)))

/-- A module 2-functor to the regular module whose value at an object has the unit as a direct
summand. -/
theorem exists_unit_summand [LocallyLinear k M] (hC : IsFusionTwoCategory k MC)
    (R : FreeRetraction k A) {m : M} (hm : ¬ IsZero (𝟙 m)) :
    ∃ (G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)) (_ : G.toPseudofunctor.IsLinear k)
      (l : G.obj m ⟶ MC.tensorUnit.unit) (l' : MC.tensorUnit.unit ⟶ G.obj m)
      (adj : Bicategory.Adjunction l l') (s : 𝟙 MC.tensorUnit.unit ⟶ l' ≫ l),
      s ≫ adj.counit = 𝟙 (𝟙 MC.tensorUnit.unit) := by
  have := hC.isLinear.toLocallyLinear
  have := isLinear_regular k hC.isLinear
  have := hC.simple_unit
  obtain ⟨x, ev, hev⟩ : ∃ (x : C) (ev : MC.tensorObj (R.forget.obj m) x ⟶ MC.tensorUnit.unit),
      ¬ IsZero ev := by
    obtain ⟨P, hP⟩ := hC.exists_rightDual (R.forget.obj m)
    have h := not_isZero_id_forget_obj R hm
    rw [← hP] at h ⊢
    exact ⟨P.right, P.ev, fun h0 => h (isZero_of_tensor_comp_ev hC.isLinear P (𝟙 P.left)
      (isZero_comp_right k _ h0))⟩
  obtain ⟨⟨l', ⟨adj⟩⟩, -⟩ := hC.isFiniteSemisimpleTwoCategory.hasAdjoints ev
  have := (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple MC.tensorUnit.unit
    MC.tensorUnit.unit).1
  obtain ⟨s, hs⟩ := exists_section_of_simple (counit_ne_zero (k := k) adj hev)
  exact ⟨R.forget.comp ((ModuleTwoCategory.regular MC).freeFunctor x),
    isLinear_comp k R.forget_isLinear ((ModuleTwoCategory.regular MC).freeFunctor_isLinear x k),
    ev, l', adj, s, hs⟩

end FurtherProofs.EmergentFermions
