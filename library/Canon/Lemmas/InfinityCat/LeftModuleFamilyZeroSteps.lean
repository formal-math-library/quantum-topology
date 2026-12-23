import Canon.InfinityCat.LeftModuleFamily
import Canon.Lemmas.InfinityCat.NervePairArrow

/-!
# Steps added to the set without points

Adding the steps of `[k]` to the set without points gives the set of steps, naturally in `[k]`,
and keeping the steps is the identity.

See more: Lurie, *Higher algebra*, Section 4.2.2.

## Main results

* `InfinityCat.MarkedFin.addSteps_zero`
* `InfinityCat.NMarked.const_addSteps`, `InfinityCat.const_nervePairArrow_keepSteps`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

namespace InfinityCat

/-- A constant paired with the identity is the nerve of the functor that pairs them. -/
theorem lift_const_nervePair {C D : Type u} [Category.{0} C] [Category.{0} D] (c : C) :
    lift (SSet.const (nerveEquiv.symm c)) (𝟙 (nerve D)) ≫ nervePair C D =
      nerveMap (((Functor.const D).obj c).prod' (𝟭 D)) := by
  ext n σ
  exact Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

namespace MarkedFin

/-- Equalities of sets around a map rename its ordinary points. -/
theorem eqToHom_comp_eqToHom_apply {ι : Type} {x y x' y' : MarkedFin.{u} ι} (h : x = x')
    (g : x' ⟶ y') (h' : y' = y) (i : Fin x.card) :
    (eqToHom h ≫ g ≫ eqToHom h') i =
      (g (Fin.cast (congrArg card h) i)).mapElem (Fin.cast (congrArg card h')) := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change g i = (g i).mapElem id
  rcases g i with _ | a | l <;> rfl

/-- Adding steps to the set without points gives the steps. -/
theorem addSteps_zero :
    ((Functor.const (DeltaN.{u} 1)ᵒᵖ).obj (of.{u} (ι := Unit) 0)).prod' (𝟭 _) ⋙ addSteps () =
      cut.{u} := by
  refine CategoryTheory.Functor.ext (fun X => congrArg of (Nat.zero_add _)) fun X Y f => ?_
  funext i
  refine Eq.trans ?_ (eqToHom_comp_eqToHom_apply _ _ _ i).symm
  change MarkedPos.sumMap () (𝟙 (of.{u} (ι := Unit) 0) : of 0 ⟶ _) (cut.map f) i = _
  induction i using Fin.addCases with
  | left j => exact j.elim0
  | right j =>
    rw [MarkedPos.sumMap]
    refine (Fin.addCases_right (m := 0) (n := (cut.{u}.obj X).card) j).trans ?_
    have hc : ∀ h, Fin.cast h (Fin.natAdd 0 j) = j := fun h => Fin.ext (Nat.zero_add _)
    refine Eq.trans ?_ (congrArg
      (fun k => MarkedPos.mapElem _ (cut.{u}.map f k)) (hc (Nat.zero_add _)).symm)
    rcases cut.{u}.map f j with _ | a | l
    · rfl
    · rfl
    · exact congrArg MarkedPos.elem (Fin.ext (Nat.zero_add _))

end MarkedFin

/-- Adding steps to the set without points gives the cut, as maps of nerves. -/
theorem NMarked.const_addSteps :
    lift (𝟙 (NDelta.{u} 1)) (SSet.const (NMarked.pt 0)) ≫ uncurry (NMarked.addSteps ()) =
      NMarked.cut.{u} := by
  rw [NMarked.addSteps, MonoidalClosed.uncurry_curry, comp_lift_assoc, lift_snd, lift_fst,
    NMarked.cut, ← MarkedFin.addSteps_zero]
  exact congrArg (· ≫ nerveMap (MarkedFin.addSteps ())) (lift_const_nervePair _)

/-- The map to arrows of an equality of functors is the constant one. -/
theorem nerveHomotopy_eqToHom_target {J D : Type u} [Category.{0} J] [Category.{0} D] {F G : J ⥤ D}
    (h : F = G) : nerveHomotopy (eqToHom h) = fst _ _ ≫ nerveMap G := by
  subst h
  rw [eqToHom_refl]
  have e : transformationFunctor (𝟙 F) = CategoryTheory.Prod.snd (Fin 2) J ⋙ F := by
    refine Functor.hext (fun ⟨t, x⟩ => by fin_cases t <;> rfl) ?_
    rintro ⟨t, x⟩ ⟨t', x'⟩ ⟨g, f⟩
    fin_cases t <;> fin_cases t' <;> first
      | exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g) (by decide)
      | exact heq_of_eq (Category.id_comp (F.map f))
  ext n σ
  change _ ⋙ transformationFunctor (𝟙 F) = _
  rw [e]
  rfl

/-- Keeping the steps added to the set without points is constant at the cut. -/
theorem const_nervePairArrow_keepSteps :
    lift (𝟙 (NDelta.{u} 1)) (SSet.const (NMarked.pt 0)) ≫
        nervePairArrow (MarkedFin.keepSteps.{u} ()) =
      curry (snd _ _ ≫ NDelta.cut.{u} 1) := by
  have e : lift (𝟙 (NDelta.{u} 1)) (SSet.const (NMarked.pt 0)) ≫
      nervePairArrow (MarkedFin.keepSteps.{u} ()) = curry ((β_ _ _).hom ≫ nerveHomotopy
        (Functor.whiskerLeft (((Functor.const (DeltaN.{u} 1)ᵒᵖ).obj
          (MarkedFin.of.{u} (ι := Unit) 0)).prod' (𝟭 _)) (MarkedFin.keepSteps.{u} ()))) := by
    rw [nervePairArrow]
    refine (MonoidalClosed.curry_natural_left _ _).symm.trans ?_
    refine congrArg curry ?_
    rw [← whiskerRight_nerveMap_comp_nerveHomotopy, ← lift_const_nervePair]
    rfl
  have h : (((Functor.const (DeltaN.{u} 1)ᵒᵖ).obj (MarkedFin.of.{u} (ι := Unit) 0)).prod'
      (𝟭 _) ⋙ MarkedFin.addSteps ()) ⋙ MarkedFin.collapse = DeltaN.cut.{u} 1 := by
    rw [MarkedFin.addSteps_zero, MarkedFin.cut_collapse]
  rw [e]
  refine congrArg curry ?_
  have hα : Functor.whiskerLeft (((Functor.const (DeltaN.{u} 1)ᵒᵖ).obj
      (MarkedFin.of.{u} (ι := Unit) 0)).prod' (𝟭 _)) (MarkedFin.keepSteps.{u} ()) =
        eqToHom (h.trans MarkedFin.cut_collapse.symm) := by
    ext X
    funext i
    rw [eqToHom_app]
    change MarkedPos.sndPart 0 _ i = _
    induction i using Fin.addCases with
    | left j => exact j.elim0
    | right j =>
      refine (Fin.addCases_right (m := 0) (n := (MarkedFin.cut.{u}.obj X).card) j).trans ?_
      have he : ∀ {x y : FinPtd.{u}} (h : x = y) (i : Fin x.card),
          eqToHom h i = some (Fin.cast (congrArg FinPtd.card h) i) := fun h i => by subst h; rfl
      refine Eq.trans ?_ (he _ _).symm
      exact congrArg some (Fin.ext (Nat.zero_add _).symm)
  rw [hα]
  erw [nerveHomotopy_eqToHom_target, ← NMarked.cut_collapse]
  rfl

end InfinityCat
