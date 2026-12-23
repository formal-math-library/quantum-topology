import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ChartValues
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineClasses
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.ScalarAction

/-!
# The endomorphisms of sheaves with unit value

At a strongly initial dg point over `R` a sheaf `U` with unit value has the classes of degree zero
as endomorphisms, each one class, and no arrows between different shifts when `R` has homology in
degree zero alone.

## Main results

* `LanglandsTheory.scalarHom`: the classes as endomorphisms.
* `LanglandsTheory.bijective_scalarHom`: every endomorphism is one of them.
* `LanglandsTheory.eq_zero_of_shifts`: no arrows between different shifts over an algebra in degree
  zero.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
open InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {a : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) (hai : IsStronglyInitial a)
  [Preadditive (qcohHo.obj (op Z))]

/-- The classes of degree zero as endomorphisms of a sheaf. -/
def scalarHom (U : qcohHo.obj (op Z)) : CommDGAlgCat.zeroHomology R.1 →+* End U where
  toFun c := scalarAction ha hai c U
  map_zero' := scalarAction_zero ha hai U
  map_one' := by
    let := hoPreadditive (isStableCategory_moduleCategory R)
    have := hasBinaryBiproducts_hoModule R
    refine scalarAction_eq ha hai ((CategoryTheory.Functor.map_id _ _).trans ?_)
    exact (congrArg (fun z : CatCenter _ => z.app _) (map_one (scalarCenter R))).symm
  map_add' c d := by
    rw [show c + d = c - (0 - d) by abel, scalarAction_sub, scalarAction_sub, scalarAction_zero,
      zero_sub, sub_neg_eq_add]
  map_mul' c d := by
    let := hoPreadditive (isStableCategory_moduleCategory R)
    have := hasBinaryBiproducts_hoModule R
    refine scalarAction_eq ha hai ((CategoryTheory.Functor.map_comp _ _ _).trans ?_)
    rw [valueFunctor_map_scalarAction, valueFunctor_map_scalarAction]
    exact (congrArg (fun z : CatCenter _ => z.app _) (map_mul (scalarCenter R) c d)).symm

/-- **Every endomorphism of a sheaf with unit value is one class.** -/
theorem bijective_scalarHom {U : qcohHo.obj (op Z)} (hU : HasUnitValue ha U) :
    Function.Bijective (scalarHom ha hai U) := by
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  have := isEquivalence_valueFunctor ha hai
  obtain ⟨ε⟩ := hU
  let ε' := ε ≪≫ unitShiftZeroIso.symm
  refine (Function.Bijective.of_comp_iff'
    ((Functor.FullyFaithful.ofFullyFaithful (valueFunctor ha)).map_bijective U U) _).1 ?_
  have e : (valueFunctor ha).map ∘ scalarHom ha hai U =
      (fun g => ε'.hom ≫ g ≫ ε'.inv) ∘
        fun t => scalarEnd t (SSet.hoObj (moduleObject R (SemifreeModule.unit R.1.obj))) :=
    funext fun c => (valueFunctor_map_scalarAction ha hai c U).trans (scalarEnd_eq_conj c ε')
  rw [e]
  exact ε'.symm.conj.bijective.comp bijective_scalarEnd_unitObject

omit [Preadditive (qcohHo.obj (op Z))]

/-- The orthogonality of the shifts, for cofibre triangulations of sheaves. -/
theorem eq_zero_of_shifts_of_iso
    [HasShift (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
    [Preadditive (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
    (φ : SuspensionIso (QCoh Z : SSet.{u + 1})
      (shiftFunctor (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ)))
    (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) (hai : IsStronglyInitial a)
    {U : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})} (hU : HasUnitValue ha U)
    (hd : ∀ n : ℤ, n ≠ 0 → Subsingleton (R.1.homologyModule n)) (i j : ℤ) (hij : i ≠ j)
    (f : U⟦i⟧ ⟶ U⟦j⟧) : f = 0 := by
  refine (shiftFunctor (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) (-i)).map_injective ?_
  rw [Functor.map_zero,
    ← cancel_mono ((shiftFunctorAdd' (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) j (-i) (j - i)
      (by omega)).inv.app U),
    ← cancel_epi ((shiftFunctorCompIsoId (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) i (-i)
      (add_neg_cancel i)).inv.app U), zero_comp, comp_zero]
  exact hom_shift_self_eq_zero ha hai φ hU hd _ (sub_ne_zero.2 hij.symm) _

/-- **Over an algebra in degree zero there are no arrows between different shifts.** -/
theorem eq_zero_of_shifts
    [i₁ : HasShift (qcohHo.obj (op Z)) ℤ] [i₂ : Preadditive (qcohHo.obj (op Z))]
    [i₄ : ∀ n : ℤ, (shiftFunctor (qcohHo.obj (op Z)) n).Additive]
    [HasZeroObject (qcohHo.obj (op Z))] [Pretriangulated (qcohHo.obj (op Z))]
    (hψ : letI : HasShift (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ := i₁
      ∃ ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
        (shiftFunctor (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ)),
        ∀ K : Triangle (qcohHo.obj (op Z)),
          K ∈ (distTriang (qcohHo.obj (op Z))) ↔ IsCofiberTriangle ψ K)
    (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) (hai : IsStronglyInitial a)
    {U : qcohHo.obj (op Z)} (hU : HasUnitValue ha U)
    (hd : ∀ n : ℤ, n ≠ 0 → Subsingleton (R.1.homologyModule n)) (i j : ℤ) (hij : i ≠ j)
    (f : U⟦i⟧ ⟶ U⟦j⟧) : f = 0 := by
  obtain ⟨ψ, -⟩ := hψ
  exact @eq_zero_of_shifts_of_iso k _ _ Z R a i₁ i₂ i₄ ψ ha hai U hU hd i j hij f

end LanglandsTheory

end
