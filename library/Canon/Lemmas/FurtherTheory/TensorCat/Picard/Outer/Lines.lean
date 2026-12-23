/-
Outer bimodule categories over the lines of `ℤ/3`.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.Outer.Autoequivalence
import Canon.Lemmas.TensorCat.Picard.InvertibleBimodule

/-!
# Outer bimodule categories over the lines of `ℤ/3`

* `FurtherTheory.OuterTwist.exists_outer_not_regular`: inversion gives an outer bimodule category
  that is not `C`.
* `FurtherTheory.OuterTwist.exists_isInvertible_not_outer`: some invertible bimodule category is not
  outer.
-/

noncomputable section

namespace FurtherTheory.OuterTwist

open CategoryTheory MonoidalCategory TensorCat InversionExample groupCohomology

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- Inversion, as a tensor autoequivalence. -/
def inversionTensorAut : TensorAutoequivalence ℂ lines.carrier where
  toFunctor := inversionFunctor
  monoidal := VecG.pushforward_monoidal inversion.toCocycleHom
  isEquivalence :=
    { essSurj := ⟨fun X => (VecG.essImage_pushforward_iff _ X).2 fun i =>
        ⟨(X.deg i)⁻¹, inv_inv _⟩⟩
      faithful := VecG.pushforward_faithful _
      full := VecG.pushforward_full _ (MulEquiv.inv _).injective }
  additive := VecG.pushforward_additive _
  linear := VecG.pushforward_linear _

/-- The bimodule category of inversion is not the regular one. -/
theorem exists_outer_not_regular :
    ∃ F : TensorAutoequivalence ℂ lines.carrier,
      ¬ (autTwisted F).IsEquivalent (FinBimodCat.regular lines) := by
  refine ⟨inversionTensorAut, fun h => ?_⟩
  obtain ⟨x, y, _, _, _, i, -⟩ := (twisted_isEquivalent_regular_iff _).1 h
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  obtain ⟨j⟩ := nonempty_conjugation_obj_iso x y
    (VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle) g : lines.carrier)
  have e : VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle) g⁻¹ ≅
      VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle) g :=
    i.app (VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle) g) ≪≫ j
  obtain ⟨i', hj⟩ := VecG.exists_deg_eq_of_iso e PUnit.unit
  exact absurd (show g⁻¹ = g from hj) (by decide)

/-- Some invertible bimodule category over lines is not `C` as a left module category. -/
theorem exists_isInvertible_not_outer :
    ∃ M : FinBimodCat ℂ lines lines,
      M.IsInvertible ∧ ¬ IsModuleEquivalent ℂ lines.carrier M.carrier lines.carrier := by
  by_contra hne
  push Not at hne
  have hC := lines_hasTrivialMugerCenter
  have key : ∀ x : PicardClasses ℂ lines,
      x = Quot.mk _ ⟨SemisimpleModuleCat.self lines, SemisimpleModuleCat.isInvertible_self⟩ := by
    intro x
    induction x using Quot.ind with
    | _ M =>
      obtain ⟨F, hF, h₁, h₂, h₃⟩ := hne _ (SemisimpleModuleCat.isInvertible_toBimod hC M.2)
      let F' : M.1.carrier ⥤ (SemisimpleModuleCat.self lines).carrier := F
      let : F'.LeftLinear lines.carrier := hF
      have h : F'.IsEquivalence := h₃
      exact Quot.sound ⟨SemisimpleModuleCat.moduleFunctor F' ⟨h₁, h₂, inferInstance⟩,
        SemisimpleModuleCat.isModuleFunctor_moduleFunctor _ _, h₃⟩
  exact inversionAut_ne_one ((picardClassesEquiv hC).symm.injective ((key _).trans (key _).symm))

end FurtherTheory.OuterTwist
