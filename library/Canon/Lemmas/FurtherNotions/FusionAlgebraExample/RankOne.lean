/-
Module categories of rank one.
-/
import Canon.Lemmas.KTheory.AdditiveCategory
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian

/-!
# Module categories of rank one

* `FurtherNotions.FusionAlgebraExample.false_of_action`: a monoidal category with an object `t` such
  that `t ⊗ t` is the direct sum of the unit and `t` does not act on the category of vector spaces.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

open scoped MonoidalLeftAction

noncomputable section

namespace FurtherNotions.FusionAlgebraExample

universe w

variable {k : Type w} [Field k]

/-- An additive functor between vector spaces multiplies the dimension by that of its value at a
line. -/
theorem finrank_obj_eq (T : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k) [T.Additive]
    {L : FGModuleCat.{w} k} (hL : finrank k L = 1) {n : ℕ} :
    ∀ {V : FGModuleCat.{w} k}, finrank k V = n → finrank k (T.obj V) = n * finrank k (T.obj L) := by
  induction n with
  | zero =>
    intro V hV
    have hV' : IsZero V := by
      have := Module.finrank_zero_iff.1 hV
      rw [IsZero.iff_id_eq_zero]
      ext x
      exact Subsingleton.elim (α := V) _ _
    have hT := T.map_isZero hV'
    have : Subsingleton (T.obj V) := ⟨fun x y => by
      have h := hT.eq_of_src (𝟙 _) 0
      exact (congrArg (fun f => f.hom.hom x) h).trans (congrArg (fun f => f.hom.hom y) h).symm⟩
    rw [zero_mul, Module.finrank_zero_iff]
    exact this
  | succ n ih =>
    intro V hV
    have hW : finrank k (FGModuleCat.of k (Fin n → k)) = n := finrank_fin_fun k
    have := preservesBinaryBiproducts_of_preservesBiproducts T
    obtain ⟨e⟩ : Nonempty (V ≅ FGModuleCat.of k (Fin n → k) ⊞ L) :=
      KTheory.nonempty_iso_of_finrank_eq (by
        rw [hV, KTheory.finrank_eq_add_of_iso_biprod (Iso.refl _), hW, hL])
    rw [KTheory.finrank_eq_add_of_iso_biprod (T.mapIso e ≪≫ T.mapBiprod _ _), ih hW, add_one_mul]

/-- A monoidal category with an object `t` such that `t ⊗ t` is the direct sum of the unit and `t`
has no module category equivalent to the category of vector spaces: the dimension `d` of the action
of `t` would satisfy `d ^ 2 = d + 1`. -/
theorem false_of_action {C N : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [HasBinaryBiproducts C] [Category* N] [Preadditive N] [MonoidalLeftAction C N]
    (E : N ≌ FGModuleCat.{w} k) [E.functor.Additive]
    (h₁ : ∀ X : C, (MonoidalLeftAction.actionLeft N X).Additive)
    (h₂ : ∀ n : N, (MonoidalLeftAction.actionRight C n).Additive)
    {t : C} (b : t ⊗ t ≅ 𝟙_ C ⊞ t) : False := by
  let L : FGModuleCat.{w} k := FGModuleCat.of k k
  have hL : finrank k L = 1 := finrank_self k
  let S : N := E.inverse.obj L
  let T : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k :=
    E.inverse ⋙ MonoidalLeftAction.actionLeft N t ⋙ E.functor
  have := h₁ t
  have := h₂ S
  have : E.inverse.Additive := inferInstance
  have : T.Additive := inferInstance
  let F : C ⥤ FGModuleCat.{w} k := MonoidalLeftAction.actionRight C S ⋙ E.functor
  have : F.Additive := inferInstance
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  let e : T.obj (T.obj L) ≅ F.obj (𝟙_ C) ⊞ T.obj L :=
    E.functor.mapIso ((MonoidalLeftAction.actionLeft N t).mapIso
      (E.unitIso.symm.app (t ⊙ₗ S)) ≪≫ (αₗ t t S).symm) ≪≫ F.mapIso b ≪≫ F.mapBiprod _ _
  have h₀ : finrank k (F.obj (𝟙_ C)) = 1 :=
    (FGModuleCat.isoToLinearEquiv (E.functor.mapIso (λₗ S) ≪≫
      E.counitIso.app L)).finrank_eq.trans hL
  have key := (finrank_obj_eq T hL rfl).symm.trans (KTheory.finrank_eq_add_of_iso_biprod e)
  rw [h₀] at key
  generalize finrank k (T.obj L) = d at key
  obtain h | h := le_or_gt d 1
  · interval_cases d <;> simp at key
  · nlinarith

end FurtherNotions.FusionAlgebraExample
