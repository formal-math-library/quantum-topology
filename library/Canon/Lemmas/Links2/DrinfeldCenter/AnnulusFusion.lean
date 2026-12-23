import Canon.Lemmas.Center.TubeUnit
import Canon.Lemmas.Links2.DrinfeldCenter.AnnularNet
import Canon.Lemmas.Links2.DrinfeldCenter.InductionExists
import Canon.Lemmas.TensorCat.TubeSemisimple
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# String nets on the annulus over a fusion category

Over a pivotal fusion category the string nets on the annulus from `V` to `W` are the morphisms
of the Drinfeld centre from the induction of `V` to the induction of `W`.

## Main results

* `Published2.DrinfeldCenter.tubeUnit_comp_map_indDesc`: the action of a net in terms of the
  explicit induction `⨁ᵢ X' i ⊗ V ⊗ X i`.
* `Published2.DrinfeldCenter.inducedByNet_bijective`: the map from the nets to the morphisms of
  the centre is a bijection.
-/

universe w' w v u

noncomputable section

namespace Published2.DrinfeldCenter

open CategoryTheory CategoryTheory.Limits MonoidalCategory DirectSum TensorCat
open TensorCat.MoritaCentre CenterInduction
open TensorCat.DrinfeldCenter (forget halfBraiding)

attribute [local instance] PivotalCategoryB.leftDualPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C]

/-- The action of the net `f` on a morphism `g : W ⟶ Y` to an object of the centre is the morphism
`tubeUnit f` to the explicit induction of `W`, followed by the morphism of the centre that
corresponds to `g`. -/
theorem tubeUnit_comp_map_indDesc {k : Type w'} [Semiring k] [Linear k C] [MonoidalLinear k C]
    [HasFiniteBiproducts C] {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C)
    [∀ i, ExactPairing (X i) (X' i)] (h : IsSplitSemisimple k X) (Y : DrinfeldCenter C)
    {V W Z : C} (f : Z ⊗ V ⟶ W ⊗ Z) (g : W ⟶ (forget C).obj Y) :
    tubeUnit X' h Z (Zᘁ : C) f ≫ (forget C).map (indDesc X' h g) = closeNet Y f g := by
  refine (Category.assoc _ _ _).trans ((congrArg (tubeBend Z (Zᘁ : C) f ≫ ·)
    (iota_adjHom X' h (show Center C from Y).2 g Z (Zᘁ : C))).trans ?_)
  dsimp only [tubeBend, adjComp, closeNet, Pivotal.leftPartialTrace]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rfl

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- Composition with the identity of an object of the centre. -/
theorem comp_forget_map_id {V : C} (Y : DrinfeldCenter C) (g : V ⟶ (forget C).obj Y) :
    g ≫ (forget C).map (𝟙 Y) = g := by
  rw [(forget C).map_id, Category.comp_id]

section Family

variable {k : Type w'} [Semiring k] [Linear k C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  (h : IsSplitSemisimple k X)

/-- The unit of the explicit induction, with its target written as an object under the centre. -/
def indUnit (W : C) : W ⟶ (forget C).obj (indCenter X' h W) :=
  CenterInduction.inductionUnit X' W h

/-- The action of the net `f` on the unit of the explicit induction is `tubeUnit f`. -/
theorem closeNet_indUnit {V W Z : C} (f : Z ⊗ V ⟶ W ⊗ Z) :
    closeNet (indCenter X' h W) f (indUnit X' h W) = tubeUnit X' h Z (Zᘁ : C) f := by
  have h1 : indDesc X' h (indUnit X' h W) = 𝟙 _ :=
    indCenter_hom_ext X' h ((inductionUnit_indDesc X' h (indUnit X' h W)).trans
      (comp_forget_map_id _ (indUnit X' h W)).symm)
  rw [← tubeUnit_comp_map_indDesc X' h, h1]
  exact comp_forget_map_id (indCenter X' h W) _

end Family

section Fusion

variable (k : Type w') [Field k] [IsAlgClosed k] [Linear k C] [MonoidalLinear k C] [IsFusion k C]

open scoped Classical in
/-- The morphisms from `V` to the explicit induction of `W` are the families of cut nets whose
strands across the radius are the representatives of the classes of simple objects. -/
theorem bijective_netAction_indUnit [Fintype (SimpleClass C)] [HasFiniteBiproducts C]
    (h : IsSplitSemisimple k fun a : SimpleClass C => a.out) (V W : C) :
    Function.Bijective fun x : Tube.Hom k V W =>
      netAction k (indCenter (fun a : SimpleClass C => (a.outᘁ : C)) h W) V W x
        (indUnit (fun a : SimpleClass C => (a.outᘁ : C)) h W) := by
  let X' := fun a : SimpleClass C => (a.outᘁ : C)
  let A : (⨁ a : SimpleClass C, (a.out ⊗ V ⟶ W ⊗ a.out)) →ₗ[k] (V ⟶ indObj _ X' W) :=
    ((netAction k (indCenter X' h W) V W).flip (indUnit X' h W)) ∘ₗ
      (Tube.fusionEquiv k V W).toLinearMap
  have key : ∀ (a : SimpleClass C) (f : a.out ⊗ V ⟶ W ⊗ a.out),
      A (lof k _ _ a f) = tubeBend a.out (X' a) f ≫ inj _ X' W a := by
    intro a f
    change netAction k (indCenter X' h W) V W (Tube.fusionEquiv k V W (lof k _ _ a f))
      (indUnit X' h W) = _
    rw [Tube.fusionEquiv_lof, netAction_mk, closeNet_indUnit, tubeUnit, ← iota_family X' W h]
  have hproj : ∀ x b, A x ≫ prj _ X' W b = tubeBend b.out (X' b) (x b) := by
    intro x b
    induction x using DirectSum.induction_on with
    | zero => simp [tubeBend]
    | of a f =>
      change A (lof k _ _ a f) ≫ _ = tubeBend b.out (X' b)
        (lof k (SimpleClass C) (fun a => (a.out ⊗ V ⟶ W ⊗ a.out)) a f b)
      rw [key, Category.assoc]
      by_cases hab : a = b
      · subst hab
        rw [biproduct.ι_π_self, Category.comp_id, lof_apply]
      · rw [biproduct.ι_π_ne _ hab, comp_zero, lof_eq_of, of_eq_of_ne _ _ _ (Ne.symm hab)]
        simp [tubeBend]
    | add x y hx hy =>
      rw [map_add, Preadditive.add_comp, hx, hy, DirectSum.add_apply, tubeBend_add]
  have hA : Function.Bijective A := by
    refine ⟨fun x y hxy => DFinsupp.ext fun b => ?_, fun g => ⟨∑ a, lof k _ _ a
      (tubeUnbend a.out (X' a) (g ≫ prj _ X' W a)), ?_⟩⟩
    · rw [← tubeUnbend_tubeBend b.out (X' b) (x b), ← tubeUnbend_tubeBend b.out (X' b) (y b),
        ← hproj, ← hproj, hxy]
    · rw [map_sum]
      simp only [key, tubeBend_tubeUnbend, Category.assoc]
      rw [← Preadditive.comp_sum]
      exact (congrArg (g ≫ ·) (prj_inj_total X' W)).trans (Category.comp_id g)
  have hcomp := hA.comp (Tube.fusionEquiv k V W).symm.bijective
  have e : ∀ x, netAction k (indCenter X' h W) V W x (indUnit X' h W) =
      A ((Tube.fusionEquiv k V W).symm x) := fun x => by
    change _ = netAction k (indCenter X' h W) V W (Tube.fusionEquiv k V W
      ((Tube.fusionEquiv k V W).symm x)) (indUnit X' h W)
    rw [LinearEquiv.apply_symm_apply]
  exact ⟨fun x y hxy => hcomp.1 ((e x).symm.trans (hxy.trans (e y))),
    fun g => (hcomp.2 g).imp fun x hx => (e x).trans hx⟩

/-- Over a pivotal fusion category the string nets on the annulus from `V` to `W` are the morphisms
of the Drinfeld centre from the induction of `V` to the induction of `W`. -/
theorem inducedByNet_bijective [(forget C).IsRightAdjoint] (V W : C) :
    Function.Bijective (inducedByNet k (V := V) (W := W)) := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h := isSplitSemisimple_out k (inferInstance : IsFusion k C)
  have hb : HasFiniteBiproducts C := by
    obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact Abelian.hasFiniteBiproducts
  let X' := fun a : SimpleClass C => (a.outᘁ : C)
  let e := (Adjunction.ofIsRightAdjoint (forget C)).leftAdjointUniq (indFunctorAdjunction X' h)
  have he : (inductionUnit C).app W ≫ (forget C).map (e.hom.app W) = indUnit X' h W :=
    (Adjunction.unit_leftAdjointUniq_hom_app _ _ W).trans (comp_forget_map_id _ (indUnit X' h W))
  have hE : Function.Bijective fun x : Tube.Hom k V W =>
      netAction k ((induction C).obj W) V W x ((inductionUnit C).app W) := by
    have hbij := bijective_netAction_indUnit k h V W
    have hx : ∀ x : Tube.Hom k V W, netAction k ((induction C).obj W) V W x
        ((inductionUnit C).app W) ≫ (forget C).map (e.hom.app W) =
          netAction k (indCenter X' h W) V W x (indUnit X' h W) := fun x =>
      (netAction_comp_map k x _ (e.hom.app W)).trans (congrArg _ he)
    have hi : Function.Bijective fun g : V ⟶ (forget C).obj ((induction C).obj W) =>
        g ≫ (forget C).map (e.hom.app W) :=
      ((forget C).mapIso (e.app W)).homToEquiv.bijective
    refine (Function.Bijective.of_comp_iff' hi _).1 ?_
    exact ⟨fun x y hxy => hbij.1 ((hx x).symm.trans (hxy.trans (hx y))),
      fun g => (hbij.2 g).imp fun x hg => (hx x).trans hg⟩
  exact (inductionHomEquiv k V ((induction C).obj W)).symm.bijective.comp hE

end Fusion

end Published2.DrinfeldCenter
