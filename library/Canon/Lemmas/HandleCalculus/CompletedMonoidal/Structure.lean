/-
The symmetric monoidal structure given by completed formal sums of pairs.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.PureCells

/-!
# A completed tensor symmetric monoidal structure

`Completed.completedStructure k` assembles the reassociations, unitors and exchanges of the
completions of the formal sums of pairs into a `CompletedSymMonBicat`; in particular there is one
over every field.
-/

universe u

open CategoryTheory Bicategory TensorCat
open CategoryTheory.FinSemisimpleLinCat.Deligne (IsEqToHom isEqToHom_id)
open scoped CategoryTheory.Prod

namespace HandleCalculus.CompletedTensor.Completed

variable (k : Type u) [Field k]

set_option backward.isDefEq.respectTransparency false in
/-- The symmetric monoidal structure on Cauchy complete linear categories by the completions of
the formal sums of pairs: the 1-cells are the linear extensions of the evident assignments on
pairs and every 2-cell is the identity at pure tensors. -/
noncomputable def completedStructure : CompletedSymMonBicat k where
  monoidal := monoidalBicategory k
  symmetric := symmetricStructure k (tensorUnit k) (twoUnitors k)
  box := tensorBox k
  unitObj := one k
  unitObj_generates := exists_sum_one k
  assocPure _ _ _ := Iso.refl _
  assocPure_natural f g h :=
    ((Category.comp_id _).trans (assocHom_map_box f g h)).trans (Category.id_comp _).symm
  assocPure_map {C C' D D' E E'} F G K x y z := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | exact (eqAlong_assocNatIso F G K ((Functor.const (Ob C)).obj x)
          ((Functor.const (Ob C)).obj y) ((Functor.const (Ob C)).obj z)).out x
      | exact isEqToHom_id _
  leftPure _ := Iso.refl _
  leftPure_natural f :=
    ((Category.comp_id _).trans (leftHom_map_box f)).trans (Category.id_comp _).symm
  leftPure_map {C C'} F x := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | exact (eqAlong_leftNatIso ((Functor.const (Ob C)).obj x) F).out x
      | exact isEqToHom_id _
  rightPure _ := Iso.refl _
  rightPure_natural f :=
    ((Category.comp_id _).trans (rightHom_map_box f)).trans (Category.id_comp _).symm
  rightPure_map {C C'} F x := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | exact (eqAlong_rightNatIso ((Functor.const (Ob C)).obj x) F).out x
      | exact isEqToHom_id _
  braidPure _ _ := Iso.refl _
  braidPure_natural f g :=
    ((Category.comp_id _).trans (braidHom_map_box f g)).trans (Category.id_comp _).symm
  braidPure_map {C C' D D'} F G x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | exact (eqAlong_braidNatIso F G ((Functor.const (Ob C)).obj x)
          ((Functor.const (Ob C)).obj y)).out x
      | exact isEqToHom_id _
  pentagonator_pure {A A' C D} x y z t := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | exact (eqAlong_pentagonCell ((Functor.const (Ob A)).obj x)
          ((Functor.const (Ob A)).obj y) ((Functor.const (Ob A)).obj z)
          ((Functor.const (Ob A)).obj t)).out x
      | exact isEqToHom_id _
  leftUnitor_pure {A A'} x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | exact (eqAlong_leftTriangle ((Functor.const (Ob A)).obj x)
          ((Functor.const (Ob A)).obj y)).out x
      | exact isEqToHom_id _
  middleUnitor_pure {A A'} x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | exact (eqAlong_middleTriangle ((Functor.const (Ob A)).obj x)
          ((Functor.const (Ob A)).obj y)).out x
      | exact isEqToHom_id _
  rightUnitor_pure {A A'} x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | exact (eqAlong_rightTriangle ((Functor.const (Ob A)).obj x)
          ((Functor.const (Ob A)).obj y)).out x
      | exact isEqToHom_id _
  hexR_pure {A A' C} x y z := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | exact (eqAlong_hexagonR ((Functor.const (Ob A)).obj x)
          ((Functor.const (Ob A)).obj y) ((Functor.const (Ob A)).obj z)).out x
      | exact isEqToHom_id _
  hexS_pure {A A' C} x y z := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | exact (eqAlong_hexagonS ((Functor.const (Ob A)).obj x)
          ((Functor.const (Ob A)).obj y) ((Functor.const (Ob A)).obj z)).out x
      | exact isEqToHom_id _
      | apply isEqToHom_transpose_assoc
  syllepsis_pure {A A'} x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | exact (eqAlong_syllepsisCell ((Functor.const (Ob A)).obj x)
          ((Functor.const (Ob A)).obj y)).out x
      | exact isEqToHom_id _
      | apply isEqToHom_transpose_braid

end HandleCalculus.CompletedTensor.Completed

/-- The completed tensor product makes the Cauchy complete linear categories over any field a
symmetric monoidal bicategory. -/
theorem HandleCalculus.CompletedTensor.nonempty_completedSymMonBicat (k : Type u) [Field k] :
    Nonempty (HandleCalculus.CompletedTensor.CompletedSymMonBicat k) :=
  ⟨HandleCalculus.CompletedTensor.Completed.completedStructure k⟩
