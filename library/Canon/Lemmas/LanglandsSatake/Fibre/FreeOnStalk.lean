import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkFrameModule
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.SectionsGenerator

/-!
# Stalks of free D-modules on opens

At a point of an open `U` the stalk of the free sheaf of D-modules on `U` is free on the germ of
its universal section.

## Main results

* `LanglandsSatake.bijective_smul_germ_freeOnSection`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry SheafOfModules
  LanglandsStatement

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- **The stalk of the free sheaf on `U` at a point of `U` is free on the germ of its section.** -/
theorem bijective_smul_germ_freeOnSection {U : X.left.Opens} {x : X.left} (hx : x ∈ U) :
    Function.Bijective fun P : OperatorStalk X x =>
      P • moduleGerm X (freeOn (differentialOperatorSheaf X) U) x hx
        (freeOnSection (differentialOperatorSheaf X) U) := by
  let F := freeOn (differentialOperatorSheaf X) U
  let g : F.val.obj (op U) := freeOnSection (differentialOperatorSheaf X) U
  have e : ∀ {W : X.left.Opens} (h : W ≤ U) (hW : x ∈ W) (a : differentialOperatorsOn X W),
      moduleGerm X F x hW (a • restrictModule X F h g) =
        operatorGerm X x hW a • moduleGerm X F x hx g := fun h hW a =>
    (moduleGerm_smul X F x hW a _).trans
      (congrArg (operatorGerm X x hW a • ·) (moduleGerm_restrict X F x hx h hW g))
  refine ⟨fun P Q hPQ => ?_, fun y => ?_⟩
  · obtain ⟨W, hxW, a, rfl⟩ := exists_operatorGerm_eq X x P
    obtain ⟨W', hxW', b, rfl⟩ := exists_operatorGerm_eq X x Q
    have hxV : x ∈ W ⊓ W' ⊓ U := ⟨⟨hxW, hxW'⟩, hx⟩
    let a' := restrictOperators X (inf_le_left.trans inf_le_left : W ⊓ W' ⊓ U ≤ W) a
    let b' := restrictOperators X (inf_le_left.trans inf_le_right : W ⊓ W' ⊓ U ≤ W') b
    have ha : operatorGerm X x hxV a' = operatorGerm X x hxW a :=
      operatorGerm_restrict X x hxW _ hxV a
    have hb : operatorGerm X x hxV b' = operatorGerm X x hxW' b :=
      operatorGerm_restrict X x hxW' _ hxV b
    have h : moduleGerm X F x hxV (a' • restrictModule X F inf_le_right g) =
        moduleGerm X F x hxV (b' • restrictModule X F inf_le_right g) := by
      rw [e inf_le_right hxV, e inf_le_right hxV, ha, hb]
      exact hPQ
    obtain ⟨T, hxT, i, j, hij⟩ := TopCat.Presheaf.germ_eq F.val.presheaf x hxV hxV _ _ h
    have hT : T ≤ U := i.le.trans inf_le_right
    have h' : restrictOperators X i.le a' • restrictSection F hT g =
        restrictOperators X i.le b' • restrictSection F hT g := by
      refine Eq.trans ?_ (hij.trans ?_)
      · refine Eq.trans ?_ (presheaf_map_smul F i a' _).symm
        exact congrArg (restrictOperators X i.le a' • ·)
          (restrictSection_restrictSection F i.le inf_le_right g).symm
      · refine (presheaf_map_smul F j b' _).trans ?_
        exact congrArg (restrictOperators X i.le b' • ·)
          (restrictSection_restrictSection F j.le inf_le_right g)
    have h'' := (bijective_smul_restrictSection (R := differentialOperatorSheaf X) U hT).1 h'
    change operatorGerm X x hxW a = operatorGerm X x hxW' b
    rw [← ha, ← hb, ← operatorGerm_restrict X x hxV i.le hxT a', h'',
      operatorGerm_restrict X x hxV i.le hxT b']
  · obtain ⟨W, hxW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.val.presheaf y
    have hxV : x ∈ W ⊓ U := ⟨hxW, hx⟩
    obtain ⟨a, ha⟩ := (bijective_smul_restrictSection (R := differentialOperatorSheaf X) U
      (inf_le_right : W ⊓ U ≤ U)).2 (restrictModule X F (inf_le_left : W ⊓ U ≤ W) s)
    refine ⟨operatorGerm X x hxV a, (e inf_le_right hxV a).symm.trans ?_⟩
    exact (congrArg (moduleGerm X F x hxV) ha).trans (moduleGerm_restrict X F x hxW _ hxV s)

end LanglandsSatake

end
