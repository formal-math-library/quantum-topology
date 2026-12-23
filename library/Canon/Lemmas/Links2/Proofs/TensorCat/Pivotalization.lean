/-
The pivotalization of a fusion category: the one of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.TensorCat.FourthDual
import Canon.Other.Proofs.Category.Fusion.Pivotalization.Monoidal
import Canon.TensorCat.Pivotalization

/-!
# The pivotalization of a fusion category

The objects of the pivotalization of a fusion category `C` are the pairs of an object `V` and an
isomorphism `ψ : V ≅ Vᘁᘁ` with `ψᘁᘁ ∘ ψ` the canonical isomorphism with the fourth dual.  The
official version singles out this canonical isomorphism by its values on the simple objects, the one
of the proofs by exchanging the left and the right quantum trace.  Over an algebraically closed
field, where the official version is defined, the two are the same, and the two pivotalizations are
equivalent monoidal categories.

## Main results

* `Published2.Links.TensorCat.pivotalizationEquivalence`: the equivalence, the identity on the
  underlying objects, isomorphisms and morphisms, and its monoidal structure.
* `Published2.Links.TensorCat.canonicalIso_eq_canonicalFourthDual`: the canonical isomorphisms.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.TensorCat

universe w v u

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] Canon.unitChosenDual

section Canonical

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- The canonical isomorphism of a fusion category with the fourth dual is the one of the official
pivotalization. -/
theorem canonicalIso_eq_canonicalFourthDual (X : C) :
    (pivotalization.canonicalIso k C).1 X = canonicalFourthDual k C X := by
  have h : pivotalization.IsCanonical k (⟨(canonicalFourthDual.family k C).1,
      (canonicalFourthDual.family k C).2.1, (canonicalFourthDual.family k C).2.2.1⟩ :
      pivotalization.FourthDualIso C) := fun X _ a ha => by
    refine (canonicalFourthDual.family k C).simple X a ?_
    have hunit := IsTensor.unit_end (k := k) (C := C)
    rw [trace_rightComp_of_bijective_algebraMap k hunit,
      trace_rightComp_of_bijective_algebraMap k hunit] at ha
    rw [← endScalar_smul_id_eq hunit (quantumTraceB a.hom), ha, endScalar_smul_id_eq hunit]
  rw [← pivotalization.eq_canonicalIso k C h]
  rfl

end Canonical

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [Canon.IsFusionCategory k C] [TensorCat.IsFusion k C]

/-- **The pivotalization of a fusion category in the proofs is equivalent to the official one**,
over an algebraically closed field.  The functor keeps the underlying object and its isomorphism
with the double dual, and the underlying morphism. -/
noncomputable def pivotalizationEquivalence :
    Canon.Pivotalization k C ≌ (pivotalization k C).1 where
  functor :=
    { obj X := ⟨X.obj, X.iso, by
        rw [canonicalIso_eq_canonicalFourthDual, ← FourthDual.fourthDualIso_hom_app]
        exact X.iso_comp⟩
      map f := ⟨f.hom, f.comm⟩ }
  inverse :=
    { obj X := ⟨X.obj, X.iso, by
        rw [FourthDual.fourthDualIso_hom_app, ← canonicalIso_eq_canonicalFourthDual]
        exact X.comp_eq⟩
      map f := ⟨f.1, f.2⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := Subtype.ext (Category.id_comp (𝟙 X.obj))

variable {k C} in
/-- The isomorphism of a tensor product with its double dual is the same in the two versions. -/
theorem iso_tensorObj (X Y : Canon.Pivotalization k C) :
    (X ⊗ Y).iso.hom = (pivotalization.Obj.tensorObj ((pivotalizationEquivalence k C).functor.obj X)
      ((pivotalizationEquivalence k C).functor.obj Y)).iso.hom := by
  have h : (Canon.doubleDualTensorIso X.obj Y.obj).inv = inv (doubleDualTensorHom X.obj Y.obj) :=
    IsIso.eq_inv_of_hom_inv_id (Canon.doubleDualTensorIso X.obj Y.obj).hom_inv_id
  exact congrArg ((X.iso.hom ⊗ₘ Y.iso.hom) ≫ ·) h

/-- The equivalence respects the tensor products: the two have the same underlying object. -/
noncomputable instance : (pivotalizationEquivalence k C).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (pivotalization k C).1)
      μIso X Y := pivotalization.Obj.isoMk (Iso.refl (X.obj ⊗ Y.obj)) (by
        refine (Category.id_comp _).trans ((iso_tensorObj X Y).trans ?_)
        refine ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)).symm
        exact doubleDual_id (X.obj ⊗ Y.obj))
      μIso_hom_natural_left {X Y} f Z := Subtype.ext (by
        change (f.hom ▷ Z.obj) ≫ 𝟙 _ = 𝟙 _ ≫ (f ▷ Z).hom
        simp)
      μIso_hom_natural_right {X Y} Z f := Subtype.ext (by
        change (Z.obj ◁ f.hom) ≫ 𝟙 _ = 𝟙 _ ≫ (Z ◁ f).hom
        simp)
      associativity X Y Z := Subtype.ext (by
        change 𝟙 _ ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X Y Z).hom.hom =
          (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 _ ≫ 𝟙 _
        simp)
      left_unitality X := Subtype.ext (by
        change (λ_ X.obj).hom = 𝟙 _ ▷ X.obj ≫ 𝟙 _ ≫ (λ_ X).hom.hom
        simp)
      right_unitality X := Subtype.ext (by
        change (ρ_ X.obj).hom = X.obj ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X).hom.hom
        simp) }

end Published2.Links.TensorCat
