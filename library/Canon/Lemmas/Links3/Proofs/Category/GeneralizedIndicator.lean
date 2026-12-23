import Canon.FrobeniusSchur.Generalized
import Canon.Lemmas.Links3.Proofs.Category.FrobeniusSchurExponent
import Canon.Other.Proofs.Category.FSIndicator.Generalized

/-!
# Generalized Frobenius–Schur indicators

For an object `X` of the Drinfeld centre of a pivotal category, the proofs rotate the morphisms
`X ⟶ V^⊗n` by partial traces.  Along the identification of the two versions of the tensor powers
these are the official rotations, so the generalized indicators agree.

## Main results

* `Published3.Links.GeneralizedIndicator.conj_rotateForward`, `conj_rotateBackward`: the rotations
  by one step agree.
* `Published3.Links.GeneralizedIndicator.conj_rotationPow`: their powers agree.
* `Published3.Links.GeneralizedIndicator.generalizedIndicator_eq`: the indicators agree.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.GeneralizedIndicator

open FSExponent FrobeniusSchur

universe w v u

section PartialTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Canon.PivotalCategory C] {X Y Z V : C}

/-- The left partial trace is natural in the target. -/
theorem leftPartialTrace_comp (f : V ⊗ X ⟶ V ⊗ Y) (g : Y ⟶ Z) :
    Canon.leftPartialTrace V f ≫ g = Canon.leftPartialTrace V (f ≫ V ◁ g) := by
  simp only [Canon.leftPartialTrace, Category.assoc, whiskerLeft_comp]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]

/-- The right partial trace is natural in the target. -/
theorem rightPartialTrace_comp (f : X ⊗ V ⟶ Y ⊗ V) (g : Y ⟶ Z) :
    Canon.rightPartialTrace V f ≫ g = Canon.rightPartialTrace V (f ≫ g ▷ V) := by
  simp only [Canon.rightPartialTrace, Category.assoc, comp_whiskerRight]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, associator_naturality_left_assoc]

end PartialTrace

section Rebracketing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X V T T' : C}

/-- A change of the tensor power in the rotation. -/
theorem comp_whiskerRight_comp (b : V ⊗ X ⟶ X ⊗ V) (f : X ⟶ T) {s : T ⊗ V ⟶ V ⊗ T}
    {s' : T' ⊗ V ⟶ V ⊗ T'} {e : T ⟶ T'} (h : s ≫ V ◁ e = e ▷ V ≫ s') :
    (b ≫ f ▷ V ≫ s) ≫ V ◁ e = b ≫ (f ≫ e) ▷ V ≫ s' := by
  simp [h]

/-- A change of the tensor power in the reverse rotation. -/
theorem comp_whiskerLeft_comp (b : X ⊗ V ⟶ V ⊗ X) (f : X ⟶ T) {s : T ⊗ V ≅ V ⊗ T}
    {s' : T' ⊗ V ≅ V ⊗ T'} {e : T ⟶ T'} (h : s.hom ≫ V ◁ e = e ▷ V ≫ s'.hom) :
    (b ≫ V ◁ f ≫ s.inv) ≫ e ▷ V = b ≫ V ◁ (f ≫ e) ≫ s'.inv := by
  have h' : s.inv ≫ e ▷ V = V ◁ e ≫ s'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]
  simp [h']

end Rebracketing

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] (X : Center C) (V : C) (n : ℕ)

/-- The morphisms from an object `X` of the centre to the two versions of the power `V^⊗n`. -/
def powerEquiv : (X.1 ⟶ Canon.tensorPow V n) ≃ₗ[k] (X.1 ⟶ BraidRep.tensorPow V n) :=
  Linear.homCongr k (Iso.refl X.1) (tensorPowIso V n)

/-- The comparison follows a morphism by the isomorphism of the tensor powers. -/
theorem powerEquiv_apply (f : X.1 ⟶ Canon.tensorPow V n) :
    powerEquiv k X V n f = f ≫ (tensorPowIso V n).hom :=
  congrArg (· ≫ (tensorPowIso V n).hom) (Category.id_comp f)

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]

/-- **The rotation** that carries the first tensor factor to the last place is the official one. -/
theorem conj_rotateForward :
    letI := PivotalCategoryB.toOther C
    (powerEquiv k X V n).conj (Canon.rotateForward k X V n) = genIndicator.rotation k X V n := by
  let := PivotalCategoryB.toOther C
  refine LinearMap.ext fun g => ?_
  obtain ⟨f, rfl⟩ := (powerEquiv k X V n).surjective g
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, powerEquiv_apply,
    powerEquiv_apply]
  exact (leftPartialTrace_comp _ _).trans (congrArg (Canon.leftPartialTrace V)
    (comp_whiskerRight_comp _ f (tensorPowSuccIso_hom V n)))

/-- **The reverse rotation**, which carries the last tensor factor to the first place, is the
official one. -/
theorem conj_rotateBackward :
    letI := PivotalCategoryB.toOther C
    (powerEquiv k X V n).conj (Canon.rotateBackward k X V n) =
      genIndicator.rotationInv k X V n := by
  let := PivotalCategoryB.toOther C
  refine LinearMap.ext fun g => ?_
  obtain ⟨f, rfl⟩ := (powerEquiv k X V n).surjective g
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, powerEquiv_apply,
    powerEquiv_apply]
  exact (rightPartialTrace_comp _ _).trans (congrArg (Canon.rightPartialTrace V)
    (comp_whiskerLeft_comp _ f (tensorPowSuccIso_hom V n)))

/-- **The powers of the rotation** are the official ones, for every integer. -/
theorem conj_rotationPow (l : ℤ) :
    letI := PivotalCategoryB.toOther C
    (powerEquiv k X V n).conj (Canon.rotationPow k X V n l) =
      genIndicator.rotationPow k X V n l := by
  let := PivotalCategoryB.toOther C
  have hpow (A : Module.End k (X.1 ⟶ Canon.tensorPow V n)) (j : ℕ) :
      (powerEquiv k X V n).conj (A ^ j) = (powerEquiv k X V n).conj A ^ j :=
    map_pow (powerEquiv k X V n).conjRingEquiv A j
  obtain j | j := l
  · exact (hpow _ j).trans (congrArg (· ^ j) (conj_rotateForward k X V n))
  · exact (hpow _ (j + 1)).trans (congrArg (· ^ (j + 1)) (conj_rotateBackward k X V n))

/-- **The generalized indicators agree.** -/
theorem generalizedIndicator_eq (m l : ℤ) :
    letI := PivotalCategoryB.toOther C
    Canon.generalizedIndicator k X V m l = genIndicator k X V m l := by
  let := PivotalCategoryB.toOther C
  obtain n | n := m
  · exact (LinearMap.trace_conj' _ (powerEquiv k X V n)).symm.trans
      (congrArg _ (conj_rotationPow k X V n l))
  · exact (LinearMap.trace_conj' _ (powerEquiv k X (Vᘁ : C) (n + 1))).symm.trans
      (congrArg _ (conj_rotationPow k X (Vᘁ : C) (n + 1) (-l)))

end Published3.Links.GeneralizedIndicator
