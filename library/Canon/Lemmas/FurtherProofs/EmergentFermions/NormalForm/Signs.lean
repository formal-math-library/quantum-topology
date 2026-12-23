import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Points
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Squares
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.SimpleUnit
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Signs of associators

Every associator of the tensor product of the delooping of a fermion passes the fermion of each of
its three variables as the braiding does, up to a sign.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.exists_associatorSigns`: the signs exist.
-/

universe w₁ w v₁ v u₁ u

open CategoryTheory MonoidalCategory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

theorem sign_injective {ε ε' : ZMod 2} (h : sign ε = sign ε') : ε = ε' := by
  obtain rfl | rfl := bit_cases ε <;> obtain rfl | rfl := bit_cases ε'
  · rfl
  · norm_num at h
  · norm_num at h
  · rfl

theorem exists_sign_eq {s : ℂ} (h : s * s = 1) : ∃ ε, sign ε = s := by
  obtain rfl | rfl := mul_self_eq_one_iff.1 h
  · exact ⟨0, sign_zero⟩
  · exact ⟨1, sign_one⟩

/-- An isomorphism passes an invertible object as the braiding does, up to a scalar. -/
theorem exists_passes [TensorCat.IsFusion ℂ M] {X Y Z A : M} (hA : TensorCat.IsInvertible A)
    [Simple Z] (u : X ≅ Z) (v : Y ≅ Z) (n : X ⊗ A ≅ A ⊗ Y) :
    ∃ s, Passes s u.hom v.hom n.hom := by
  have := TensorCat.IsInvertible.simple_tensor_right ℂ hA Z
  obtain ⟨s, hs⟩ := TensorCat.exists_smul_id_eq (k := ℂ)
    (TensorCat.IsLocallyFinite.bijective_algebraMap_end ℂ (Z ⊗ A))
    (u.inv ▷ A ≫ n.hom ≫ A ◁ v.hom ≫ (β_ Z A).inv)
  refine ⟨s, ?_⟩
  have h : n.hom ≫ A ◁ v.hom = u.hom ▷ A ≫ (s • 𝟙 (Z ⊗ A)) ≫ (β_ Z A).hom := by
    rw [hs]
    simp
  rw [Passes, h, Linear.smul_comp, Category.id_comp, Linear.comp_smul]

namespace FermionLines

variable (F : FermionLines M)

/-- Two fermions cancel. -/
def cancel : F.line 1 ⊗ F.line 1 ≅ 𝟙_ M :=
  F.mul (c := 0) (CharTwo.add_self_eq_zero 1) ≪≫ F.unit.symm

theorem isInvertible : TensorCat.IsInvertible (F.line 1) := .of_tensorIso F.cancel F.cancel

end FermionLines

namespace FermionDelooping

open StepDelooping

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M} {K : Type w} [Group K]
  {c : CentralInvolution K}

theorem isInvertible_obj {x y : FermionDelooping F c} {a : x ⟶ y} (h : Bicategory.IsEquivalence a) :
    TensorCat.IsInvertible (Hom.obj a) := by
  obtain ⟨b, ⟨i⟩, ⟨j⟩⟩ := h
  exact .of_tensorIso (Y := Hom.obj b) (morIso i.symm) (morIso j)

/-- Two fermions of an object cancel. -/
def loopCancel (x : FermionDelooping F c) : loop F x ≫ loop F x ≅ 𝟙 x := homIso F.cancel

/-- A transformation has a sign at a 1-morphism of order two that goes to the fermion. -/
theorem exists_hasSign [TensorCat.IsFusion ℂ M] {A : Type u₁} [Bicategory.{w₁, v₁} A]
    {G G' : A ⥤ᵖ FermionDelooping F c} (θ : G ⟶ G') {x : A}
    (hx : Bicategory.IsEquivalence (θ.app x)) {f : x ⟶ x} (i : f ≫ f ≅ 𝟙 x)
    (u : G.map f ≅ loop F (G.obj x)) (v : G'.map f ≅ loop F (G'.obj x))
    (hG : (mor (G.mapComp f f).hom ≫ (mor u.hom ⊗ₘ mor u.hom)) ≫ F.cancel.hom =
      mor (G.map₂ i.hom ≫ (G.mapId x).hom))
    (hG' : (mor (G'.mapComp f f).hom ≫ (mor v.hom ⊗ₘ mor v.hom)) ≫ F.cancel.hom =
      mor (G'.map₂ i.hom ≫ (G'.mapId x).hom)) : ∃ ε, HasSign ε u v (θ.naturality f) := by
  have hA := isInvertible_obj hx
  have := TensorCat.IsFusion.simple_unit ℂ M
  have := F.simple_line 1
  obtain ⟨s, hs⟩ := exists_passes hA (Z := F.line 1) (morIso u) (morIso v)
    (morIso (θ.naturality f))
  have hs' : SquarePasses (Z := F.line 1) s (mor u.hom) (mor v.hom) (θ.naturality f) := hs
  obtain ⟨ε, rfl⟩ := exists_sign_eq (hs'.mul_self θ i F.cancel.hom hG hG' fun hz =>
    TensorCat.not_isInvertible_of_isZero hz (id_nonzero _) hA)
  exact ⟨ε, hs⟩

section Signs

variable [TensorCat.IsFusion ℂ M] (a : Bicategory.Equivalence (tensorLeftAssoc (tensor (F.steps c)))
    (tensorRightAssoc (tensor (F.steps c)))) (x y z : FermionDelooping F c)

theorem exists_sign_first : ∃ ε, HasSign ε
    ((withAssociator a).tensorHomIso (fstLoop x y) (Iso.refl (𝟙 z)) ≪≫
      fstLoop ((tensor (F.steps c)).obj (x, y)) z)
    ((withAssociator a).tensorHomIso (Iso.refl (loop F x)) ((withAssociator a).tensorIdIso y z) ≪≫
      fstLoop x ((tensor (F.steps c)).obj (y, z)))
    ((withAssociator a).assocNat (loop F x) (𝟙 y) (𝟙 z)) := by
  refine exists_hasSign a.hom (FurtherNotions.UnitUnique.isEquivalence_assocApp (S := withAssociator a)
    x y z) (f := (loop F x ×ₘ 𝟙 y) ×ₘ 𝟙 z)
    (Iso.prod (Iso.prod (loopCancel x) (Bicategory.leftUnitor (𝟙 y))) (Bicategory.leftUnitor (𝟙 z)))
    _ _ ?_ ?_
  · change (((tensorμ (F.line 1) (F.line 1) (𝟙_ M) (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M ⊗ 𝟙_ M)) ≫
      tensorμ (F.line 1 ⊗ 𝟙_ M) (F.line 1 ⊗ 𝟙_ M) (𝟙_ M) (𝟙_ M)) ≫
      ((((ρ_ (F.line 1)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (F.line 1)).hom) ⊗ₘ
        (((ρ_ (F.line 1)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (F.line 1)).hom))) ≫ F.cancel.hom =
      ((F.cancel.hom ⊗ₘ (λ_ (𝟙_ M)).hom) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫
        ((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (λ_ (𝟙_ M)).hom
    rw [tensorμ, tensorμ, braiding_tensorUnit_right, braiding_tensorUnit_right]
    monoidal
  · change (((𝟙 (F.line 1 ⊗ F.line 1) ⊗ₘ (𝟙 (𝟙_ M ⊗ 𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M ⊗ 𝟙_ M))) ≫
      (𝟙 (F.line 1 ⊗ F.line 1) ⊗ₘ tensorμ (𝟙_ M) (𝟙_ M) (𝟙_ M) (𝟙_ M)) ≫
        tensorμ (F.line 1) (F.line 1) (𝟙_ M ⊗ 𝟙_ M) (𝟙_ M ⊗ 𝟙_ M)) ≫
      (((𝟙 (F.line 1) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (ρ_ (F.line 1)).hom) ⊗ₘ
        ((𝟙 (F.line 1) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (ρ_ (F.line 1)).hom))) ≫ F.cancel.hom =
      (F.cancel.hom ⊗ₘ ((λ_ (𝟙_ M)).hom ⊗ₘ (λ_ (𝟙_ M)).hom)) ≫
        (𝟙 (𝟙_ M) ⊗ₘ (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M))) ≫ (𝟙 (𝟙_ M) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (λ_ (𝟙_ M)).hom
    simp only [tensorμ, braiding_tensorUnit_right, BraidedCategory.braiding_tensor_right_hom]
    monoidal

theorem exists_sign_second : ∃ ε, HasSign ε
    ((withAssociator a).tensorHomIso (sndLoop x y) (Iso.refl (𝟙 z)) ≪≫
      fstLoop ((tensor (F.steps c)).obj (x, y)) z)
    ((withAssociator a).tensorHomIso (Iso.refl (𝟙 x)) (fstLoop y z) ≪≫
      sndLoop x ((tensor (F.steps c)).obj (y, z)))
    ((withAssociator a).assocNat (𝟙 x) (loop F y) (𝟙 z)) := by
  refine exists_hasSign a.hom (FurtherNotions.UnitUnique.isEquivalence_assocApp (S := withAssociator a)
    x y z) (f := (𝟙 x ×ₘ loop F y) ×ₘ 𝟙 z)
    (Iso.prod (Iso.prod (Bicategory.leftUnitor (𝟙 x)) (loopCancel y)) (Bicategory.leftUnitor (𝟙 z)))
    _ _ ?_ ?_
  · change (((tensorμ (𝟙_ M) (𝟙_ M) (F.line 1) (F.line 1) ⊗ₘ 𝟙 (𝟙_ M ⊗ 𝟙_ M)) ≫
      tensorμ (𝟙_ M ⊗ F.line 1) (𝟙_ M ⊗ F.line 1) (𝟙_ M) (𝟙_ M)) ≫
      ((((λ_ (F.line 1)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (F.line 1)).hom) ⊗ₘ
        (((λ_ (F.line 1)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (F.line 1)).hom))) ≫ F.cancel.hom =
      (((λ_ (𝟙_ M)).hom ⊗ₘ F.cancel.hom) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫
        ((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (λ_ (𝟙_ M)).hom
    simp only [tensorμ, braiding_tensorUnit_right, braiding_tensorUnit_left]
    monoidal
  · change (((𝟙 (𝟙_ M ⊗ 𝟙_ M) ⊗ₘ (𝟙 (F.line 1 ⊗ F.line 1) ⊗ₘ 𝟙 (𝟙_ M ⊗ 𝟙_ M))) ≫
      (𝟙 (𝟙_ M ⊗ 𝟙_ M) ⊗ₘ tensorμ (F.line 1) (F.line 1) (𝟙_ M) (𝟙_ M)) ≫
        tensorμ (𝟙_ M) (𝟙_ M) (F.line 1 ⊗ 𝟙_ M) (F.line 1 ⊗ 𝟙_ M)) ≫
      (((𝟙 (𝟙_ M) ⊗ₘ (ρ_ (F.line 1)).hom) ≫ (λ_ (F.line 1)).hom) ⊗ₘ
        ((𝟙 (𝟙_ M) ⊗ₘ (ρ_ (F.line 1)).hom) ≫ (λ_ (F.line 1)).hom))) ≫ F.cancel.hom =
      ((λ_ (𝟙_ M)).hom ⊗ₘ (F.cancel.hom ⊗ₘ (λ_ (𝟙_ M)).hom)) ≫
        (𝟙 (𝟙_ M) ⊗ₘ (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M))) ≫ (𝟙 (𝟙_ M) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (λ_ (𝟙_ M)).hom
    simp only [tensorμ, braiding_tensorUnit_right, braiding_tensorUnit_left]
    monoidal

theorem exists_sign_third : ∃ ε, HasSign ε
    ((withAssociator a).tensorHomIso ((withAssociator a).tensorIdIso x y) (Iso.refl (loop F z)) ≪≫
      sndLoop ((tensor (F.steps c)).obj (x, y)) z)
    ((withAssociator a).tensorHomIso (Iso.refl (𝟙 x)) (sndLoop y z) ≪≫
      sndLoop x ((tensor (F.steps c)).obj (y, z)))
    ((withAssociator a).assocNat (𝟙 x) (𝟙 y) (loop F z)) := by
  refine exists_hasSign a.hom (FurtherNotions.UnitUnique.isEquivalence_assocApp (S := withAssociator a)
    x y z) (f := (𝟙 x ×ₘ 𝟙 y) ×ₘ loop F z)
    (Iso.prod (Iso.prod (Bicategory.leftUnitor (𝟙 x)) (Bicategory.leftUnitor (𝟙 y))) (loopCancel z))
    _ _ ?_ ?_
  · change (((tensorμ (𝟙_ M) (𝟙_ M) (𝟙_ M) (𝟙_ M) ⊗ₘ 𝟙 (F.line 1 ⊗ F.line 1)) ≫
      tensorμ (𝟙_ M ⊗ 𝟙_ M) (𝟙_ M ⊗ 𝟙_ M) (F.line 1) (F.line 1)) ≫
      ((((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (F.line 1)) ≫ (λ_ (F.line 1)).hom) ⊗ₘ
        (((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (F.line 1)) ≫ (λ_ (F.line 1)).hom))) ≫ F.cancel.hom =
      (((λ_ (𝟙_ M)).hom ⊗ₘ (λ_ (𝟙_ M)).hom) ⊗ₘ F.cancel.hom) ≫
        ((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (λ_ (𝟙_ M)).hom
    simp only [tensorμ, braiding_tensorUnit_right, braiding_tensorUnit_left,
      BraidedCategory.braiding_tensor_left_hom]
    monoidal
  · change (((𝟙 (𝟙_ M ⊗ 𝟙_ M) ⊗ₘ (𝟙 (𝟙_ M ⊗ 𝟙_ M) ⊗ₘ 𝟙 (F.line 1 ⊗ F.line 1))) ≫
      (𝟙 (𝟙_ M ⊗ 𝟙_ M) ⊗ₘ tensorμ (𝟙_ M) (𝟙_ M) (F.line 1) (F.line 1)) ≫
        tensorμ (𝟙_ M) (𝟙_ M) (𝟙_ M ⊗ F.line 1) (𝟙_ M ⊗ F.line 1)) ≫
      (((𝟙 (𝟙_ M) ⊗ₘ (λ_ (F.line 1)).hom) ≫ (λ_ (F.line 1)).hom) ⊗ₘ
        ((𝟙 (𝟙_ M) ⊗ₘ (λ_ (F.line 1)).hom) ≫ (λ_ (F.line 1)).hom))) ≫ F.cancel.hom =
      ((λ_ (𝟙_ M)).hom ⊗ₘ ((λ_ (𝟙_ M)).hom ⊗ₘ F.cancel.hom)) ≫
        (𝟙 (𝟙_ M) ⊗ₘ (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M))) ≫ (𝟙 (𝟙_ M) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (λ_ (𝟙_ M)).hom
    simp only [tensorμ, braiding_tensorUnit_left]
    monoidal

/-- Every associator has signs. -/
theorem exists_associatorSigns :
    ∃ κ₁ κ₂ κ₃ : K → K → K → ZMod 2, AssociatorSigns a κ₁ κ₂ κ₃ := by
  choose κ₁ h₁ using exists_sign_first a
  choose κ₂ h₂ using exists_sign_second a
  choose κ₃ h₃ using exists_sign_third a
  exact ⟨fun k l m => κ₁ ⟨k⟩ ⟨l⟩ ⟨m⟩, fun k l m => κ₂ ⟨k⟩ ⟨l⟩ ⟨m⟩, fun k l m => κ₃ ⟨k⟩ ⟨l⟩ ⟨m⟩,
    h₁, h₂, h₃⟩

end Signs

end FermionDelooping

end FurtherProofs.EmergentFermions
