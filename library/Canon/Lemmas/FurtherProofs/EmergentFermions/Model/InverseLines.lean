import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.Bicategory.OmegaStarNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.SquareValues

/-!
# Inverse associators of the delooping of a fermion

The inverse of an associator of lines consists of lines. If its unit has the value one, then so has
its counit, and the mates of a pentagonator have the inverse values.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDelooping.InverseLines`

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.nonempty_inverseLines`
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping HigherFusion

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K} (P : LineCrossing F) (x : AssociatorCochain c)

/-- Inverse associators are lines in such a way that the unit has the value one. -/
class InverseLines where
  /-- The isomorphisms with the lines. -/
  isLine (A B C : FermionDelooping F c) : IsLine ((tensorAssociator P x).assocInvApp A B C)
  charge (A B C : FermionDelooping F c) : (isLine A B C).charge = x.charge A.elt B.elt C.elt
  value_unit (A B C : FermionDelooping F c) :
    Value ((tensorAssociator P x).assocUnitIso A B C).hom 1

theorem nonempty_inverseLines [TensorCat.IsFusion ℂ M] : Nonempty (InverseLines P x) := by
  have h (A B C : FermionDelooping F c) : ∃ i : IsLine ((tensorAssociator P x).assocInvApp A B C),
      i.charge = x.charge A.elt B.elt C.elt ∧
        Value ((tensorAssociator P x).assocUnitIso A B C).hom 1 := by
    let e := (tensorAssociator P x).assocUnitIso A B C
    let L := F.line (x.charge A.elt B.elt C.elt)
    let Y := Hom.obj ((tensorAssociator P x).assocInvApp A B C)
    let e' : 𝟙_ M ≅ L ⊗ Y := morIso e
    let p : Y ≅ L := (λ_ Y).symm ≪≫ MonoidalCategory.whiskerRightIso
      (F.unit ≪≫ (F.mul (CharTwo.add_self_eq_zero _)).symm) Y ≪≫ α_ L L Y ≪≫
        MonoidalCategory.whiskerLeftIso L e'.symm ≪≫ ρ_ L
    let _ : IsLine ((tensorAssociator P x).assocInvApp A B C) := ⟨_, p⟩
    obtain ⟨_, z, h, hz⟩ := Value.exists_units e
    have h' : (F.prodIso (Iso.refl L) (scaleIso z⁻¹ p)).hom =
        ((z⁻¹ : ℂˣ) : ℂ) • (F.prodIso (Iso.refl L) p).hom := by
      simp [FermionLines.prodIso, scaleIso, MonoidalCategory.tensorHom_def]
    refine ⟨⟨_, scaleIso z⁻¹ p⟩, rfl, h, (congrArg (e'.hom ≫ ·) h').trans ?_⟩
    simp only [Linear.comp_smul]
    refine (congrArg (((z⁻¹ : ℂˣ) : ℂ) • ·) hz).trans ?_
    simp [smul_smul]
  choose i hi hi' using h
  exact ⟨⟨i, hi, hi'⟩⟩

theorem Value.whiskerTensorLeft (A : FermionDelooping F c) {B B' : FermionDelooping F c}
    {f : B ⟶ B'} {g : B' ⟶ B} [IsLine f] [IsLine g] {e : 𝟙 B ≅ f ≫ g} {z : ℂ}
    (h : Value e.hom z) : Value ((tensorAssociator P x).whiskerTensorLeft A e).hom z :=
  .congr (((Value.tensorIdIso P x A B).inv (one_mul 1)).comp ((Value.tensorHomIso P x
    ((Value.leftUnitor (𝟙 A)).inv (one_mul 1)) h).comp
      ((Value.tensorator P x (𝟙 A) (𝟙 A) f g).inv (sign_mul_self _)))) (by simp)

theorem Value.whiskerTensorRight {B B' : FermionDelooping F c} {f : B ⟶ B'} {g : B' ⟶ B} [IsLine f]
    [IsLine g] {e : 𝟙 B ≅ f ≫ g} {z : ℂ} (h : Value e.hom z) (A : FermionDelooping F c) :
    Value ((tensorAssociator P x).whiskerTensorRight e A).hom z :=
  .congr (((Value.tensorIdIso P x B A).inv (one_mul 1)).comp ((Value.tensorHomIso P x h
    ((Value.leftUnitor (𝟙 A)).inv (one_mul 1))).comp
      ((Value.tensorator P x f g (𝟙 A) (𝟙 A)).inv (sign_mul_self _)))) (by simp)

variable [I : InverseLines P x]

noncomputable instance (A B C : FermionDelooping F c) :
    IsLine ((tensorAssociator P x).assocInvApp A B C) := I.isLine A B C

@[simp] theorem charge_assocInvApp (A B C : FermionDelooping F c) :
    IsLine.charge ((tensorAssociator P x).assocInvApp A B C) = x.charge A.elt B.elt C.elt :=
  I.charge A B C

variable [TensorCat.IsFusion ℂ M]

theorem value_counit (A B C : FermionDelooping F c) :
    Value ((tensorAssociator P x).assocCounitIso A B C).hom 1 := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  obtain ⟨_, z, hz⟩ := Value.exists_units ((tensorAssociator P x).assocCounitIso A B C)
  have h := (Value.eq_iff (Simple.not_isZero _) (((I.value_unit A B C).whiskerRight
    ((tensorAssociator P x).assocApp A B C)).bicategoricalComp (hz.whiskerLeft
      ((tensorAssociator P x).assocApp A B C))) ((Value.leftUnitor _).comp
        ((Value.rightUnitor _).inv (one_mul 1)))).1
          ((tensorAssociator P x).assocAdjunction A B C).left_triangle
  exact hz.congr (by linear_combination h)

theorem value_assocInvNat {A B C A' B' C' : FermionDelooping F c} (f : A ⟶ A') (g : B ⟶ B')
    (h : C ⟶ C') [IsLine f] [IsLine g] [IsLine h] :
    Value ((tensorAssociator P x).assocInvNat f g h).hom
      (sign ((IsLine.charge f + IsLine.charge g + IsLine.charge h) * x.charge A.elt B.elt C.elt +
        x.twist A.elt B.elt * IsLine.charge h)) := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have h₀ : ¬ IsZero (𝟙_ M) := Simple.not_isZero _
  obtain ⟨_, z, hz⟩ := Value.exists_units ((tensorAssociator P x).assocInvNat f g h)
  have h₁ := (Value.eq_iff h₀ (((I.value_unit A' B' C').whiskerLeft _).comp
    ((Value.assocNat P x h₀ f g h).pasteNat hz)) ((Value.idNat _).comp
      ((I.value_unit A B C).whiskerRight _))).1
        ((tensorAssociator P x).assocUnitIso_squareComm f g h)
  rw [one_mul, one_mul] at h₁
  exact hz.congr (by rw [← one_mul (z : ℂ), ← sign_mul_self, mul_assoc, h₁, mul_one])

variable {P x} {π : Bicategory.Pentagonator (tensorAssociator P x)} {L : K → K → K → K → ℂˣ}
  (hπ : ∀ A B C D, Value (π.app A B C D).hom (L A.elt B.elt C.elt D.elt))

include hπ

theorem value_pentagonLeftIso (A B C D : FermionDelooping F c) :
    Value (pentagonLeftIso π A B C D).hom (L A.elt B.elt C.elt D.elt)⁻¹ := by
  unfold pentagonLeftIso
  exact .congr (.bicategoricalComp (.id _) (.bicategoricalComp (.whiskerLeft _
    (I.value_unit _ _ _)) (.bicategoricalComp (.whiskerRight (.whiskerLeft _ (.inv (hπ _ _ _ _)
      (Units.mul_inv _))) _) (.bicategoricalComp (.whiskerRight (.inv (.whiskerTensorRight P x
        (.inv (value_counit P x _ _ _) (one_mul 1)) _) (one_mul 1)) _) (.id _))))) (by simp)

theorem value_pentagonRightIso (A B C D : FermionDelooping F c) :
    Value (pentagonRightIso π A B C D).hom (L A.elt B.elt C.elt D.elt)⁻¹ := by
  unfold pentagonRightIso
  exact .congr (.bicategoricalComp (.id _) (.bicategoricalComp (.whiskerRight
    (.inv (value_counit P x _ _ _) (one_mul 1)) _) (.bicategoricalComp (.whiskerRight
      (.whiskerLeft _ (.inv (hπ _ _ _ _) (Units.mul_inv _))) _) (.bicategoricalComp
        (.whiskerLeft _ (.inv (.whiskerTensorLeft P x _ (I.value_unit _ _ _)) (one_mul 1)))
          (.id _))))) (by simp)

end FurtherProofs.EmergentFermions.FermionDelooping
