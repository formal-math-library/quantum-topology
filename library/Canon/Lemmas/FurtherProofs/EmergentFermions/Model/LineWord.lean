import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Value

/-!
# Words of lines in a fermion delooping

Some 1-morphisms of the delooping of a fermion are products of lines: identities, the components of
an associator, and their composites and tensor products. The 2-morphisms between them have values,
which multiply.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDelooping.IsLine`: 1-morphisms whose object is a line.
* `FurtherProofs.EmergentFermions.FermionDelooping.Value`: the value of a 2-morphism.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K}

/-- A 1-morphism whose object is a line. -/
class IsLine {A B : FermionDelooping F c} (f : A ⟶ B) where
  /-- The charge. -/
  charge : ZMod 2
  /-- The isomorphism with the line. -/
  iso : Hom.obj f ≅ F.line charge

instance (A : FermionDelooping F c) : IsLine (𝟙 A) := ⟨0, F.unit⟩

instance {A B C : FermionDelooping F c} (f : A ⟶ B) (g : B ⟶ C) [IsLine f] [IsLine g] :
    IsLine (f ≫ g) :=
  ⟨_, F.prodIso (IsLine.iso (f := f)) (IsLine.iso (f := g))⟩

variable (P : LineCrossing F) (x : AssociatorCochain c)

noncomputable instance {A B A' B' : FermionDelooping F c} (f : A ⟶ B) (g : A' ⟶ B') [IsLine f]
    [IsLine g] : IsLine ((tensorAssociator P x).tensorHom f g) :=
  ⟨_, F.prodIso (IsLine.iso (f := f)) (IsLine.iso (f := g))⟩

noncomputable instance (A B C : FermionDelooping F c) :
    IsLine ((tensorAssociator P x).assocApp A B C) :=
  ⟨x.charge A.elt B.elt C.elt, Iso.refl _⟩

@[simp] theorem charge_id (A : FermionDelooping F c) : IsLine.charge (𝟙 A) = 0 := rfl

@[simp] theorem charge_comp {A B C : FermionDelooping F c} (f : A ⟶ B) (g : B ⟶ C) [IsLine f]
    [IsLine g] : IsLine.charge (f ≫ g) = IsLine.charge f + IsLine.charge g := rfl

@[simp] theorem charge_tensorHom {A B A' B' : FermionDelooping F c} (f : A ⟶ B) (g : A' ⟶ B')
    [IsLine f] [IsLine g] : IsLine.charge ((tensorAssociator P x).tensorHom f g) =
      IsLine.charge f + IsLine.charge g := rfl

@[simp] theorem charge_assocApp (A B C : FermionDelooping F c) :
    IsLine.charge ((tensorAssociator P x).assocApp A B C) = x.charge A.elt B.elt C.elt := rfl

@[simp] theorem elt_tensorObj (A B : FermionDelooping F c) :
    ((tensorAssociator P x).tensorObj A B).elt = A.elt * B.elt := rfl

/-- The value of a 2-morphism between lines. -/
def Value {A B : FermionDelooping F c} {f g : A ⟶ B} [IsLine f] [IsLine g] (η : f ⟶ g) (z : ℂ) :
    Prop :=
  F.HasValue (IsLine.iso (f := f)) (IsLine.iso (f := g)) η z

namespace Value

variable {A B C D : FermionDelooping F c} {f g h : A ⟶ B} [IsLine f] [IsLine g] [IsLine h]
  {z z' : ℂ}

variable (f) in
theorem id : Value (𝟙 f) 1 := FermionLines.HasValue.id _

theorem comp {η : f ⟶ g} {θ : g ⟶ h} (hη : Value η z) (hθ : Value θ z') : Value (η ≫ θ) (z * z') :=
  FermionLines.HasValue.comp hη hθ

theorem inv {η : f ≅ g} (hη : Value η.hom z) (hz : z * z' = 1) : Value η.inv z' :=
  FermionLines.HasValue.inv (M := M) (f := ⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩) hη hz

theorem eq_iff (h₀ : ¬ IsZero (𝟙_ M)) {η θ : f ⟶ g} (hη : Value η z) (hθ : Value θ z') :
    η = θ ↔ z = z' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    exact FermionLines.HasValue.unique h₀ hη hθ
  · subst h
    exact FermionLines.HasValue.eq (M := M) hη hθ

theorem whiskerLeft (k : C ⟶ A) [IsLine k] {η : f ⟶ g} (hη : Value η z) :
    Value (Bicategory.whiskerLeft k η) z :=
  FermionLines.HasValue.whiskerLeft _ hη

theorem whiskerRight {η : f ⟶ g} (hη : Value η z) (k : B ⟶ C) [IsLine k] :
    Value (Bicategory.whiskerRight η k) z :=
  FermionLines.HasValue.whiskerRight hη _

theorem associator (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) [IsLine f] [IsLine g] [IsLine h] :
    Value (Bicategory.associator f g h).hom 1 :=
  FermionLines.HasValue.associator _ _ _

variable (f) in
theorem leftUnitor : Value (Bicategory.leftUnitor f).hom 1 := FermionLines.HasValue.leftUnitor _

variable (f) in
theorem rightUnitor : Value (Bicategory.rightUnitor f).hom 1 := FermionLines.HasValue.rightUnitor _


section Coherence

open Bicategory

/-- The comparison of two composites has value one. -/
class IsCoherent {A B : FermionDelooping F c} {f g : A ⟶ B} [IsLine f] [IsLine g]
    (t : BicategoricalCoherence f g) : Prop where
  value : Value t.iso.hom 1

instance (f : A ⟶ B) [IsLine f] : IsCoherent (.refl f) := ⟨Value.id f⟩

instance (f : A ⟶ B) (g h : B ⟶ C) [IsLine f] [IsLine g] [IsLine h]
    (t : BicategoricalCoherence g h) [IsCoherent t] : IsCoherent (.whiskerLeft f g h) :=
  ⟨(IsCoherent.value (t := t)).whiskerLeft f⟩

instance (f g : A ⟶ B) (h : B ⟶ C) [IsLine f] [IsLine g] [IsLine h]
    (t : BicategoricalCoherence f g) [IsCoherent t] : IsCoherent (.whiskerRight f g h) :=
  ⟨(IsCoherent.value (t := t)).whiskerRight h⟩

instance (f g : A ⟶ B) [IsLine f] [IsLine g] (t : BicategoricalCoherence f g) [IsCoherent t] :
    IsCoherent (.left f g) :=
  ⟨by simpa using (Value.leftUnitor f).comp (IsCoherent.value (t := t))⟩

instance (f g : A ⟶ B) [IsLine f] [IsLine g] (t : BicategoricalCoherence f g) [IsCoherent t] :
    IsCoherent (.left' f g) :=
  ⟨by simpa using (IsCoherent.value (t := t)).comp ((Value.leftUnitor g).inv (one_mul 1))⟩

instance (f g : A ⟶ B) [IsLine f] [IsLine g] (t : BicategoricalCoherence f g) [IsCoherent t] :
    IsCoherent (.right f g) :=
  ⟨by simpa using (Value.rightUnitor f).comp (IsCoherent.value (t := t))⟩

instance (f g : A ⟶ B) [IsLine f] [IsLine g] (t : BicategoricalCoherence f g) [IsCoherent t] :
    IsCoherent (.right' f g) :=
  ⟨by simpa using (IsCoherent.value (t := t)).comp ((Value.rightUnitor g).inv (one_mul 1))⟩

instance (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (i : A ⟶ D) [IsLine f] [IsLine g] [IsLine h]
    [IsLine i] (t : BicategoricalCoherence (f ≫ g ≫ h) i) [IsCoherent t] :
    IsCoherent (.assoc f g h i) :=
  ⟨by simpa using (Value.associator f g h).comp (IsCoherent.value (t := t))⟩

instance (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (i : A ⟶ D) [IsLine f] [IsLine g] [IsLine h]
    [IsLine i] (t : BicategoricalCoherence i (f ≫ g ≫ h)) [IsCoherent t] :
    IsCoherent (.assoc' f g h i) :=
  ⟨by simpa using (IsCoherent.value (t := t)).comp ((Value.associator f g h).inv (one_mul 1))⟩

theorem bicategoricalComp {f g h i : A ⟶ B} [IsLine f] [IsLine g] [IsLine h] [IsLine i]
    [t : BicategoricalCoherence g h] [IsCoherent t] {η : f ⟶ g} {θ : h ⟶ i} (hη : Value η z)
    (hθ : Value θ z') : Value (η ⊗≫ θ) (z * z') := by
  have := hη.comp ((IsCoherent.value (t := t)).comp hθ)
  rwa [one_mul] at this

end Coherence


theorem tensorHomIso {A' B' : FermionDelooping F c} {f' g' : A' ⟶ B'} [IsLine f'] [IsLine g']
    {η : f ≅ g} {θ : f' ≅ g'} (hη : Value η.hom z) (hθ : Value θ.hom z') :
    Value ((tensorAssociator P x).tensorHomIso η θ).hom (z * z') :=
  FermionLines.HasValue.tensor hη hθ

theorem tensorIdIso (A B : FermionDelooping F c) :
    Value ((tensorAssociator P x).tensorIdIso A B).hom 1 :=
  FermionLines.HasValue.leftUnitor _

theorem tensorator {A' B' C' : FermionDelooping F c} (f : A ⟶ B) (g : B ⟶ C) (f' : A' ⟶ B')
    (g' : B' ⟶ C') [IsLine f] [IsLine g] [IsLine f'] [IsLine g'] :
    Value (Bicategory.tensorator (tensorAssociator P x).tensor f g f' g').hom
      (sign (IsLine.charge g * IsLine.charge f')) :=
  FermionLines.HasValue.inv (M := M) (f := interchange (Hom.obj f) (Hom.obj g) (Hom.obj f')
    (Hom.obj g')) (FermionLines.HasValue.tensorμ _ _ _ _) (sign_mul_self _)

theorem tensorIso3 {a₁ a₂ a₃ a₄ b₂ c₁ c₂ c₃ c₄ d₂ : FermionDelooping F c} {x₁ : a₁ ⟶ a₂}
    {x₂ : a₂ ⟶ a₃} {x₃ : a₃ ⟶ a₄} {y₁ : a₁ ⟶ b₂} {y₂ : b₂ ⟶ a₄} {z₁ : c₁ ⟶ c₂} {z₂ : c₂ ⟶ c₃}
    {z₃ : c₃ ⟶ c₄} {w₁ : c₁ ⟶ d₂} {w₂ : d₂ ⟶ c₄} [IsLine x₁] [IsLine x₂] [IsLine x₃] [IsLine y₁]
    [IsLine y₂] [IsLine z₁] [IsLine z₂] [IsLine z₃] [IsLine w₁] [IsLine w₂]
    {π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂} {π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂} (h₁ : Value π₁.hom z)
    (h₂ : Value π₂.hom z') (h : IsLine.charge x₃ * IsLine.charge z₂ +
      (IsLine.charge (x₂ ≫ x₃) * IsLine.charge z₁ + IsLine.charge y₂ * IsLine.charge w₁) = 0) :
    Value ((tensorAssociator P x).tensorIso3 π₁ π₂).hom (z * z') := by
  have h' := (whiskerLeft ((tensorAssociator P x).tensorHom x₁ z₁)
    (tensorator P x x₂ x₃ z₂ z₃)).comp ((tensorator P x x₁ (x₂ ≫ x₃) z₁ (z₂ ≫ z₃)).comp
    ((tensorHomIso P x h₁ h₂).comp ((tensorator P x y₁ y₂ w₁ w₂).inv (sign_mul_self _))))
  have e : sign (IsLine.charge x₃ * IsLine.charge z₂) *
      (sign (IsLine.charge (x₂ ≫ x₃) * IsLine.charge z₁) *
        (z * z' * sign (IsLine.charge y₂ * IsLine.charge w₁))) = z * z' := by
    rw [mul_comm (z * z'), ← mul_assoc (sign (IsLine.charge (x₂ ≫ x₃) * IsLine.charge z₁)),
      ← sign_add, ← mul_assoc, ← sign_add, h, sign_zero, one_mul]
  rw [e] at h'
  exact h'


theorem elt_eq (h₀ : ¬ IsZero (𝟙_ M)) (f : A ⟶ B) [IsLine f] : B.elt = A.elt := by
  have hf : ¬ IsZero (Hom.obj f) := fun hf =>
    FermionLines.not_isZero_line h₀ _ (hf.of_iso (IsLine.iso (f := f)).symm)
  obtain hz | ⟨e, he, hB⟩ := Hom.isStep f
  · exact absurd hz hf
  rwa [he.eq_zero h₀ (IsLine.iso (f := f)), c.shift_zero] at hB

theorem assocNat (h₀ : ¬ IsZero (𝟙_ M)) {A' B' C' : FermionDelooping F c} (f : A ⟶ A') (g : B ⟶ B')
    (h : C ⟶ C') [IsLine f] [IsLine g] [IsLine h] :
    Value ((tensorAssociator P x).assocNat f g h).hom
      (sign ((IsLine.charge f + IsLine.charge g + IsLine.charge h) * x.charge A.elt B.elt C.elt +
        x.twist A.elt B.elt * IsLine.charge h)) := by
  have hz : ¬ IsZero ((Hom.obj f ⊗ Hom.obj g) ⊗ Hom.obj h) := fun hz =>
    FermionLines.not_isZero_line h₀ _ (hz.of_iso (F.prodIso (F.prodIso (IsLine.iso (f := f))
      (IsLine.iso (f := g))) (IsLine.iso (f := h))).symm)
  have e := (((FermionLines.HasValue.associator (IsLine.iso (f := f)) (IsLine.iso (f := g))
    (IsLine.iso (f := h))).whiskerRight (Iso.refl _)).comp
    ((FermionLines.HasValue.braiding (IsLine.iso (f := f)) (Iso.refl _)).crossTensor
      ((FermionLines.HasValue.braiding (IsLine.iso (f := g)) (Iso.refl _)).crossTensor
        (FermionLines.HasValue.cross P (IsLine.iso (f := h)) (carries x f g h hz)
          (by rw [elt_eq h₀ f, elt_eq h₀ g, elt_eq h₀ h])))))
  have e' := assocSquare_of_not_isZero P x f g h hz
  have e'' : sign (IsLine.charge f * x.charge A.elt B.elt C.elt) *
      (sign (IsLine.charge g * x.charge A.elt B.elt C.elt) *
        (sign (x.twist A.elt B.elt * IsLine.charge h) *
          sign (IsLine.charge h * x.charge A.elt B.elt C.elt))) =
      sign ((IsLine.charge f + IsLine.charge g + IsLine.charge h) * x.charge A.elt B.elt C.elt +
        x.twist A.elt B.elt * IsLine.charge h) := by
    rw [← sign_add, ← sign_add, ← sign_add]
    congr 1
    ring
  rw [one_mul, e''] at e
  refine (congrArg (fun t => F.HasValue _ _ t _) (congrArg Iso.hom e')).mpr e

end Value

end FurtherProofs.EmergentFermions.FermionDelooping
