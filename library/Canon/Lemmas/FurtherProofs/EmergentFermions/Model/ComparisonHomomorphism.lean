import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Associahedron
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ComparisonCell

/-!
# Monoidal homomorphisms between the models

The functor of a homomorphism of groups between two fermion deloopings, with a comparison of the
tensor products and associativity cells given by scalars, compares the pentagonators of two charges.
The axiom (HTA1) of a monoidal homomorphism is a law of the scalars.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.hta1_iff`: the axiom is a law of the scalars.
-/

universe w' w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping Bicategory.TensorComparison

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K} {K' : Type w'} [Group K']
  {c' : CentralInvolution K'} (P : LineCrossing F) {φ : K →* K'} {hφ : φ c.elt = c'.elt}
  {x : AssociatorCochain c} {y : AssociatorCochain c'} {r : ComparisonCochain c}

namespace Value

variable {A B : FermionDelooping F c} {z z' : ℂ} (x)

theorem tensorIso33 {a₁ a₂ a₃ a₄ b₂ b₃ c₁ c₂ c₃ c₄ d₂ d₃ : FermionDelooping F c} {x₁ : a₁ ⟶ a₂}
    {x₂ : a₂ ⟶ a₃} {x₃ : a₃ ⟶ a₄} {y₁ : a₁ ⟶ b₂} {y₂ : b₂ ⟶ b₃} {y₃ : b₃ ⟶ a₄} {z₁ : c₁ ⟶ c₂}
    {z₂ : c₂ ⟶ c₃} {z₃ : c₃ ⟶ c₄} {w₁ : c₁ ⟶ d₂} {w₂ : d₂ ⟶ d₃} {w₃ : d₃ ⟶ c₄} [IsLine x₁]
    [IsLine x₂] [IsLine x₃] [IsLine y₁] [IsLine y₂] [IsLine y₃] [IsLine z₁] [IsLine z₂] [IsLine z₃]
    [IsLine w₁] [IsLine w₂] [IsLine w₃] {e₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃}
    {e₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂ ≫ w₃} (h₁ : Value e₁.hom z) (h₂ : Value e₂.hom z')
    (h : IsLine.charge x₃ * IsLine.charge z₂ + (IsLine.charge (x₂ ≫ x₃) * IsLine.charge z₁ +
      (IsLine.charge (y₂ ≫ y₃) * IsLine.charge w₁ + IsLine.charge y₃ * IsLine.charge w₂)) = 0) :
    Value ((tensorAssociator P x).tensorIso33 e₁ e₂).hom (z * z') := by
  have h' := (whiskerLeft ((tensorAssociator P x).tensorHom x₁ z₁)
    (tensorator P x x₂ x₃ z₂ z₃)).comp ((tensorator P x x₁ (x₂ ≫ x₃) z₁ (z₂ ≫ z₃)).comp
    ((tensorHomIso P x h₁ h₂).comp (((tensorator P x y₁ (y₂ ≫ y₃) w₁ (w₂ ≫ w₃)).inv
    (sign_mul_self _)).comp (whiskerLeft ((tensorAssociator P x).tensorHom y₁ w₁)
    ((tensorator P x y₂ y₃ w₂ w₃).inv (sign_mul_self _))))))
  have e : sign (IsLine.charge x₃ * IsLine.charge z₂) *
      (sign (IsLine.charge (x₂ ≫ x₃) * IsLine.charge z₁) *
        (z * z' * (sign (IsLine.charge (y₂ ≫ y₃) * IsLine.charge w₁) *
          sign (IsLine.charge y₃ * IsLine.charge w₂)))) = z * z' := by
    rw [← sign_add, mul_comm (z * z'), ← mul_assoc (sign (IsLine.charge (x₂ ≫ x₃) *
      IsLine.charge z₁)), ← sign_add, ← mul_assoc, ← sign_add, h, sign_zero, one_mul]
  rw [e] at h'
  exact h'

theorem congr {f g : A ⟶ B} [IsLine f] [IsLine g] {η : f ⟶ g} (h : Value η z) (hz : z = z') :
    Value η z' :=
  hz ▸ h

theorem idNat (f : A ⟶ B) [IsLine f] : Value (Bicategory.idNat f).hom 1 := by
  have h := (Value.rightUnitor f).comp ((Value.leftUnitor f).inv (one_mul 1))
  rwa [one_mul] at h

theorem tensorNat {a a' b b' c₁ c' d d' : FermionDelooping F c} {u : a ⟶ a'} {u' : b ⟶ b'}
    {p : a ⟶ b} {p' : a' ⟶ b'} {v : c₁ ⟶ c'} {v' : d ⟶ d'} {q : c₁ ⟶ d} {q' : c' ⟶ d'}
    {σ : u ≫ p' ≅ p ≫ u'} {τ : v ≫ q' ≅ q ≫ v'} [IsLine u] [IsLine u'] [IsLine p] [IsLine p']
    [IsLine v] [IsLine v'] [IsLine q] [IsLine q'] (hσ : Value σ.hom z) (hτ : Value τ.hom z') :
    Value ((tensorAssociator P x).tensorNat σ τ).hom (sign (IsLine.charge p' * IsLine.charge v) *
      (z * z' * sign (IsLine.charge u' * IsLine.charge q))) :=
  (tensorator P x u p' v q').comp ((tensorHomIso P x hσ hτ).comp
    ((tensorator P x p u' q v').inv (sign_mul_self _)))

end Value

instance {A B : FermionDelooping F c} (f : A ⟶ B) [IsLine f] :
    IsLine ((relabel F φ hφ).map f) :=
  ⟨IsLine.charge f, IsLine.iso (f := f)⟩

variable (x y r) in
noncomputable instance (A B : FermionDelooping F c) : IsLine (χApp (S := tensorAssociator P x)
    (S' := tensorAssociator P y) (comparison P φ hφ r).hom A B) :=
  ⟨r.charge A.elt B.elt, Iso.refl _⟩

theorem elt_relabel (A : FermionDelooping F c) : ((relabel F φ hφ).obj A).elt = φ A.elt := rfl

@[simp] theorem charge_map {A B : FermionDelooping F c} (f : A ⟶ B) [IsLine f] :
    IsLine.charge ((relabel F φ hφ).map f) = IsLine.charge f := rfl

@[simp] theorem charge_χApp (A B : FermionDelooping F c) : IsLine.charge (χApp
    (S := tensorAssociator P x) (S' := tensorAssociator P y) (comparison P φ hφ r).hom A B) =
      r.charge A.elt B.elt := rfl

variable (x y r) in
theorem value_χNat (h₀ : ¬ IsZero (𝟙_ M)) {A B A' B' : FermionDelooping F c} (f : A ⟶ A')
    (g : B ⟶ B') [IsLine f] [IsLine g] :
    Value (χNat (S := tensorAssociator P x) (S' := tensorAssociator P y)
      (comparison P φ hφ r).hom f g).hom
      (sign ((IsLine.charge f + IsLine.charge g) * r.charge A.elt B.elt +
        r.twist A.elt * IsLine.charge g)) := by
  have hz : ¬ IsZero (Hom.obj f ⊗ Hom.obj g) := fun hz => FermionLines.not_isZero_line h₀ _
    (hz.of_iso (F.prodIso (IsLine.iso (f := f)) (IsLine.iso (f := g))).symm)
  have e := (FermionLines.HasValue.braiding (IsLine.iso (f := f)) (Iso.refl _)).crossTensor
    (FermionLines.HasValue.cross P (IsLine.iso (f := g)) (carries_comparison r f g hz)
      (by rw [Value.elt_eq h₀ f, Value.elt_eq h₀ g]))
  have e' : sign (IsLine.charge f * r.charge A.elt B.elt) * (sign (r.twist A.elt *
      IsLine.charge g) * sign (IsLine.charge g * r.charge A.elt B.elt)) = sign ((IsLine.charge f +
        IsLine.charge g) * r.charge A.elt B.elt + r.twist A.elt * IsLine.charge g) := by
    rw [← sign_add, ← sign_add]
    congr 1
    ring
  rw [e'] at e
  have e'' : comparisonSquare P r f g = crossTensor (β_ (Hom.obj f) _)
    (P.cross (r.twist A.elt) (Hom.obj g) (carries_comparison r f g hz)) := dif_neg hz
  refine (congrArg (fun t => F.HasValue _ _ t _) (congrArg Iso.hom e'')).mpr e

theorem hasValue_assocIso {a₁ a₂ a₃ a₄ a₅ a₆ : ZMod 2} (h : a₁ + (a₂ + a₃) = a₄ + (a₅ + a₆)) :
    F.HasValue (F.prodIso (F.prodIso (Iso.refl (F.line a₁)) F.unit)
      (F.prodIso (Iso.refl (F.line a₂)) (Iso.refl (F.line a₃))))
      (F.prodIso (Iso.refl (F.line a₄)) (F.prodIso (F.prodIso F.unit (Iso.refl (F.line a₅)))
        (Iso.refl (F.line a₆)))) (F.assocIso h).hom 1 := by
  have h' := (((FermionLines.HasValue.rightUnitor (Iso.refl _)).tensor
    (FermionLines.HasValue.mul rfl)).comp (FermionLines.HasValue.mul h)).comp
      (FermionLines.HasValue.inv (f := whiskerLeftIso (F.line a₄) (whiskerRightIso
        (λ_ (F.line a₅)) (F.line a₆) ≪≫ F.mul rfl) ≪≫ F.mul rfl)
        (((((FermionLines.HasValue.leftUnitor (Iso.refl _)).whiskerRight (Iso.refl _)).comp
          (FermionLines.HasValue.mul rfl)).whiskerLeft (Iso.refl _)).comp
            (FermionLines.HasValue.mul rfl)) (by simp : _ * (1 : ℂ) = 1))
  simp only [mul_one] at h'
  exact h'

theorem value_assocCell (h : r.Compares x (y.pullback φ hφ)) (S : K → K → K → ℂˣ)
    (A B C : FermionDelooping F c) :
    Value (ωFig (S := tensorAssociator P x) (S' := tensorAssociator P y) (comparison P φ hφ r).hom
      (assocCell P h S) A B C).symm.hom (S A.elt B.elt C.elt) := by
  have h' := (hasValue_assocIso (F := F) (h.charge A.elt B.elt C.elt)).smul
    (S A.elt B.elt C.elt)
  rw [mul_one] at h'
  exact h'

theorem value_hta1Left (h₀ : ¬ IsZero (𝟙_ M))
    {π' : Bicategory.Pentagonator (tensorAssociator P y)} {L' : K' → K' → K' → K' → ℂˣ}
    (hπ' : ∀ A B C D, Value (π'.app A B C D).hom (L' A.elt B.elt C.elt D.elt))
    (h : r.Compares x (y.pullback φ hφ)) (S : K → K → K → ℂˣ) (A B C D : FermionDelooping F c) :
    Value (hta1Left (S := tensorAssociator P x) (S' := tensorAssociator P y)
      (comparison P φ hφ r).hom (assocCell P h S) π' A B C D) (sign (x.charge A.elt B.elt C.elt *
        r.charge (A.elt * B.elt * C.elt) D.elt + r.charge B.elt C.elt *
          y.charge (φ A.elt) (φ B.elt * φ C.elt) (φ D.elt) + x.charge B.elt C.elt D.elt *
            (r.twist A.elt + r.charge A.elt (B.elt * C.elt * D.elt))) *
              (L' (φ A.elt) (φ B.elt) (φ C.elt) (φ D.elt) * (S A.elt B.elt C.elt *
                S A.elt (B.elt * C.elt) D.elt * S B.elt C.elt D.elt))) := by
  unfold hta1Left
  refine .congr (.bicategoricalComp (.id _) (.bicategoricalComp (.whiskerLeft _ (.whiskerRight
    (.comp (.inv (value_χNat P x y r h₀ _ _) (sign_mul_self _)) (.whiskerRight
      (.tensorHomIso P y (.id _) (.id _)) _)) _)) (.bicategoricalComp (.whiskerRight (.tensorIso33
    P y (value_assocCell P h S _ _ _) (.id _) ?_) _) (.bicategoricalComp (.whiskerLeft _
    (.whiskerRight (value_assocCell P h S _ _ _) _)) (.bicategoricalComp (.whiskerLeft _
    (.whiskerRight (.assocNat P y h₀ _ _ _) _)) (.bicategoricalComp (.whiskerLeft _
    (.comp (.inv (value_χNat P x y r h₀ _ _) (sign_mul_self _)) (.whiskerRight
      (.tensorHomIso P y (.id _) (.id _)) _))) (.bicategoricalComp (.whiskerLeft _ (.whiskerRight
    (.tensorIso33 P y (.id _) (value_assocCell P h S _ _ _) ?_) _)) (.bicategoricalComp
    (.whiskerRight (hπ' _ _ _ _) _) (.id _))))))))) ?_
  · simp
  · simp
  · have e (a b c : ZMod 2) (s₁ s₂ s₃ l : ℂ) :
        sign a * (s₁ * (s₂ * (sign b * (sign c * (s₃ * l))))) =
          sign (a + b + c) * (l * (s₁ * s₂ * s₃)) := by
      rw [sign_add, sign_add]
      ring
    simp only [charge_assocApp, charge_id, charge_χApp, elt_tensorObj, zero_add, add_zero, mul_zero,
      mul_one, one_mul, elt_relabel]
    rw [mul_add, add_comm (_ * r.twist _), mul_comm _ (r.twist _)]
    exact e _ _ _ _ _ _ _

theorem value_mapComp {A B C : FermionDelooping F c} (f : A ⟶ B) (g : B ⟶ C) [IsLine f]
    [IsLine g] : Value ((relabel F φ hφ).mapComp f g).hom 1 :=
  Value.id (f ≫ g)

theorem value_mapComp₃ {A B C D : FermionDelooping F c} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    [IsLine f] [IsLine g] [IsLine h] :
    Value ((relabel F φ hφ).mapComp₃ f g h).hom 1 :=
  .congr ((value_mapComp f (g ≫ h)).comp ((value_mapComp g h).whiskerLeft _)) (one_mul 1)

theorem value_hta1Right (h₀ : ¬ IsZero (𝟙_ M))
    {π : Bicategory.Pentagonator (tensorAssociator P x)} {L : K → K → K → K → ℂˣ}
    (hπ : ∀ A B C D, Value (π.app A B C D).hom (L A.elt B.elt C.elt D.elt))
    (h : r.Compares x (y.pullback φ hφ)) (S : K → K → K → ℂˣ) (A B C D : FermionDelooping F c) :
    Value (hta1Right (S := tensorAssociator P x) (S' := tensorAssociator P y)
      (comparison P φ hφ r).hom (assocCell P h S) π A B C D) (sign (r.charge A.elt B.elt *
        y.charge (φ A.elt * φ B.elt) (φ C.elt) (φ D.elt) + r.charge A.elt B.elt *
          r.charge C.elt D.elt + r.charge C.elt D.elt * (y.twist (φ A.elt) (φ B.elt) +
            y.charge (φ A.elt) (φ B.elt) (φ C.elt * φ D.elt))) * (L A.elt B.elt C.elt D.elt *
              (S (A.elt * B.elt) C.elt D.elt * S A.elt B.elt (C.elt * D.elt)))) := by
  unfold hta1Right
  refine .congr (.bicategoricalComp (.id _) (.bicategoricalComp (.whiskerLeft _ (.comp
    (.inv (value_mapComp₃ _ _ _) (one_mul 1)) (.comp (hπ _ _ _ _) (value_mapComp _ _))))
    (.bicategoricalComp (.whiskerLeft _ (.whiskerRight (value_assocCell P h S _ _ _) _))
    (.bicategoricalComp (.whiskerRight (.comp (.assocNat P y h₀ _ _ _) (.whiskerLeft _
      (.tensorHomIso P y (.id _) (.tensorIdIso P y _ _)))) _) (.bicategoricalComp (.whiskerLeft _
    (.whiskerRight (.tensorNat P y (.idNat _) (.inv (.idNat _) (one_mul 1))) _))
    (.bicategoricalComp (.whiskerLeft _ (value_assocCell P h S _ _ _)) (.bicategoricalComp
    (.whiskerLeft _ (.whiskerRight (.comp (.whiskerRight (.tensorHomIso P y
      (.inv (.tensorIdIso P y _ _) (one_mul 1)) (.id _)) _) (.assocNat P y h₀ _ _ _)) _))
      (.id _)))))))) ?_
  · have e (a b c : ZMod 2) (s₁ s₂ l : ℂ) :
        l * (s₁ * (sign a * (sign b * (s₂ * sign c)))) = sign (a + b + c) * (l * (s₁ * s₂)) := by
      rw [sign_add, sign_add]
      ring
    simp only [charge_id, charge_χApp, elt_tensorObj, zero_add, add_zero, mul_zero, sign_zero,
      mul_one, one_mul, elt_relabel]
    rw [mul_add, add_comm (_ * y.twist _ _), mul_comm _ (y.twist _ _)]
    exact e _ _ _ _ _ _

theorem sign_mul_eq_sign_mul_iff (e e' : ZMod 2) {s t : ℂ} :
    sign e * s = sign e' * t ↔ s = sign (e + e') * t := by
  rw [sign_add]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [mul_assoc, ← h, ← mul_assoc, sign_mul_self, one_mul]
  · rw [h, ← mul_assoc, ← mul_assoc, sign_mul_self, one_mul]

/-- **The axiom (HTA1) is the law of the scalars.** -/
theorem hta1_iff (h₀ : ¬ IsZero (𝟙_ M)) {π : Bicategory.Pentagonator (tensorAssociator P x)}
    {π' : Bicategory.Pentagonator (tensorAssociator P y)} {L : K → K → K → K → ℂˣ}
    {L' : K' → K' → K' → K' → ℂˣ}
    (hπ : ∀ A B C D, Value (π.app A B C D).hom (L A.elt B.elt C.elt D.elt))
    (hπ' : ∀ A B C D, Value (π'.app A B C D).hom (L' A.elt B.elt C.elt D.elt))
    (h : r.Compares x (y.pullback φ hφ)) (S : K → K → K → ℂˣ) :
    HTA1 (comparison P φ hφ r).hom (assocCell P h S) π π' ↔ IsHomomorphismScalar x
      (y.pullback φ hφ) r L (fun k l m p => L' (φ k) (φ l) (φ m) (φ p)) S := by
  have e : IsHomomorphismScalar x (y.pullback φ hφ) r L (fun k l m p => L' (φ k) (φ l) (φ m) (φ p))
      S ↔ ∀ A B C D : FermionDelooping F c, (L' (φ A.elt) (φ B.elt) (φ C.elt) (φ D.elt) *
        (S A.elt B.elt C.elt * S A.elt (B.elt * C.elt) D.elt * S B.elt C.elt D.elt) : ℂ) = _ :=
    ⟨fun h A B C D => h A.elt B.elt C.elt D.elt, fun h k l m p => h ⟨k⟩ ⟨l⟩ ⟨m⟩ ⟨p⟩⟩
  rw [e]
  refine forall_congr' fun A => forall_congr' fun B => forall_congr' fun C => forall_congr' fun D =>
    (Value.eq_iff h₀ (value_hta1Left P h₀ hπ' h S A B C D)
      (value_hta1Right P h₀ hπ h S A B C D)).trans ?_
  rw [sign_mul_eq_sign_mul_iff]
  simp only [AssociatorCochain.pullback, map_mul, add_assoc]

end FurtherProofs.EmergentFermions.FermionDelooping
