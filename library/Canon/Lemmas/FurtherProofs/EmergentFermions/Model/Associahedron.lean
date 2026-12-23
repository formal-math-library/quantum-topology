import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.LineWord

/-!
# The associahedron of a fermion delooping

A pentagonator of the associator of a charge is given by scalars. It satisfies the associahedron
equation exactly when the scalars form a cocycle up to a sign, which depends on the charge.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDelooping.IsAssociahedronScalar`: the law of the scalars.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K} (P : LineCrossing F) (x : AssociatorCochain c)

/-- The law of the scalars of an associahedron. -/
def IsAssociahedronScalar (L : K → K → K → K → ℂˣ) : Prop :=
  ∀ k l m p q : K, (L l m p q * L k (l * m) p q * L k l m (p * q) : ℂ) =
    sign (x.charge (k * l * m) p q * x.charge k l m + x.charge k (l * m * p) q * x.charge l m p +
      (x.charge k l (m * (p * q)) + x.twist k l) * x.charge m p q) *
      (L (k * l) m p q * L k l (m * p) q * L k l m p)

theorem sign_mul_eq_iff (e₁ e₂ e₃ : ZMod 2) {e : ZMod 2} (he : e = e₁ + e₂ + e₃)
    {l₁ l₂ l₃ m₁ m₂ m₃ : ℂ} :
    l₁ * (l₂ * (sign e₁ * l₃)) = sign e₂ * (m₁ * (m₂ * (sign e₃ * m₃))) ↔
      m₁ * m₂ * m₃ = sign e * (l₃ * l₂ * l₁) := by
  subst he
  rw [sign_add, sign_add]
  have h₁ := sign_mul_self e₁
  have h₂ := sign_mul_self e₂
  have h₃ := sign_mul_self e₃
  refine ⟨fun h => ?_, fun h => ?_⟩
  · linear_combination -(sign e₂ * sign e₃) * h - m₁ * m₂ * m₃ * (h₂ + sign e₂ * sign e₂ * h₃)
  · linear_combination -(sign e₂ * sign e₃) * h -
      sign e₁ * l₁ * l₂ * l₃ * (h₂ + sign e₂ * sign e₂ * h₃)

/-- A pentagonator satisfies the associahedron equation exactly when its scalars satisfy the law. -/
theorem associahedron_iff (h₀ : ¬ IsZero (𝟙_ M))
    {π : Bicategory.Pentagonator (tensorAssociator P x)} {L : K → K → K → K → ℂˣ}
    (hπ : ∀ A B C D, Value (π.app A B C D).hom (L A.elt B.elt C.elt D.elt)) :
    π.Associahedron ↔ IsAssociahedronScalar x L := by
  have e : IsAssociahedronScalar x L ↔ ∀ A B C D E : FermionDelooping F c,
      (L B.elt C.elt D.elt E.elt * L A.elt (B.elt * C.elt) D.elt E.elt *
        L A.elt B.elt C.elt (D.elt * E.elt) : ℂ) = _ :=
    ⟨fun h A B C D E => h A.elt B.elt C.elt D.elt E.elt, fun h k l m p q => h ⟨k⟩ ⟨l⟩ ⟨m⟩ ⟨p⟩ ⟨q⟩⟩
  rw [e]
  refine forall_congr' fun A => forall_congr' fun B => forall_congr' fun C => forall_congr' fun D =>
    forall_congr' fun E => ?_
  refine (Value.eq_iff h₀ (.bicategoricalComp (.whiskerRight (.tensorIso3 P x (hπ _ _ _ _)
    ((Value.leftUnitor (𝟙 E)).whiskerLeft _) ?_) _) (.bicategoricalComp
    (.whiskerLeft _ (.whiskerRight (hπ _ _ _ _) _)) (.bicategoricalComp (.whiskerLeft _
    (.whiskerLeft _ (.comp (.inv (.assocNat P x h₀ _ _ _) (sign_mul_self _))
    (.whiskerRight (.tensorHomIso P x (.tensorIdIso P x _ _) (.id _)) _))))
    (.whiskerRight (hπ _ _ _ _) _)))) (.bicategoricalComp (.id _) (.bicategoricalComp
    (.whiskerLeft _ (.whiskerRight (.assocNat P x h₀ _ _ _) _)) (.bicategoricalComp
    (.whiskerLeft _ (.tensorIso3 P x ((Value.leftUnitor (𝟙 A)).whiskerLeft _) (hπ _ _ _ _) ?_))
    (.bicategoricalComp (.whiskerLeft _ (.whiskerRight (hπ _ _ _ _) _)) (.bicategoricalComp
    (.whiskerRight (.comp (.assocNat P x h₀ _ _ _) (.whiskerLeft _
    (.tensorHomIso P x (.id _) (.tensorIdIso P x _ _)))) _)
    (.bicategoricalComp (.whiskerLeft _ (hπ _ _ _ _)) (.id _)))))))).trans ?_
  · simp
  · simp
  · simp only [charge_id, charge_assocApp, elt_tensorObj, mul_assoc A.elt, mul_assoc B.elt,
      mul_assoc C.elt, zero_add, add_zero, mul_zero, mul_one, one_mul]
    exact sign_mul_eq_iff _ _ _ (by ring)

theorem value_pentagonator {L : K → K → K → K → ℂˣ} (hL : IsPentagonScalar x L) (hx : x.IsCocycle)
    (A B C D : FermionDelooping F c) :
    Value ((pentagonator P x hL hx).app A B C D).hom (L A.elt B.elt C.elt D.elt) := by
  have h := ((((FermionLines.HasValue.rightUnitor (F := F) (Iso.refl _)).tensor
    ((FermionLines.HasValue.leftUnitor (Iso.refl _)).whiskerLeft (Iso.refl _))).comp
      (((FermionLines.HasValue.mul rfl).whiskerLeft (Iso.refl _)).comp
        (FermionLines.HasValue.mul (hx A.elt B.elt C.elt D.elt)))).comp
        ((FermionLines.HasValue.mul rfl).inv (one_mul 1))).smul (L A.elt B.elt C.elt D.elt)
  simp only [mul_one] at h
  exact h

/-- The associahedron equation for the pentagonator of a family of scalars. -/
theorem pentagonator_associahedron {L : K → K → K → K → ℂˣ} (hL : IsPentagonScalar x L)
    (hx : x.IsCocycle) (hL' : IsAssociahedronScalar x L) :
    (pentagonator P x hL hx).Associahedron := by
  by_cases h₀ : IsZero (𝟙_ M)
  · intro A B C D E
    exact IsZero.eq_of_src (C := M) (isZero_tensor_left (isZero_tensor_left
      (isZero_tensor_right _ h₀) _) _) _ _
  · exact (associahedron_iff P x h₀ (value_pentagonator P x hL hx)).mpr hL'

end FurtherProofs.EmergentFermions.FermionDelooping
