import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.NormalDatum
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.InverseLines
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Presentation

/-!
# Values of composite half-braidings

Let two half-braidings in the delooping of a fermion consist of lines of charge zero. The value of
the monoidality cell of their composite is the product of their values and of values of the
pentagonator.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.value_tensorMonoidality`
* `FurtherProofs.EmergentFermions.FermionDatum.value_mul_value_eq`: the monoidality of a
  half-braiding that absorbs itself is a coboundary.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

open HigherFusion FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}

namespace FermionDelooping

variable {K : Type w} [Group K] {c : CentralInvolution K} (P : LineCrossing F)
  (x : AssociatorCochain c)

section Operations

variable {A B C D B' C' : FermionDelooping F c} {z : ℂ}

theorem Value.tensorInterchange (f : A ⟶ B) (g : B' ⟶ C') [IsLine f] [IsLine g] :
    Value ((tensorAssociator P x).tensorInterchange f g).hom
      (sign (IsLine.charge f * IsLine.charge g)) :=
  .congr ((Value.tensorator P x f (𝟙 _) (𝟙 _) g).comp ((Value.tensorHomIso P x
    ((Value.rightUnitor f).comp ((Value.leftUnitor f).inv (one_mul 1)))
      ((Value.leftUnitor g).comp ((Value.rightUnitor g).inv (one_mul 1)))).comp
        ((Value.tensorator P x (𝟙 _) f g (𝟙 _)).inv (sign_mul_self _)))) (by simp)

theorem value_rightComp (f : A ⟶ B) (g : B ⟶ C) [IsLine f] [IsLine g] (E : FermionDelooping F c) :
    Value (rightComp (S := tensorAssociator P x) f g E).hom 1 :=
  .congr ((Value.tensorHomIso P x (.id (f ≫ g)) ((Value.leftUnitor (𝟙 E)).inv (one_mul 1))).comp
    ((Value.tensorator P x f g (𝟙 E) (𝟙 E)).inv (sign_mul_self _))) (by simp)

theorem value_leftComp (E : FermionDelooping F c) (f : A ⟶ B) (g : B ⟶ C) [IsLine f] [IsLine g] :
    Value (leftComp (S := tensorAssociator P x) E f g).hom 1 :=
  .congr ((Value.tensorHomIso P x ((Value.rightUnitor (𝟙 E)).inv (one_mul 1)) (.id (f ≫ g))).comp
    ((Value.tensorator P x (𝟙 E) (𝟙 E) f g).inv (sign_mul_self _))) (by simp)

variable {x₁ : A ⟶ B} {x₂ : B ⟶ C} {x₃ : C ⟶ D} {y₁ : A ⟶ B'} {y₂ : B' ⟶ C'} {y₃ : C' ⟶ D}
  [IsLine x₁] [IsLine x₂] [IsLine x₃] [IsLine y₁] [IsLine y₂] [IsLine y₃]
  {e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃}

theorem Value.tensorRightIso3 (h : Value e.hom z) (E : FermionDelooping F c) :
    Value ((tensorAssociator P x).tensorRightIso3 e E).hom z :=
  .congr (((Value.tensorator P x x₂ x₃ (𝟙 E) (𝟙 E)).whiskerLeft _).comp ((Value.tensorator P x x₁ _
    (𝟙 E) _).comp ((Value.tensorHomIso P x h (.id _)).comp (((Value.tensorator P x y₁ _ (𝟙 E) _).inv
      (sign_mul_self _)).comp (((Value.tensorator P x y₂ y₃ (𝟙 E) (𝟙 E)).inv
        (sign_mul_self _)).whiskerLeft _))))) (by simp)

theorem Value.tensorLeftIso3 (E : FermionDelooping F c) (h : Value e.hom z) :
    Value ((tensorAssociator P x).tensorLeftIso3 E e).hom z :=
  .congr (((Value.tensorator P x (𝟙 E) (𝟙 E) x₂ x₃).whiskerLeft _).comp ((Value.tensorator P x (𝟙 E)
    _ x₁ _).comp ((Value.tensorHomIso P x (.id _) h).comp (((Value.tensorator P x (𝟙 E) _ y₁ _).inv
      (sign_mul_self _)).comp (((Value.tensorator P x (𝟙 E) (𝟙 E) y₂ y₃).inv
        (sign_mul_self _)).whiskerLeft _))))) (by simp)

end Operations

variable {P x}

theorem value_mul_of_cellMonoidal (h₀ : ¬ IsZero (𝟙_ M)) {U V : FermionDelooping F c}
    {h : BraidFamily (tensorAssociator P x) U} {h' : BraidFamily (tensorAssociator P x) V}
    [∀ A, IsLine (h A)] [∀ A, IsLine (h' A)] (hh : ∀ A, IsLine.charge (h A) = 0)
    (hh' : ∀ A, IsLine.charge (h' A) = 0) {f : U ⟶ V} [IsLine f] (hf : IsLine.charge f = 0)
    {R : ∀ A B, MonoidalityCell (tensorAssociator P x) h A B}
    {R' : ∀ A B, MonoidalityCell (tensorAssociator P x) h' A B} {m m' : K → K → ℂˣ}
    (hm : ∀ A B, Value (R A B).hom (m A.elt B.elt))
    (hm' : ∀ A B, Value (R' A B).hom (m' A.elt B.elt))
    {γ : CellOver (tensorAssociator P x) h h' f} {g : K → ℂˣ}
    (hg : ∀ A, Value (γ A).hom (g A.elt)) (hγ : CellMonoidal R R' γ) (k l : K) :
    m' k l * (g k * g l) = g (k * l) * m k l := by
  have h₁ : Value (cellAtTensor γ ⟨k⟩ ⟨l⟩).hom (g (k * l)) :=
    .congr ((Value.whiskerRight (.tensorHomIso P x (.id _) (.tensorIdIso P x _ _)) _).comp
      ((hg _).comp (.whiskerLeft _ (.tensorHomIso P x (.inv (.tensorIdIso P x _ _) (one_mul 1))
        (.id _))))) (by simp)
  have h₂ := (Value.eq_iff h₀ (((hm' ⟨k⟩ ⟨l⟩).whiskerLeft _).comp (.pasteNat (.tensorNat P x (hg _)
    (.idNat _)) (.pasteNat (.assocNat P x h₀ _ _ _) (.tensorNat P x (.idNat _) (hg _)))))
      (.comp (.pasteNat (.assocNat P x h₀ _ _ _) (.pasteNat h₁ (.assocNat P x h₀ _ _ _)))
        ((hm ⟨k⟩ ⟨l⟩).whiskerRight _))).1 (hγ ⟨k⟩ ⟨l⟩)
  ext
  simpa [hh, hh', hf] using h₂

variable {u v : K} {h : BraidFamily (tensorAssociator P x) ⟨u⟩}
  {k : BraidFamily (tensorAssociator P x) ⟨v⟩} [∀ A, IsLine (h A)] [∀ A, IsLine (k A)]
  [InverseLines P x]

noncomputable instance isLineTensorFamily (A : FermionDelooping F c) :
    IsLine (tensorFamily h k A) :=
  (inferInstance : IsLine ((tensorAssociator P x).assocApp _ _ _ ≫
    (tensorAssociator P x).tensorHom (𝟙 _) (k A) ≫ (tensorAssociator P x).assocInvApp _ _ _ ≫
      (tensorAssociator P x).tensorHom (h A) (𝟙 _) ≫ (tensorAssociator P x).assocApp _ _ _))

theorem charge_tensorFamily (A : FermionDelooping F c) : IsLine.charge (tensorFamily h k A) =
    x.charge u v A.elt + (IsLine.charge (k A) + (x.charge u A.elt v + (IsLine.charge (h A) +
      x.charge A.elt u v))) := by
  change x.charge u v A.elt + (0 + IsLine.charge (k A) +
    (IsLine.charge ((tensorAssociator P x).assocInvApp ⟨u⟩ A ⟨v⟩) +
      (IsLine.charge (h A) + 0 + x.charge A.elt u v))) = _
  simp

variable (hh : ∀ A, IsLine.charge (h A) = 0) (hk : ∀ A, IsLine.charge (k A) = 0)
  [TensorCat.IsFusion ℂ M] {π : Bicategory.Pentagonator (tensorAssociator P x)}
  {L : K → K → K → K → ℂˣ}
  (hπ : ∀ A B C D, Value (π.app A B C D).hom (L A.elt B.elt C.elt D.elt))

include hπ

theorem value_middleAssociators (A B : FermionDelooping F c) :
    Value (middleAssociators (a := ⟨u⟩) (b := ⟨v⟩) π A B).hom (L u A.elt B.elt v) := by
  unfold middleAssociators
  exact .congr (.bicategoricalComp (.id _) (.bicategoricalComp (.whiskerRight
    (.inv (value_counit P x _ _ _) (one_mul 1)) _) (.bicategoricalComp (.whiskerLeft _
      (.whiskerRight (.inv (value_pentagonLeftIso hπ _ _ _ _) (inv_mul_cancel₀ (Units.ne_zero _)))
        _)) (.bicategoricalComp (.whiskerLeft _ (.inv (InverseLines.value_unit _ _ _) (one_mul 1)))
          (.id _))))) (by simp)

include hk

theorem value_gatherRight (A B : FermionDelooping F c) :
    Value (gatherRight (a := ⟨u⟩) π k A B).hom (L u A.elt v B.elt)⁻¹ := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have h₀ : ¬ IsZero (𝟙_ M) := Simple.not_isZero _
  unfold gatherRight
  exact .congr (.bicategoricalComp (.id _) (.bicategoricalComp (.whiskerLeft _ (.whiskerRight
    (value_pentagonLeftIso hπ _ _ _ _) _)) (.bicategoricalComp (.whiskerLeft _ (.comp
      (.whiskerLeft _ (.tensorHomIso P x (.inv (.tensorIdIso P x _ _) (one_mul 1)) (.id _)))
        (.inv (value_assocInvNat P x _ _ _) (sign_mul_self _)))) (.bicategoricalComp
          (.whiskerRight (.assocNat P x h₀ _ _ _) _) (.id _))))) (by simp [hk])

include hh

omit hk in
theorem value_gatherLeft (A B : FermionDelooping F c) :
    Value (gatherLeft (b := ⟨v⟩) π h A B).hom (L A.elt u B.elt v)⁻¹ := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have h₀ : ¬ IsZero (𝟙_ M) := Simple.not_isZero _
  unfold gatherLeft
  exact .congr (.bicategoricalComp (.id _) (.bicategoricalComp (.whiskerLeft _ (.whiskerRight
    (value_pentagonRightIso hπ _ _ _ _) _)) (.bicategoricalComp (.whiskerLeft _ (.inv
      (.assocNat P x h₀ _ _ _) (sign_mul_self _))) (.bicategoricalComp (.whiskerRight (.comp
        (.whiskerRight (.tensorHomIso P x (.id _) (.inv (.tensorIdIso P x _ _) (one_mul 1))) _)
          (value_assocInvNat P x _ _ _)) _) (.id _))))) (by simp [hh])

omit [InverseLines P x] in
theorem value_interchangePast (A B : FermionDelooping F c) :
    Value (interchangePast π h k A B).hom (L A.elt u v B.elt) := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have h₀ : ¬ IsZero (𝟙_ M) := Simple.not_isZero _
  unfold interchangePast
  exact .congr (.bicategoricalComp (.id _) (.bicategoricalComp (.whiskerLeft _ (.whiskerRight
    (hπ _ _ _ _) _)) (.bicategoricalComp (.whiskerRight (.comp (.assocNat P x h₀ _ _ _)
      (.whiskerLeft _ (.tensorHomIso P x (.id _) (.tensorIdIso P x _ _)))) _) (.bicategoricalComp
        (.whiskerLeft _ (.comp (.inv (.assocNat P x h₀ _ _ _) (sign_mul_self _)) (.whiskerRight
          (.tensorHomIso P x (.tensorIdIso P x _ _) (.id _)) _))) (.bicategoricalComp (.whiskerLeft
            _ (.whiskerRight (.tensorInterchange P x _ _) _)) (.id _)))))) (by simp [hh, hk])

/-- **The value of the monoidality of a composite half-braiding.** -/
theorem value_tensorMonoidality {m n : K → K → ℂˣ}
    {R : ∀ A B, MonoidalityCell (tensorAssociator P x) h A B}
    {S : ∀ A B, MonoidalityCell (tensorAssociator P x) k A B}
    (hR : ∀ A B, Value (R A B).hom (m A.elt B.elt)) (hS : ∀ A B, Value (S A B).hom (n A.elt B.elt))
    (A B : FermionDelooping F c) : Value (tensorMonoidality π R S A B).hom ((L A.elt u v B.elt *
      (L u A.elt v B.elt)⁻¹ * L u v A.elt B.elt * (L A.elt u B.elt v)⁻¹ * L u A.elt B.elt v *
        L A.elt B.elt u v)⁻¹ * (m A.elt B.elt * n A.elt B.elt) : ℂˣ) := by
  unfold tensorMonoidality isLineTensorFamily tensorFamily
  refine .inv (.comp (.whiskerRight (.comp (value_rightComp P x _ _ _) (.whiskerLeft _ (.comp
    (value_rightComp P x _ _ _) (.whiskerLeft _ (.comp (value_rightComp P x _ _ _) (.whiskerLeft _
      (value_rightComp P x _ _ _))))))) _) (.bicategoricalComp (.whiskerLeft _ (.whiskerLeft _
        (.comp (value_leftComp P x _ _ _) (.whiskerLeft _ (.comp (value_leftComp P x _ _ _)
          (.whiskerLeft _ (.comp (value_leftComp P x _ _ _) (.whiskerLeft _
            (value_leftComp P x _ _ _)))))))))
    (.bicategoricalComp (.whiskerLeft _ (.whiskerRight (value_interchangePast hh hk hπ _ _) _))
    (.bicategoricalComp (.whiskerLeft _ (.whiskerRight (value_gatherRight hk hπ _ _) _))
    (.bicategoricalComp (.whiskerLeft _ (.whiskerRight (.tensorLeftIso3 P x _ (.inv (hS _ _)
      (Units.mul_inv _))) _))
    (.bicategoricalComp (.whiskerRight (hπ _ _ _ _) _)
    (.bicategoricalComp (.whiskerLeft _ (.whiskerRight (value_gatherLeft hh hπ _ _) _))
    (.bicategoricalComp (.whiskerLeft _ (.whiskerRight (value_middleAssociators hπ _ _) _))
    (.bicategoricalComp (.whiskerLeft _ (.whiskerRight (.tensorRightIso3 P x (.inv (hR _ _)
      (Units.mul_inv _)) _) _))
    (.bicategoricalComp (.whiskerLeft _ (.whiskerRight (.inv (.whiskerTensorRight P x (.inv
      (value_counit P x _ _ _) (one_mul 1)) _) (one_mul 1)) _))
    (.bicategoricalComp (.whiskerLeft _ (hπ _ _ _ _)) (.id _)))))))))))) ?_
  simp only [one_mul, mul_one, Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

end FermionDelooping

/-- **The monoidality of a half-braiding of the unit that absorbs itself is a coboundary.** -/
theorem FermionDatum.value_mul_value_eq [TensorCat.IsFusion ℂ M] {P : LineCrossing F}
    {d : FermionDatum} (hd : d.IsNormal) [InverseLines P d.cochain]
    {h : BraidFamily (tensorAssociator P d.cochain) ⟨1⟩} [∀ A, IsLine (h A)]
    (hh : ∀ A, IsLine.charge (h A) = 0)
    {R : ∀ A B, MonoidalityCell (tensorAssociator P d.cochain) h A B}
    {f : (tensorAssociator P d.cochain).tensorObj ⟨1⟩ ⟨1⟩ ⟶ ⟨1⟩} [IsLine f]
    (hf : IsLine.charge f = 0)
    {γ : CellOver (tensorAssociator P d.cochain) (tensorFamily h h) h f}
    (hγ : CellMonoidal (tensorMonoidality (d.pentagonator P) R R) R γ) {g : d.group → ℂˣ}
    (hg : ∀ A, Value (γ A).hom (g A.elt)) {m : d.group → d.group → ℂˣ}
    (hm : ∀ A B, Value (R A B).hom (m A.elt B.elt)) (k l : d.group) :
    g k * g l = g (k * l) * m k l := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have hm' (A B : FermionDelooping F d.involution) : Value
      (tensorMonoidality (d.pentagonator P) R R A B).hom (m A.elt B.elt * m A.elt B.elt : ℂˣ) :=
    .congr (value_tensorMonoidality hh hh (value_pentagonator P d.cochain d.isPentagonScalar
      d.isCocycle) hm hm A B) (by simp [hd.scalar_first, hd.scalar_second, hd.scalar_third])
  have hc (A : FermionDelooping F d.involution) : IsLine.charge (tensorFamily h h A) = 0 := by
    simp [charge_tensorFamily, hh, hd.cochain.one_left, hd.cochain.one_middle]
  have h := value_mul_of_cellMonoidal (Simple.not_isZero _) hc hh hf
    (m := fun k l => m k l * m k l) hm' hm hg hγ k l
  exact mul_left_cancel (h.trans (mul_left_comm _ _ _))

end FurtherProofs.EmergentFermions
