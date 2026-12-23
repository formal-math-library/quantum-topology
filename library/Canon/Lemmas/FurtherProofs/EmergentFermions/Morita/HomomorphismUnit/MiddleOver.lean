/-
The middle 2-unitors along a monoidal homomorphism.
-/
import Canon.Lemmas.Bicategory.LiftComparison
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.OverCoherence
import Canon.Lemmas.Bicategory.OverPasting
import Canon.Lemmas.Bicategory.OverUnder
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique

/-!
# Middle 2-unitors over one another

Let `H` be the data of a monoidal homomorphism that satisfy (HTA1). The middle 2-unitor of the
source at two objects lies over that of the target if it does so when one of the two objects is the
unit: the unit prism at `1, B, C` gives the left 2-unitors, and with them the unit prism at
`A, 1, B` gives the middle 2-unitor at `A, 1 ⊗ B`.

* `CategoryTheory.Bicategory.MonoidalHomomorphismData.MiddleOver`: the relation.
* `CategoryTheory.Bicategory.MonoidalHomomorphismData.middleOver_id`: the reduction to the unit.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FurtherNotions.UnitUnique
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor.OverCell

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : A ⥤ᵖ D} {z w : D} {X Y : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y}
  {u₁ u₂ u₃ u₄ : z ⟶ w} {p₁ p₂ p₃ p₄ : X ⟶ Y} {n₁ : u₁ ≫ e' ≅ e ≫ F.map p₁}
  {n₂ : u₂ ≫ e' ≅ e ≫ F.map p₂} {n₃ : u₃ ≫ e' ≅ e ≫ F.map p₃}
  {n₄ : u₄ ≫ e' ≅ e ≫ F.map p₄} [cD : BicategoricalCoherence u₂ u₃]
  [cA : BicategoricalCoherence p₂ p₃]

/-- The first factor of a composite up to coherence is cancelled. -/
theorem of_bicategoricalComp_left {t : u₁ ≅ u₂} {t' : u₃ ⟶ u₄} {s : p₁ ≅ p₂} {s' : p₃ ⟶ p₄}
    (h : F.OverCell n₁ n₂ t.hom s.hom) [hc : CoherenceOver cD cA n₂ n₃]
    (h' : F.OverCell n₁ n₄ (t.hom ⊗≫ t') (s.hom ⊗≫ s')) : F.OverCell n₃ n₄ t' s' := by
  have h₁ := (inv (t := t ≪≫ cD.iso) (s := s ≪≫ cA.iso) (h.comp hc.over)).comp h'
  simpa [CategoryTheory.bicategoricalComp] using h₁

/-- The second factor of a composite up to coherence is cancelled. -/
theorem of_bicategoricalComp_right {t : u₁ ⟶ u₂} {t' : u₃ ≅ u₄} {s : p₁ ⟶ p₂} {s' : p₃ ≅ p₄}
    (h : F.OverCell n₃ n₄ t'.hom s'.hom) [hc : CoherenceOver cD cA n₂ n₃]
    (h' : F.OverCell n₁ n₄ (t ⊗≫ t'.hom) (s ⊗≫ s'.hom)) : F.OverCell n₁ n₂ t s := by
  have h₁ := h'.comp (inv (t := cD.iso ≪≫ t') (s := cA.iso ≪≫ s') (hc.over.comp h))
  simpa [CategoryTheory.bicategoricalComp] using h₁

end CategoryTheory.Pseudofunctor.OverCell

namespace CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}

/-- The middle 2-unitor of the source lies over that of the target, at two ends. -/
def MiddleOver {P Q : M'} {A B : M} (e : P ⟶ H.obj A) (f : Q ⟶ H.obj B) : Prop :=
  H.toPseudofunctor.OverCell
    (H.toPseudofunctor.compOver (H.ωSquareAt e H.ι.hom f)
      (H.tensorSquare (H.toPseudofunctor.idOver e) (γSquareAt f)))
    (H.tensorSquare (δEndSquareAt e) (H.toPseudofunctor.idOver f))
    (MB'.twoUnitors.middleApp P Q).hom (MB.twoUnitors.middleApp A B).hom

/-- The left 2-unitor of the source lies over that of the target, at two ends. -/
def LeftOver {Q R : M'} {B C : M} (f : Q ⟶ H.obj B) (g : R ⟶ H.obj C) : Prop :=
  H.toPseudofunctor.OverCell
    (H.toPseudofunctor.compOver (H.ωSquareAt H.ι.hom f g) (γSquareAt (H.tensorEnd f g)))
    (H.tensorSquare (γSquareAt f) (H.toPseudofunctor.idOver g))
    (MB'.twoUnitors.leftApp Q R).hom (MB.twoUnitors.leftApp B C).hom

section Squares

variable {P P' Q Q' : M'} {A A' B B' : M} {u : P ⟶ P'} {v : Q ⟶ Q'} {p : A ⟶ A'} {q : B ⟶ B'}
  {e : P ⟶ H.obj A} {e' : P' ⟶ H.obj A'} {f : Q ⟶ H.obj B} {f' : Q' ⟶ H.obj B'}

/-- The relation moves back along squares over equivalences. -/
theorem MiddleOver.of_squares (n : u ≫ e' ≅ e ≫ H.map p) (m : v ≫ f' ≅ f ≫ H.map q)
    (hp : Bicategory.IsEquivalence p) (hq : Bicategory.IsEquivalence q)
    (h : MiddleOver (H := H) e' f') : MiddleOver (H := H) e f := by
  have h₁ := Pseudofunctor.OverCell.whiskerLeft
    (H.tensorSquare (H.tensorSquare n (H.toPseudofunctor.idOver H.ι.hom)) m) h
  have h₂ := overCell_tensorNat (overCell_rNat n) (Pseudofunctor.OverCell.idNat m)
  have h₃ := Pseudofunctor.OverCell.pasteNat
    (overCell_assocNat n (H.toPseudofunctor.idOver H.ι.hom) m)
    (overCell_tensorNat (Pseudofunctor.OverCell.idNat n) (overCell_lNat m))
  have h₄ := h₃.inv.comp (h₁.comp h₂)
  have e₁ := MB'.twoUnitors.middle_naturality u v
  have e₂ := MB.twoUnitors.middle_naturality p q
  rw [e₁, e₂, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at h₄
  exact Pseudofunctor.OverCell.of_whiskerRight
    (SymBicatGeneral.isEquivalence_tensorHom MB.toTensorAssociator hp hq) h₄

/-- The relation moves along squares under equivalences. -/
theorem MiddleOver.to_squares (n : u ≫ e' ≅ e ≫ H.map p) (m : v ≫ f' ≅ f ≫ H.map q)
    (hu : Bicategory.IsEquivalence u) (hv : Bicategory.IsEquivalence v)
    (h : MiddleOver (H := H) e f) : MiddleOver (H := H) e' f' := by
  have h₁ := Pseudofunctor.OverCell.whiskerRight h (H.tensorSquare n m)
  have h₂ := overCell_tensorNat (overCell_rNat n) (Pseudofunctor.OverCell.idNat m)
  have h₃ := Pseudofunctor.OverCell.pasteNat
    (overCell_assocNat n (H.toPseudofunctor.idOver H.ι.hom) m)
    (overCell_tensorNat (Pseudofunctor.OverCell.idNat n) (overCell_lNat m))
  have h₄ := (h₃.comp h₁).comp h₂.inv
  have e₁ := MB'.twoUnitors.middle_naturality u v
  have e₂ := MB.twoUnitors.middle_naturality p q
  rw [← e₁, ← e₂, Category.assoc, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id,
    Category.comp_id, Category.comp_id] at h₄
  exact Pseudofunctor.OverCell.of_whiskerLeft
    (SymBicatGeneral.isEquivalence_tensorHom MB'.toTensorAssociator
      (SymBicatGeneral.isEquivalence_tensorHom MB'.toTensorAssociator hu
        (Bicategory.IsEquivalence.id _)) hv) h₄

end Squares

section Prism

open Pseudofunctor

variable {P Q R : M'} {A B C : M} {e : P ⟶ H.obj A} {f : Q ⟶ H.obj B} {g : R ⟶ H.obj C}

/-- The side of the unit prism through `μ_{A,B} ⊗ C`. -/
theorem overCell_prismRight (h : MiddleOver (H := H) e f) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.ωSquareAt e H.ι.hom f) (H.toPseudofunctor.idOver g))
          (H.ωSquareAt e (H.tensorEnd H.ι.hom f) g))
        (H.tensorSquare (H.toPseudofunctor.idOver e)
          (H.tensorSquare (γSquareAt f) (H.toPseudofunctor.idOver g))))
      (H.toPseudofunctor.compOver (H.ωSquareAt (H.tensorEnd e H.ι.hom) f g)
        (H.tensorSquare (δEndSquareAt e) (H.toPseudofunctor.idOver (H.tensorEnd f g))))
      (𝟙 _ ⊗≫ MB'.tensorHom (MB'.assocApp P MB'.tensorUnit.unit Q) (𝟙 R) ◁
          (MB'.assocNat (𝟙 P) (MB'.tensorUnit.lApp Q) (𝟙 R)).inv ⊗≫
        (tensorator MB'.tensor (MB'.assocApp P MB'.tensorUnit.unit Q)
            (MB'.tensorHom (𝟙 P) (MB'.tensorUnit.lApp Q)) (𝟙 R) (𝟙 R) ≪≫
          MB'.tensorHomIso (MB'.twoUnitors.middleApp P Q) (λ_ (𝟙 R))).hom ▷
            MB'.assocApp P Q R ⊗≫
        (MB'.assocNat (MB'.tensorUnit.rApp P) (𝟙 Q) (𝟙 R)).hom ⊗≫
        MB'.assocApp (MB'.tensorObj P MB'.tensorUnit.unit) Q R ◁
          (MB'.tensorHomIso (Iso.refl (MB'.tensorUnit.rApp P)) (MB'.tensorIdIso Q R)).hom ⊗≫ 𝟙 _)
      (𝟙 _ ⊗≫ MB.tensorHom (MB.assocApp A MB.tensorUnit.unit B) (𝟙 C) ◁
          (MB.assocNat (𝟙 A) (MB.tensorUnit.lApp B) (𝟙 C)).inv ⊗≫
        (tensorator MB.tensor (MB.assocApp A MB.tensorUnit.unit B)
            (MB.tensorHom (𝟙 A) (MB.tensorUnit.lApp B)) (𝟙 C) (𝟙 C) ≪≫
          MB.tensorHomIso (MB.twoUnitors.middleApp A B) (λ_ (𝟙 C))).hom ▷
            MB.assocApp A B C ⊗≫
        (MB.assocNat (MB.tensorUnit.rApp A) (𝟙 B) (𝟙 C)).hom ⊗≫
        MB.assocApp (MB.tensorObj A MB.tensorUnit.unit) B C ◁
          (MB.tensorHomIso (Iso.refl (MB.tensorUnit.rApp A)) (MB.tensorIdIso B C)).hom ⊗≫ 𝟙 _) :=
  OverCell.bicategoricalComp (OverCell.refl _) <|
  OverCell.bicategoricalComp ((overCell_assocNat (H.toPseudofunctor.idOver e) (γSquareAt f)
    (H.toPseudofunctor.idOver g)).inv.whiskerLeft _) <|
  OverCell.bicategoricalComp (((overCell_tensorator _ _ _ _).comp
    (overCell_tensorHomIso h (OverCell.leftUnitor_hom _))).whiskerRight _) <|
  OverCell.bicategoricalComp (overCell_assocNat _ _ _) <|
  OverCell.bicategoricalComp ((overCell_tensorHomIso (OverCell.refl _)
    overCell_tensorIdIso).whiskerLeft _) (OverCell.refl _)

/-- The cell `A ⊗ λ_{B,C}` of the unit prism. -/
theorem overCell_prismLeft (hl : LeftOver (H := H) f g) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver e) (H.ωSquareAt H.ι.hom f g))
        (H.tensorSquare (H.toPseudofunctor.idOver e) (γSquareAt (H.tensorEnd f g))))
      (H.tensorSquare (H.toPseudofunctor.idOver e)
        (H.tensorSquare (γSquareAt f) (H.toPseudofunctor.idOver g)))
      (tensorator MB'.tensor (𝟙 P) (𝟙 P) (MB'.assocApp MB'.tensorUnit.unit Q R)
          (MB'.tensorUnit.lApp (MB'.tensorObj Q R)) ≪≫
        MB'.tensorHomIso (λ_ (𝟙 P)) (MB'.twoUnitors.leftApp Q R)).hom
      (tensorator MB.tensor (𝟙 A) (𝟙 A) (MB.assocApp MB.tensorUnit.unit B C)
          (MB.tensorUnit.lApp (MB.tensorObj B C)) ≪≫
        MB.tensorHomIso (λ_ (𝟙 A)) (MB.twoUnitors.leftApp B C)).hom :=
  (overCell_tensorator _ _ _ _).comp (overCell_tensorHomIso (OverCell.leftUnitor_hom _) hl)

/-- The unit prism gives the middle 2-unitor at a tensor product in the second place. -/
theorem MiddleOver.tensor (hH : H.HTA1 MB MB') (h : MiddleOver (H := H) e f)
    (hl : LeftOver (H := H) f g) : MiddleOver (H := H) e (H.tensorEnd f g) := by
  have ht := overCell_prismRight (g := g) h
  rw [← MB'.unitPrism₂, ← MB.unitPrism₂] at ht
  have hA := (overCell_prismLeft (e := e) hl).inv.whiskerLeft
    (H.toPseudofunctor.compOver
      (H.tensorSquare (H.ωSquareAt e H.ι.hom f) (H.toPseudofunctor.idOver g))
      (H.ωSquareAt e (H.tensorEnd H.ι.hom f) g))
  have h₁ := OverCell.of_bicategoricalComp_left
    (t := whiskerLeftIso _ (tensorator MB'.tensor (𝟙 P) (𝟙 P)
      (MB'.assocApp MB'.tensorUnit.unit Q R) (MB'.tensorUnit.lApp (MB'.tensorObj Q R)) ≪≫
        MB'.tensorHomIso (λ_ (𝟙 P)) (MB'.twoUnitors.leftApp Q R)).symm)
    (s := whiskerLeftIso _ (tensorator MB.tensor (𝟙 A) (𝟙 A)
      (MB.assocApp MB.tensorUnit.unit B C) (MB.tensorUnit.lApp (MB.tensorObj B C)) ≪≫
        MB.tensorHomIso (λ_ (𝟙 A)) (MB.twoUnitors.leftApp B C)).symm) hA ht
  have h₂ := OverCell.of_bicategoricalComp_left
    (t := whiskerRightIso (MB'.pentagonator.app P MB'.tensorUnit.unit Q R) _)
    (s := whiskerRightIso (MB.pentagonator.app A MB.tensorUnit.unit B C) _)
    ((overCell_pentagonator hH e H.ι.hom f g).whiskerRight _) h₁
  exact OverCell.of_whiskerLeft (isEquivalence_assocApp _ _ _) h₂

/-- The unit prism gives the left 2-unitor from two middle 2-unitors whose first object is
equivalent to the unit. -/
theorem LeftOver.of_middle (hH : H.HTA1 MB MB') (h : MiddleOver (H := H) e f)
    (h' : MiddleOver (H := H) e (H.tensorEnd f g)) (hf : Bicategory.IsEquivalence f)
    (he : Bicategory.IsEquivalence e) (hg : Bicategory.IsEquivalence g)
    {x : MB'.tensorUnit.unit ⟶ P} (hx : Bicategory.IsEquivalence x) :
    LeftOver (H := H) f g := by
  have ht := overCell_prismRight (g := g) h
  rw [← MB'.unitPrism₂, ← MB.unitPrism₂] at ht
  have h₁ := OverCell.bicategoricalComp
    ((overCell_pentagonator hH e H.ι.hom f g).whiskerRight
      (H.tensorSquare (H.toPseudofunctor.idOver e) (γSquareAt (H.tensorEnd f g))))
    (OverCell.whiskerLeft (H.ωSquareAt (H.tensorEnd e H.ι.hom) f g) h')
  have h₂ := OverCell.of_bicategoricalComp_right
    (n₂ := H.toPseudofunctor.compOver
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.ωSquareAt e H.ι.hom f) (H.toPseudofunctor.idOver g))
        (H.ωSquareAt e (H.tensorEnd H.ι.hom f) g))
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver e) (H.ωSquareAt H.ι.hom f g))
        (H.tensorSquare (H.toPseudofunctor.idOver e) (γSquareAt (H.tensorEnd f g)))))
    (t' := whiskerRightIso (MB'.pentagonator.app P MB'.tensorUnit.unit Q R) _ ≪⊗≫
      whiskerLeftIso _ (MB'.twoUnitors.middleApp P (MB'.tensorObj Q R)))
    (s' := whiskerRightIso (MB.pentagonator.app A MB.tensorUnit.unit B C) _ ≪⊗≫
      whiskerLeftIso _ (MB.twoUnitors.middleApp A (MB.tensorObj B C))) h₁ ht
  have h₃ := OverCell.of_whiskerLeft (IsEquivalence.comp
    (SymBicatGeneral.isEquivalence_tensorHom MB'.toTensorAssociator
      (isEquivalence_assocApp _ _ _) (IsEquivalence.id _)) (isEquivalence_assocApp _ _ _)) h₂
  have h₄ := h₃.comp (overCell_tensorator (H.toPseudofunctor.idOver e)
    (H.toPseudofunctor.idOver e) (H.ωSquareAt H.ι.hom f g) (γSquareAt (H.tensorEnd f g)))
  simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h₄
  have hfg := isEquivalence_tensorEnd (H := H) hf hg
  have h₅ := Pseudofunctor.overCell_under₂ hfg
    (H.tensorSquare (γSquareAt f) (H.toPseudofunctor.idOver g))
    (H.toPseudofunctor.compOver (H.ωSquareAt H.ι.hom f g) (γSquareAt (H.tensorEnd f g)))
    (MB.twoUnitors.leftApp B C).inv
  have h₆ := OverCell.unique_under (isEquivalence_tensorEnd (H := H) he hfg)
    (overCell_tensor (OverCell.leftUnitor_inv (H.toPseudofunctor.idOver e)) h₅) h₄ rfl
  obtain ⟨y, ⟨η⟩, -⟩ := hx
  have h₇ := MB'.tensorUnit.tensor_cancel_left (λ_ (𝟙 P)).symm (ρ_ x) η.symm h₆
  rw [h₇] at h₅
  exact OverCell.inv (t := (MB'.twoUnitors.leftApp Q R).symm)
    (s := (MB.twoUnitors.leftApp B C).symm) h₅

end Prism

/-- **The middle 2-unitor of the source lies over that of the target** if it does so when one of
the two objects is the unit. -/
theorem middleOver_id (hH : H.HTA1 MB MB')
    (h₁ : ∀ B, MiddleOver (𝟙 (H.obj MB.tensorUnit.unit)) (𝟙 (H.obj B)))
    (h₂ : ∀ A, MiddleOver (𝟙 (H.obj A)) (𝟙 (H.obj MB.tensorUnit.unit))) (A B : M) :
    MiddleOver (𝟙 (H.obj A)) (𝟙 (H.obj B)) := by
  have hl : LeftOver (𝟙 (H.obj MB.tensorUnit.unit)) (𝟙 (H.obj B)) :=
    LeftOver.of_middle (e := 𝟙 (H.obj MB.tensorUnit.unit)) hH (h₁ _)
      (MiddleOver.of_squares (whiskerLeftIso _ (H.mapId _).symm)
        (whiskerLeftIso _ (H.mapId _).symm) (IsEquivalence.id _) (IsEquivalence.id _) (h₁ _))
      (IsEquivalence.id _) (IsEquivalence.id _) (IsEquivalence.id _)
      ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩
  exact MiddleOver.to_squares (whiskerLeftIso _ (H.mapId _).symm)
    (ρ_ (H.tensorEnd (𝟙 (H.obj MB.tensorUnit.unit)) (𝟙 (H.obj B)) ≫
      H.map (MB.tensorUnit.lApp B))) (IsEquivalence.id _) (IsEquivalence.comp
        (isEquivalence_tensorEnd (IsEquivalence.id _) (IsEquivalence.id _))
        (SymBicatGeneral.isEquivalence_pseudofunctor_map _ (isEquivalence_lApp _ _)))
    (MiddleOver.tensor hH (h₂ A) hl)

end CategoryTheory.Bicategory.MonoidalHomomorphismData
