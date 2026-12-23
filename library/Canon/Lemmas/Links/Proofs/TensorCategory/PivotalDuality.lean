import Canon.Lemmas.CategoryTheory.KaroubiPivotal
import Canon.Published.TensorCategory.PivotalCompletion
import Canon.Published.TensorCategory.PivotalDuality

/-!
# Pivotal structures from pairings for which mates agree

Let `C` be a monoidal category with chosen right duals `Xᘁ`. A family of pairings which makes every
`Xᘁ` a left dual of `X` as well, and for which the two mates of every morphism agree, compatibly
with the tensor product, is the same as a pivotal duality. So
`CategoryTheory.PivotalCategoryB.ofMatesAgree` and
`Published.TensorCategory.PivotalDuality.pivotalCategory` give the same pivotal structures on `C`,
and these are all pivotal structures. The pivotal structures of the idempotent completion that
`CategoryTheory.Idempotents.Karoubi.pivotalOfMatesAgree` and
`Published.TensorCategory.karoubiPivotalCategory` derive from them agree, too.

## Main results

* `Published.Links.PivotalDuality.pivotalDuality`: the family as a pivotal duality.
* `Published.Links.PivotalDuality.ofMatesAgree_eq`: the pivotal structures agree.
* `Published.Links.PivotalDuality.exists_ofMatesAgree_eq`: every pivotal structure is of this form.
* `Published.Links.PivotalDuality.pivotalOfMatesAgree_eq`: the pivotal structures of the idempotent
  completion agree.
-/

universe v u

namespace Published.Links.PivotalDuality

open CategoryTheory MonoidalCategory Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two pivotal structures with the same isomorphisms from the objects to their double duals are
equal. -/
theorem pivotal_ext {P Q : PivotalCategoryB C} (h : ∀ X, P.pivotalIso X = Q.pivotalIso X) :
    P = Q := by
  obtain ⟨i, _, _⟩ := P
  obtain ⟨j, _, _⟩ := Q
  obtain rfl : i = j := funext h
  rfl

section

variable (p : ∀ X : C, ExactPairing (Xᘁ : C) X)
  (h₁ : ∀ {X Y : C} (f : X ⟶ Y), @MatesAgree C _ _ X (Xᘁ : C) Y (Yᘁ : C) _ (p X) _ (p Y) f)
  (h₂ : ∀ X Y : C, @MatesAgree C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) _
    (p (X ⊗ Y)) _ (@ExactPairing.tensor C _ _ (Yᘁ : C) (Xᘁ : C) Y X (p Y) (p X)) (𝟙 (X ⊗ Y)))

/-- A family of pairings for which the two mates of every morphism agree, compatibly with the tensor
product, is a pivotal duality. -/
def pivotalDuality : TensorCategory.PivotalDuality C where
  pairing := p
  mate_eq f := (h₁ f).symm
  tensorIso_eq X Y := Iso.symm_eq_iff.1 (Iso.ext (h₂ X Y).symm)

/-- **Pivotal structures from pairings.** The pivotal structure
`CategoryTheory.PivotalCategoryB.ofMatesAgree` of a family of pairings for which mates agree is the
pivotal structure `Published.TensorCategory.PivotalDuality.pivotalCategory` of the pivotal duality
that consists of these pairings. -/
theorem ofMatesAgree_eq :
    PivotalCategoryB.ofMatesAgree p h₁ h₂ = (pivotalDuality p h₁ h₂).pivotalCategory :=
  rfl

end

/-- For the pairings of a pivotal duality the two mates of every morphism agree. -/
theorem matesAgree (D : TensorCategory.PivotalDuality C) {X Y : C} (f : X ⟶ Y) :
    @MatesAgree C _ _ X (Xᘁ : C) Y (Yᘁ : C) _ (D.pairing X) _ (D.pairing Y) f :=
  (D.mate_eq f).symm

/-- For the pairings of a pivotal duality the two mates of the identity of a tensor product agree,
between its dual and the tensor product of the duals. -/
theorem matesAgree_tensor (D : TensorCategory.PivotalDuality C) (X Y : C) :
    @MatesAgree C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) _
      (D.pairing (X ⊗ Y)) _
      (@ExactPairing.tensor C _ _ (Yᘁ : C) (Xᘁ : C) Y X (D.pairing Y) (D.pairing X))
      (𝟙 (X ⊗ Y)) :=
  (congrArg Iso.inv (D.tensorIso_eq X Y)).symm

/-- The pivotal structure `Published.TensorCategory.PivotalDuality.pivotalCategory` of a pivotal
duality is the pivotal structure `CategoryTheory.PivotalCategoryB.ofMatesAgree` of its pairings. -/
theorem pivotalCategory_eq (D : TensorCategory.PivotalDuality C) :
    D.pivotalCategory =
      PivotalCategoryB.ofMatesAgree D.pairing (matesAgree D) (matesAgree_tensor D) :=
  rfl

/-- Every pivotal structure is of the form `CategoryTheory.PivotalCategoryB.ofMatesAgree`. -/
theorem exists_ofMatesAgree_eq (P : PivotalCategoryB C) :
    ∃ (p : ∀ X : C, ExactPairing (Xᘁ : C) X)
      (h₁ : ∀ {X Y : C} (f : X ⟶ Y), @MatesAgree C _ _ X (Xᘁ : C) Y (Yᘁ : C) _ (p X) _ (p Y) f)
      (h₂ : ∀ X Y : C, @MatesAgree C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) _
        (p (X ⊗ Y)) _ (@ExactPairing.tensor C _ _ (Yᘁ : C) (Xᘁ : C) Y X (p Y) (p X))
        (𝟙 (X ⊗ Y))),
      PivotalCategoryB.ofMatesAgree p h₁ h₂ = P := by
  refine ⟨fun X => exactPairingCongrRight (P.pivotalIso X),
    fun f => RigidDuals.matesAgree_congrRight P.pivotalIso (fun f => P.pivotalIso_naturality f) f,
    fun X Y => ?_, pivotal_ext fun X => ?_⟩
  · have h := RigidDuals.tensor_evaluation_congrRight P.pivotalIso P.pivotalIso_tensor X Y
    refine @RigidDuals.eq_of_whiskerLeft_comp_evaluation_eq C _ _ _ (X ⊗ Y)
      ((X ⊗ Y)ᘁ : C) (exactPairingCongrRight (P.pivotalIso (X ⊗ Y))) _ _ (h.trans ?_)
    exact (TensorCat.whiskerLeft_leftDualIso_hom_comp_evaluation
      (@ExactPairing.tensor C _ _ (Yᘁ : C) (Xᘁ : C) Y X (exactPairingCongrRight (P.pivotalIso Y))
        (exactPairingCongrRight (P.pivotalIso X)))
      (exactPairingCongrRight (P.pivotalIso (X ⊗ Y)))).symm
  · ext
    apply RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := (Xᘁ : C))
    exact RigidDuals.rightDualIso_hom_whiskerRight_evaluation _ _

section Karoubi

attribute [local instance] Idempotents.Karoubi.monoidalCategoryStruct
  Idempotents.Karoubi.monoidalCategory Idempotents.Karoubi.rightRigidCategory

variable (p : ∀ X : C, ExactPairing (Xᘁ : C) X)
  (h₁ : ∀ {X Y : C} (f : X ⟶ Y), @MatesAgree C _ _ X (Xᘁ : C) Y (Yᘁ : C) _ (p X) _ (p Y) f)
  (h₂ : ∀ X Y : C, @MatesAgree C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) _
    (p (X ⊗ Y)) _ (@ExactPairing.tensor C _ _ (Yᘁ : C) (Xᘁ : C) Y X (p Y) (p X)) (𝟙 (X ⊗ Y)))

/-- **The pivotal structure of the idempotent completion.** The pivotal structure
`CategoryTheory.Idempotents.Karoubi.pivotalOfMatesAgree` of the idempotent completion of `C` is
`Published.TensorCategory.karoubiPivotalCategory`, for the pivotal structure of `C` that belongs to
the same pairings. -/
theorem pivotalOfMatesAgree_eq :
    Idempotents.Karoubi.pivotalOfMatesAgree p h₁ h₂ =
      @TensorCategory.karoubiPivotalCategory C _ _ _ (PivotalCategoryB.ofMatesAgree p h₁ h₂) := by
  refine pivotal_ext fun P => Iso.ext ?_
  apply RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := (Pᘁ : Idempotents.Karoubi C))
  refine (PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation
    (Idempotents.Karoubi.leftDualPairing p h₁ P)).trans ?_
  apply Idempotents.Karoubi.Hom.ext
  let Q := PivotalCategoryB.ofMatesAgree p h₁ h₂
  have hp : rightAdjointMate P.p ≫ rightAdjointMate P.p = rightAdjointMate P.p := by
    rw [← comp_rightAdjointMate, P.idem]
  have hπ : (P.p ≫ (Q.pivotalIso P.X).hom) ≫ rightAdjointMate (rightAdjointMate P.p) =
      P.p ≫ (Q.pivotalIso P.X).hom := by
    rw [Category.assoc, ← Q.pivotalIso_naturality, P.idem_assoc]
  change (P.p ⊗ₘ rightAdjointMate P.p) ≫ @ExactPairing.evaluation _ _ _ (P.Xᘁ : C) P.X (p P.X) =
    ((P.p ≫ (Q.pivotalIso P.X).hom) ⊗ₘ rightAdjointMate P.p) ≫
      (rightAdjointMate (rightAdjointMate P.p) ⊗ₘ rightAdjointMate P.p) ≫
        ε_ (P.Xᘁ : C) ((P.Xᘁ : C)ᘁ : C)
  rw [tensorHom_comp_tensorHom_assoc, hπ, hp, ← tensorHom_comp_whiskerRight, Category.assoc]
  exact congrArg (_ ≫ ·) (PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation (p P.X)).symm

end Karoubi

end Published.Links.PivotalDuality
