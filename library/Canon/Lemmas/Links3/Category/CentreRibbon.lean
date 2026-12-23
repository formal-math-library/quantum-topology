/-
The twist of the Drinfeld centre of a spherical category commutes with duals.
-/
import Canon.TensorCat.AdditiveSpherical
import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.Lemmas.DrinfeldCenter.PointedCenter
import Canon.Lemmas.DrinfeldCenter.TwistKink
import Canon.Lemmas.TensorCat.DualKink
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalTwistBalanced

/-!
# The ribbon structure of the Drinfeld centre of a spherical category

In a braided pivotal category the dual of the twist of `X` is the braiding of the dual of `X` with
itself, closed on the left, while the twist of the dual is the same braiding closed on the right.
In the Drinfeld centre of a spherical category with non-degenerate trace pairing the two closures
agree, because every morphism of the underlying category passes through a half-braiding.

## Main results

* `Published3.DrinfeldCenter.rightPartialTrace_halfBraiding`: the two closures agree.
* `Published3.DrinfeldCenter.isRibbon_pivotalTwist`: the twist is a ribbon structure.
* `Published3.DrinfeldCenter.scalar_pivotalTwist_charObj`: the twist in the centre of a pointed
  category.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.DrinfeldCenter
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality leftDualPairing leftTrace
  rightTrace)

universe v u

namespace Published3.DrinfeldCenter

section Braided

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [PivotalCategoryB D]

/-- In a braided pivotal category the dual of the twist of `X` is the braiding of `Xᘁ` with itself,
closed on the left. -/
theorem rightAdjointMate_pivotalTwist (X : D) :
    rightAdjointMate ((pivotalTwist D pivotalIso pivotalIso_naturality).hom.app X) =
      @Pivotal.leftPartialTrace D _ _ (Xᘁ : D) ((Xᘁ : D)ᘁ : D) _ (leftDualPairing (Xᘁ : D)) _ _
        (β_ (Xᘁ : D) (Xᘁ : D)).hom := by
  let t : X ≅ X := (pivotalTwist D pivotalIso pivotalIso_naturality).app X
  let t' : (Xᘁ : D) ≅ (Xᘁ : D) :=
    { hom := rightAdjointMate t.hom
      inv := rightAdjointMate t.inv
      hom_inv_id := by rw [← comp_rightAdjointMate, t.inv_hom_id, rightAdjointMate_id]
      inv_hom_id := by rw [← comp_rightAdjointMate, t.hom_inv_id, rightAdjointMate_id] }
  have h := Pivotal.leftPartialTrace_braiding_self_dual X (Xᘁ : D) t t' rfl
  have h' : @Pivotal.leftPartialTrace D _ _ (Xᘁ : D) X (leftDualPairing X) _ _ _
      (β_ (Xᘁ : D) (Xᘁ : D)).hom = t'.hom := by
    dsimp only [Pivotal.leftPartialTrace] at h ⊢
    rw [leftDualPairing_evaluation_eq_twistedPairing]
    exact h
  let _ := leftDualPairing X
  let _ := leftDualPairing (Xᘁ : D)
  exact h'.symm.trans (Pivotal.leftPartialTrace_eq_of_matesAgree (Xᘁ : D) X _
    (PivotalCategoryB.matesAgree_id_rightDual X) _)

end Braided

section Centre

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [Preadditive C] [MonoidalPreadditive C]

/-- In a spherical category with non-degenerate trace pairing the half-braiding of an object of the
centre with its own underlying object has the same closure on the left and on the right. -/
theorem rightPartialTrace_halfBraiding (hC : IsNonDegenerate C) (Y : TensorCat.DrinfeldCenter C) :
    @Pivotal.rightPartialTrace C _ _ ((forget C).obj Y) _ _ (leftDualPairing _) _ _
        (halfBraiding Y ((forget C).obj Y)).hom =
      @Pivotal.leftPartialTrace C _ _ ((forget C).obj Y) _ _ (leftDualPairing _) _ _
        (halfBraiding Y ((forget C).obj Y)).hom := by
  let A := (forget C).obj Y
  let e : A ⊗ A ⟶ A ⊗ A := (halfBraiding Y A).hom
  let r := @Pivotal.rightPartialTrace C _ _ A _ _ (leftDualPairing _) _ _ e
  let l := @Pivotal.leftPartialTrace C _ _ A _ _ (leftDualPairing _) _ _ e
  have key (g : A ⟶ A) : leftTrace (r ≫ g) = leftTrace (l ≫ g) :=
    calc leftTrace (r ≫ g) = rightTrace (g ≫ r) := by
          rw [PivotalCategoryB.leftTrace_comp_comm, IsSpherical.leftTrace_eq_rightTrace]
      _ = rightTrace (g ▷ A ≫ e) := (PivotalCategoryB.rightTrace_whiskerRight_comp g e).symm
      _ = rightTrace (A ◁ g ≫ e) := by
          rw [PivotalCategoryB.rightTrace_comp_comm]
          exact congrArg _ (halfBraiding_naturality Y g).symm
      _ = leftTrace (g ≫ l) := by
          rw [← IsSpherical.leftTrace_eq_rightTrace, PivotalCategoryB.leftTrace_whiskerLeft_comp]
      _ = leftTrace (l ≫ g) := PivotalCategoryB.leftTrace_comp_comm g l
  refine sub_eq_zero.mp ((hC A A).1 (r - l) fun g => ?_)
  have h := PivotalCategoryB.leftTrace_add ((r - l) ≫ g) (l ≫ g)
  rw [← Preadditive.add_comp, sub_add_cancel, key] at h
  exact right_eq_add.mp h

omit [IsSpherical C] [Preadditive C] [MonoidalPreadditive C] in
/-- The self-braiding of an object of the centre, closed on the left, lies over the half-braiding of
this object with its own underlying object, closed on the left. -/
theorem forget_map_leftPartialTrace_braiding (Y : TensorCat.DrinfeldCenter C) :
    (forget C).map (@Pivotal.leftPartialTrace _ _ _ Y _ _ (leftDualPairing Y) _ _ (β_ Y Y).hom) =
      @Pivotal.leftPartialTrace C _ _ ((forget C).obj Y) _ _ (leftDualPairing _) _ _
        (halfBraiding Y ((forget C).obj Y)).hom := by
  let _ := leftDualPairing Y
  let _ := leftDualPairing ((forget C).obj Y)
  have hη : (forget C).map (η_ (Yᘁ : TensorCat.DrinfeldCenter C) Y) =
      η_ (((forget C).obj Y)ᘁ : C) ((forget C).obj Y) := by
    rw [PivotalCategoryB.leftDualPairing_coevaluation,
      PivotalCategoryB.leftDualPairing_coevaluation, Functor.map_comp, forget_map_whiskerLeft,
      forget_map_pivotalIso_inv]
    rfl
  exact forget_map_leftPartialTrace Y (Yᘁ : TensorCat.DrinfeldCenter C)
    (p := (inferInstance : ExactPairing ((forget C).obj Y) (((forget C).obj Y)ᘁ : C)))
    (q := leftDualPairing ((forget C).obj Y)) hη rfl (β_ Y Y).hom

/-- The twist of the Drinfeld centre of a spherical category with non-degenerate trace pairing is a
ribbon structure. -/
theorem isRibbon_pivotalTwist (hC : IsNonDegenerate C) :
    IsRibbon (pivotalTwist (TensorCat.DrinfeldCenter C) pivotalIso pivotalIso_naturality) := by
  refine ⟨isTwist_pivotalTwist _, fun X => (rightAdjointMate_pivotalTwist X).trans ?_⟩
  refine (forget C).map_injective ?_
  rw [forget_map_leftPartialTrace_braiding, ← rightPartialTrace_halfBraiding hC,
    forget_map_pivotalTwist_hom_app]

end Centre

section Pointed

attribute [local instance] Pointed.rigidCategory

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}
  [PivotalCategoryB (Pointed b)]

/-- In the centre of a pointed category the twist of the object of degree `g` with half-braidings
`χ u` is `χ g` times the scalar of the pivotal isomorphism. -/
theorem scalar_pivotalTwist_charObj (g : G) (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    Pointed.scalar ((forget (Pointed b)).map ((pivotalTwist (TensorCat.DrinfeldCenter (Pointed b))
        pivotalIso pivotalIso_naturality).hom.app (Pointed.charObj g χ hχ))) =
      χ g * Pointed.scalar (PivotalCategoryB.pivotalIso (⟨g⟩ : Pointed b)).hom := by
  let x : Pointed b := ⟨g⟩
  let m : x ⊗ x ⟶ x ⊗ x := (halfBraiding (Pointed.charObj g χ hχ) x).hom
  have h : Pointed.scalar ((ρ_ x).inv ≫ x ◁ η_ x (xᘁ : Pointed b) ≫ (α_ x x (xᘁ : Pointed b)).inv ≫
      m ▷ (xᘁ : Pointed b) ≫ (α_ x x (xᘁ : Pointed b)).hom ≫
        x ◁ ((PivotalCategoryB.pivotalIso x).hom ▷ (xᘁ : Pointed b) ≫
          ε_ (xᘁ : Pointed b) ((xᘁ : Pointed b)ᘁ : Pointed b)) ≫ (ρ_ x).hom) =
      Pointed.scalar m * Pointed.scalar (PivotalCategoryB.pivotalIso x).hom := by
    simp
  rw [forget_map_pivotalTwist_hom_app]
  exact h

end Pointed

end Published3.DrinfeldCenter
