import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The Koszul symmetry of graded vector spaces

Let `p` be a homomorphism from the degrees to the integers.  Besides the plain symmetry
`v ⊗ w ↦ w ⊗ v`, graded vector spaces have the Koszul symmetry, which puts the sign
`(-1) ^ (p i * p j)` on the exchange of vectors of degrees `i` and `j`.  The plain one is the case
`p = 0`, and the hexagon for `p` is the plain hexagon with the same sign on both sides.

## Main definitions

* `LanglandsStatement.koszulHom`: the exchange of factors with its sign.
* `LanglandsStatement.koszulSymmetry`: the symmetric monoidal category that it gives.

## Main results

* `LanglandsStatement.koszulHom_single_ne_id`: it differs from the plain symmetry.
-/

universe u

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] {Λ : Type u} [AddCommMonoid Λ] [DecidableEq Λ]

open GradedObject.Monoidal (ιTensorObj ιTensorObj₃' ιTensorObj₃ ιTensorObj₃_eq ιTensorObj₃'_eq
  ιTensorObj₃'_associator_hom_assoc ι_tensorHom ι_tensorHom_assoc ι_tensorObjDesc tensorObjDesc
  tensorObj_ext tensorObj₃'_ext)

/-- A sign can be taken out of a tensor product on the left. -/
theorem units_smul_whiskerRight (s : ℤˣ) {X Y : ModuleCat.{u} k} (f : X ⟶ Y)
    (Z : ModuleCat.{u} k) : (s • f) ▷ Z = s • f ▷ Z := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [Units.neg_smul, Units.neg_smul, one_smul, one_smul]
    exact (tensorRight Z).map_neg

/-- A sign can be taken out of a tensor product on the right. -/
theorem whiskerLeft_units_smul (s : ℤˣ) {X Y : ModuleCat.{u} k} (f : X ⟶ Y)
    (Z : ModuleCat.{u} k) : Z ◁ (s • f) = s • Z ◁ f := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [Units.neg_smul, Units.neg_smul, one_smul, one_smul]
    exact (tensorLeft Z).map_neg

/-- The exchange of the factors of a tensor product with the Koszul sign of the degree `p`: it
sends `v ⊗ w` to `(-1) ^ (p i * p j) • w ⊗ v` for `v` of degree `i` and `w` of degree `j`. -/
def koszulHom (p : Λ →+ ℤ) (X Y : GradedObject Λ (ModuleCat.{u} k)) : X ⊗ Y ⟶ Y ⊗ X := fun l =>
  tensorObjDesc fun i j h => (p i * p j).negOnePow •
    ((β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i l ((add_comm j i).trans h))

/-- The value on the product of two parts. -/
theorem ι_koszulHom (p : Λ →+ ℤ) (X Y : GradedObject Λ (ModuleCat.{u} k)) {i j l : Λ}
    (h : i + j = l) : ιTensorObj X Y i j l h ≫ koszulHom p X Y l =
      (p i * p j).negOnePow •
        ((β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i l ((add_comm j i).trans h)) :=
  ι_tensorObjDesc _ _ _ _

/-- The value on the product of two parts, followed by a map. -/
theorem ι_koszulHom_assoc (p : Λ →+ ℤ) (X Y : GradedObject Λ (ModuleCat.{u} k)) {i j l : Λ}
    (h : i + j = l) {A : ModuleCat.{u} k} (f : (Y ⊗ X) l ⟶ A) :
    ιTensorObj X Y i j l h ≫ koszulHom p X Y l ≫ f = (p i * p j).negOnePow •
      ((β_ (X i) (Y j)).hom ≫ ιTensorObj Y X j i l ((add_comm j i).trans h) ≫ f) := by
  rw [← Category.assoc, ι_koszulHom, Linear.units_smul_comp, Category.assoc]

/-- Without signs this is the plain symmetry. -/
theorem koszulHom_zero (X Y : GradedObject Λ (ModuleCat.{u} k)) :
    koszulHom 0 X Y = (β_ X Y).hom := by
  refine GradedObject.hom_ext _ _ fun l => tensorObj_ext _ _ fun i j h => ?_
  rw [ι_koszulHom, AddMonoidHom.zero_apply, zero_mul, Int.negOnePow_zero, one_smul]
  exact (ι_tensorObjDesc (X₁ := X) (X₂ := Y) (fun i j h => (β_ (X i) (Y j)).hom ≫
    ιTensorObj Y X j i l ((add_comm j i).trans h)) i j h).symm

/-- Exchanging twice is the identity. -/
theorem koszulHom_koszulHom (p : Λ →+ ℤ) (X Y : GradedObject Λ (ModuleCat.{u} k)) :
    koszulHom p X Y ≫ koszulHom p Y X = 𝟙 _ := by
  refine GradedObject.hom_ext _ _ fun l => tensorObj_ext _ _ fun i j h => ?_
  change ιTensorObj X Y i j l h ≫ koszulHom p X Y l ≫ koszulHom p Y X l = _ ≫ 𝟙 _
  rw [ι_koszulHom_assoc, ι_koszulHom, Linear.comp_units_smul, smul_smul, mul_comm (p j),
    Int.units_mul_self, one_smul, SymmetricCategory.symmetry_assoc, Category.comp_id]

/-- The exchange is natural in both factors. -/
theorem koszulHom_natural (p : Λ →+ ℤ) {X Y Z W : GradedObject Λ (ModuleCat.{u} k)}
    (f : X ⟶ Z) (g : Y ⟶ W) :
    (f ⊗ₘ g) ≫ koszulHom p Z W = koszulHom p X Y ≫ (g ⊗ₘ f) := by
  refine GradedObject.hom_ext _ _ fun l => tensorObj_ext _ _ fun i j h => ?_
  change ιTensorObj X Y i j l h ≫ GradedObject.Monoidal.tensorHom f g l ≫ koszulHom p Z W l =
    ιTensorObj X Y i j l h ≫ koszulHom p X Y l ≫ GradedObject.Monoidal.tensorHom g f l
  rw [ι_tensorHom_assoc, ι_koszulHom, ι_koszulHom_assoc, ι_tensorHom, Linear.comp_units_smul,
    BraidedCategory.braiding_naturality_assoc]

/-- The exchange of the first two of three factors, on a product of parts. -/
theorem ι_koszulHom_whiskerRight (p : Λ →+ ℤ) (X Y Z : GradedObject Λ (ModuleCat.{u} k))
    {i j m l : Λ} (h : i + j + m = l) :
    ιTensorObj₃' X Y Z i j m l h ≫ (koszulHom p X Y ▷ Z) l = (p i * p j).negOnePow •
      ((β_ (X i) (Y j)).hom ▷ Z m ≫ ιTensorObj₃' Y X Z j i m l (by rw [← h, add_comm j])) := by
  change _ ≫ GradedObject.Monoidal.tensorHom (koszulHom p X Y) (𝟙 Z) l = _
  rw [ιTensorObj₃'_eq X Y Z i j m l h _ rfl, Category.assoc, ι_tensorHom,
    ιTensorObj₃'_eq Y X Z j i m l _ (i + j) (add_comm j i)]
  refine Eq.trans ?_ ((congrArg (fun f => f ▷ Z m ≫ ιTensorObj (Y ⊗ X) Z (i + j) m l h)
    (ι_koszulHom p X Y (i := i) (j := j) rfl)).trans ?_)
  · rw [comp_whiskerRight, Category.assoc]
    congr 2
  · rw [units_smul_whiskerRight, Linear.units_smul_comp, comp_whiskerRight, Category.assoc]
    rfl

/-- The exchange of the last two of three factors, on a product of parts. -/
theorem ι_whiskerLeft_koszulHom (p : Λ →+ ℤ) (X Y Z : GradedObject Λ (ModuleCat.{u} k))
    {i j m l : Λ} (h : j + i + m = l) :
    ιTensorObj₃ Y X Z j i m l h ≫ (Y ◁ koszulHom p X Z) l = (p i * p m).negOnePow •
      (Y j ◁ (β_ (X i) (Z m)).hom ≫ ιTensorObj₃ Y Z X j m i l (by rw [← h, add_right_comm])) := by
  change _ ≫ GradedObject.Monoidal.tensorHom (𝟙 Y) (koszulHom p X Z) l = _
  rw [ιTensorObj₃_eq Y X Z j i m l h _ rfl, Category.assoc, ι_tensorHom,
    ιTensorObj₃_eq Y Z X j m i l _ (i + m) (add_comm m i)]
  refine Eq.trans ?_ ((congrArg (fun f => Y j ◁ f ≫ ιTensorObj Y (Z ⊗ X) j (i + m) l
    (by rw [← h, add_assoc])) (ι_koszulHom p X Z (i := i) (j := m) rfl)).trans ?_)
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 2
  · rw [whiskerLeft_units_smul, Linear.units_smul_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rfl

/-- One side of the hexagon on a product of parts is a sign times a map without `p`. -/
theorem ι_hexagon_left (p : Λ →+ ℤ) (X Y Z : GradedObject Λ (ModuleCat.{u} k)) {i j m l : Λ}
    (h : i + j + m = l) :
    ιTensorObj₃' X Y Z i j m l h ≫
        ((α_ X Y Z).hom ≫ koszulHom p X (Y ⊗ Z) ≫ (α_ Y Z X).hom) l =
      (p i * (p j + p m)).negOnePow • ((α_ (X i) (Y j) (Z m)).hom ≫
        X i ◁ ιTensorObj Y Z j m (j + m) rfl ≫ (β_ (X i) ((Y ⊗ Z) (j + m))).hom ≫
          ιTensorObj (Y ⊗ Z) X (j + m) i l (by rw [← h]; abel) ≫ (α_ Y Z X).hom l) := by
  change ιTensorObj₃' X Y Z i j m l h ≫ (GradedObject.Monoidal.associator X Y Z).hom l ≫
    koszulHom p X (Y ⊗ Z) l ≫ (α_ Y Z X).hom l = _
  rw [ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_eq X Y Z i j m l h (j + m) rfl,
    Category.assoc]
  refine (congrArg (fun f => (α_ (X i) (Y j) (Z m)).hom ≫ X i ◁ ιTensorObj Y Z j m (j + m) rfl ≫ f)
    (ι_koszulHom_assoc p X (Y ⊗ Z) _ _)).trans ?_
  rw [Linear.comp_units_smul, Linear.comp_units_smul, map_add]

/-- The other side of the hexagon on a product of parts is the same sign times a map without
`p`. -/
theorem ι_hexagon_right (p : Λ →+ ℤ) (X Y Z : GradedObject Λ (ModuleCat.{u} k)) {i j m l : Λ}
    (h : i + j + m = l) :
    ιTensorObj₃' X Y Z i j m l h ≫
        (koszulHom p X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ koszulHom p X Z) l =
      (p i * (p j + p m)).negOnePow • ((β_ (X i) (Y j)).hom ▷ Z m ≫ (α_ (Y j) (X i) (Z m)).hom ≫
        Y j ◁ (β_ (X i) (Z m)).hom ≫ ιTensorObj₃ Y Z X j m i l (by rw [← h]; abel)) := by
  change ιTensorObj₃' X Y Z i j m l h ≫ (koszulHom p X Y ▷ Z) l ≫
    (GradedObject.Monoidal.associator Y X Z).hom l ≫ (Y ◁ koszulHom p X Z) l = _
  rw [← Category.assoc, ι_koszulHom_whiskerRight, Linear.units_smul_comp, Category.assoc,
    ιTensorObj₃'_associator_hom_assoc, ι_whiskerLeft_koszulHom, Linear.comp_units_smul,
    Linear.comp_units_smul, smul_smul, mul_add, Int.negOnePow_add]

/-- The hexagon: moving a factor past two others is moving it past one after the other. -/
theorem koszulHom_hexagon (p : Λ →+ ℤ) (X Y Z : GradedObject Λ (ModuleCat.{u} k)) :
    (α_ X Y Z).hom ≫ koszulHom p X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      koszulHom p X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ koszulHom p X Z := by
  refine GradedObject.hom_ext _ _ fun l => tensorObj₃'_ext _ _ fun i j m h => ?_
  have h0 := BraidedCategory.hexagon_forward X Y Z
  rw [← koszulHom_zero, ← koszulHom_zero, ← koszulHom_zero] at h0
  have h1 := congrArg (fun f => ιTensorObj₃' X Y Z i j m l h ≫ f l) h0
  rw [ι_hexagon_left, ι_hexagon_right] at h1
  simp only [AddMonoidHom.zero_apply, zero_mul, Int.negOnePow_zero, one_smul] at h1
  rw [ι_hexagon_left, ι_hexagon_right, h1]

/-- The exchange of two factors with its sign, as an isomorphism. -/
def koszulIso (p : Λ →+ ℤ) (X Y : GradedObject Λ (ModuleCat.{u} k)) : X ⊗ Y ≅ Y ⊗ X where
  hom := koszulHom p X Y
  inv := koszulHom p Y X
  hom_inv_id := koszulHom_koszulHom p X Y
  inv_hom_id := koszulHom_koszulHom p Y X

/-- The Koszul symmetry of graded vector spaces for the degree `p`. -/
@[instance_reducible]
def koszulSymmetry (p : Λ →+ ℤ) : SymmetricCategory (GradedObject Λ (ModuleCat.{u} k)) where
  braiding := koszulIso p
  braiding_naturality_right X _ _ f := by
    rw [← id_tensorHom, ← tensorHom_id]
    exact koszulHom_natural p (𝟙 X) f
  braiding_naturality_left f X := by
    rw [← id_tensorHom, ← tensorHom_id]
    exact koszulHom_natural p f (𝟙 X)
  hexagon_forward := koszulHom_hexagon p
  hexagon_reverse X Y Z := by
    have h : α_ Z X Y ≪≫ koszulIso p Z (X ⊗ Y) ≪≫ α_ X Y Z =
        whiskerRightIso (koszulIso p Z X) Y ≪≫ α_ X Z Y ≪≫ whiskerLeftIso X (koszulIso p Z Y) :=
      Iso.ext (koszulHom_hexagon p Z X Y)
    have h' := congrArg Iso.inv h
    simp only [Iso.trans_inv, Category.assoc] at h'
    exact h'
  symmetry := koszulHom_koszulHom p

/-- Exchanging two copies of a line of odd degree is minus the identity, so that the Koszul symmetry
differs from the plain one. -/
theorem koszulHom_single_ne_id (h2 : (2 : k) ≠ 0) (p : Λ →+ ℤ) {l : Λ} (hl : Odd (p l)) :
    koszulHom p ((GradedObject.single l).obj (𝟙_ (ModuleCat.{u} k)))
      ((GradedObject.single l).obj (𝟙_ (ModuleCat.{u} k))) ≠ 𝟙 _ := by
  intro h
  let X : GradedObject Λ (ModuleCat.{u} k) := (GradedObject.single l).obj (𝟙_ (ModuleCat.{u} k))
  let e : X l ≅ 𝟙_ (ModuleCat.{u} k) := GradedObject.singleObjApplyIso l (𝟙_ (ModuleCat.{u} k))
  let i : X l ⊗ X l ⟶ (X ⊗ X) (l + l) := ιTensorObj X X l l (l + l) rfl
  let r : (X ⊗ X) (l + l) ⟶ X l ⊗ X l := tensorObjDesc fun a b _ =>
    if h : a = l ∧ b = l then eqToHom (by rw [h.1, h.2]) else 0
  have hr : i ≫ r = 𝟙 _ := by simp [i, r]
  have hβ : (β_ (X l) (X l)).hom = 𝟙 _ := by
    rw [← cancel_mono (e.hom ⊗ₘ e.hom), ← BraidedCategory.braiding_naturality,
      braiding_tensorUnit_left, MonoidalCategory.unitors_equal, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  have h1 : i ≫ koszulHom p X X (l + l) = i ≫ 𝟙 _ := congrArg (fun f => i ≫ f (l + l)) h
  rw [ι_koszulHom, Int.negOnePow_odd _ (hl.mul hl), hβ, Category.id_comp, Category.comp_id] at h1
  have h3 : -𝟙 (X l ⊗ X l) = 𝟙 _ := by
    rw [← hr, ← Preadditive.neg_comp]
    refine congrArg (· ≫ r) (Eq.trans ?_ h1)
    rw [Units.neg_smul, one_smul]
  have h4 (x : ↥(X l ⊗ X l)) : x = 0 := by
    have hx : -x = x := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h3) x
    have hx' : (2 : k) • x = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero, hx]
    exact (smul_eq_zero.1 hx').resolve_left h2
  have h5 : IsZero (𝟙_ (ModuleCat.{u} k)) := (ModuleCat.isZero_iff_subsingleton.2
    ⟨fun x y => (h4 x).trans (h4 y).symm⟩).of_iso ((λ_ _).symm ≪≫ (e ⊗ᵢ e).symm)
  exact one_ne_zero (α := k) ((ModuleCat.subsingleton_of_isZero h5).elim _ _)

end LanglandsStatement
