/-
Monoidal bicategories of strict tensor products are Gray monoids.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.Lemmas.ComplementaryLemmas.UnbiasedPoint.Identities
import Canon.Lemmas.FurtherNotions.GrayMonoidal.GrayHomomorphism

/-!
# Gray monoids from strict tensor products

A cubical tensor product on a strict 2-category that is associative and unital up to equality makes
a Gray monoid.  In particular the endomorphisms of an object of a linear Gray category form one.

## Main results

* `CategoryTheory.Bicategory.StrictTensor.isGrayMonoid`
* `HigherFusion.LinearGrayCat.isGrayMonoid_monoidalBicategory`
-/

universe w v u

open CategoryTheory Bicategory
open ComplementaryLemmas.UnbiasedPoint (IsId₁ IsId₂)
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- A square of equalities is an identity. -/
instance isId₂_equalityCell {a b a' b' : B} {f : a ⟶ b} {g : a' ⟶ b'} (φ : a = a') (ψ : b = b')
    (h : HEq f g) : IsId₂ (equalityCell φ ψ h).hom := by
  subst φ ψ
  obtain rfl := eq_of_heq h
  change IsId₂ (ρ_ f ≪≫ eqToIso _ ≪≫ (λ_ f).symm).hom
  infer_instance

omit [Bicategory.Strict B] in
/-- An isomorphism that is an identity. -/
private theorem exists_eq_eqToIso {a b : B} {f g : a ⟶ b} (e : f ≅ g) (h : IsId₂ e.hom) :
    ∃ p, e = eqToIso p := by
  obtain ⟨p, hp⟩ := h.out
  exact ⟨p, Iso.ext hp⟩

namespace StrictTensor

variable (S : StrictTensor B)

/-- A marking whose comparison is an identity. -/
class IsStrictMarked {a b : B} (f : a ⟶ b) [m : S.companions.toCompanions.Marked f] : Prop where
  /-- The comparison is an identity. -/
  out : IsId₂ m.iso.hom

instance {a b : B} (φ : S.companions.Tight a b) : S.IsStrictMarked (S.companions.companion φ) :=
  ⟨inferInstanceAs (IsId₂ (𝟙 _))⟩

instance (a : B) : S.IsStrictMarked (𝟙 a) :=
  ⟨inferInstanceAs (IsId₂ (𝟙 (𝟙 a)))⟩

instance {a b c : B} (f : a ⟶ b) (g : b ⟶ c) [mf : S.companions.toCompanions.Marked f]
    [mg : S.companions.toCompanions.Marked g] [hf : S.IsStrictMarked f] [hg : S.IsStrictMarked g] :
    S.IsStrictMarked (f ≫ g) := by
  have h1 := hf.out
  have h2 := hg.out
  have h3 {a b c : B} (φ : a = b) (ψ : b = c) : IsId₂ (eqToHomTransIso φ ψ).hom := by
    subst φ ψ
    exact inferInstanceAs (IsId₂ (λ_ (𝟙 a)).symm.hom)
  exact ⟨⟨exists_comp_eqToHom (exists_whiskerRight_eqToHom g h1.out) (exists_comp_eqToHom
    (exists_whiskerLeft_eqToHom _ h2.out) (exists_inv_eqToHom (h3 _ _).out))⟩⟩

omit [Bicategory.Strict B] in
/-- Canonical 2-cells between strict markings are identities. -/
theorem isId₂_of_isCanonical {a b : B} {f g : a ⟶ b} [mf : S.companions.toCompanions.Marked f]
    [mg : S.companions.toCompanions.Marked g] [hf : S.IsStrictMarked f] [hg : S.IsStrictMarked g]
    (η : f ⟶ g) [h : S.companions.toCompanions.IsCanonical η] : IsId₂ η := by
  have h1 := hf.out
  have h2 := hg.out
  obtain ⟨e, he⟩ := h.out
  refine IsId₂.of_comp η mg.iso.hom ?_
  rw [he]
  infer_instance

/-- The comparison of inverse equalities with the identity is an identity. -/
theorem isId₂_cancelIso {a b : B} {φ : S.companions.Tight a b} {ψ : S.companions.Tight b a}
    (h : S.companions.trans φ ψ = S.companions.refl a) :
    IsId₂ (S.companions.toCompanions.cancelIso h).hom :=
  S.isId₂_of_isCanonical _

instance (X Y Z : B) :
    S.IsStrictMarked (S.monoidalCompanions.tensorAssociator.assocApp X Y Z) :=
  ⟨inferInstanceAs (IsId₂ (𝟙 _))⟩

instance (X : B) : S.IsStrictMarked (S.monoidalCompanions.tensorUnit.lApp X) :=
  ⟨inferInstanceAs (IsId₂ (𝟙 _))⟩

instance (X : B) : S.IsStrictMarked (S.monoidalCompanions.tensorUnit.rApp X) :=
  ⟨inferInstanceAs (IsId₂ (𝟙 _))⟩

variable [hS : Fact S.tensor.IsCubical]

/-- A cubical tensor product of strict markings is one. -/
instance {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') [mf : S.companions.toCompanions.Marked f]
    [mg : S.companions.toCompanions.Marked g] [hf : S.IsStrictMarked f] [hg : S.IsStrictMarked g] :
    S.IsStrictMarked (S.monoidalCompanions.tensorAssociator.tensorHom f g) := by
  have h1 {a a' b b' : B} (φ : a = a') (ψ : b = b') :
      ∃ p, (equalityTensorIso S.tensor φ ψ).hom = eqToHom p := by
    subst φ ψ
    obtain ⟨e, he⟩ := hS.out.1 (a, b)
    exact ⟨e, congrArg Iso.hom he⟩
  exact ⟨⟨exists_comp_eqToHom (exists_map₂_eqToHom S.tensor
    (exists_prod_eqToHom hf.out.out hg.out.out)) (h1 mf.tight.down mg.tight.down)⟩⟩

/-- The tensor product makes a Gray monoid. -/
theorem isGrayMonoid : IsGrayMonoid S.monoidalBicategory.toTensorAssociator
    S.monoidalBicategory.pentagonator S.monoidalBicategory.twoUnitors where
  tensorObj_assoc A B₁ C := congrArg (fun F => F.obj ((A, B₁), C)) S.assoc
  tensorObj_unit_left A := congrArg (fun F => F.obj A) S.unit_tensor
  tensorObj_unit_right A := congrArg (fun F => F.obj A) S.tensor_unit
  assocApp _ _ _ := rfl
  assocInvApp _ _ _ := rfl
  assocNat _ _ _ := exists_eq_eqToIso _ (isId₂_equalityCell _ _ _)
  assocInvNat _ _ _ := exists_eq_eqToIso _ (isId₂_equalityCell _ _ _)
  assocUnit A B₁ C := exists_inv_eqToHom
    (S.isId₂_cancelIso (S.monoidalCompanions.assoc.hom_inv_app ((A, B₁), C))).out
  assocCounit A B₁ C :=
    (S.isId₂_cancelIso (S.monoidalCompanions.assoc.inv_hom_app ((A, B₁), C))).out
  lApp _ := rfl
  rApp _ := rfl
  lInvApp _ := rfl
  rInvApp _ := rfl
  lNat _ := exists_eq_eqToIso _ (isId₂_equalityCell _ _ _)
  rNat _ := exists_eq_eqToIso _ (isId₂_equalityCell _ _ _)
  lUnit A :=
    exists_inv_eqToHom (S.isId₂_cancelIso (S.monoidalCompanions.left.hom_inv_app A)).out
  lCounit A := (S.isId₂_cancelIso (S.monoidalCompanions.left.inv_hom_app A)).out
  rUnit A :=
    exists_inv_eqToHom (S.isId₂_cancelIso (S.monoidalCompanions.right.hom_inv_app A)).out
  rCounit A := (S.isId₂_cancelIso (S.monoidalCompanions.right.inv_hom_app A)).out
  pentagonator A B₁ C D := exists_eq_eqToIso _
    (S.isId₂_of_isCanonical (S.monoidalCompanions.pentagonIso A B₁ C D).hom)
  leftApp A B₁ := exists_eq_eqToIso _
    (S.isId₂_of_isCanonical (S.monoidalCompanions.leftTriangleIso A B₁).hom)
  middleApp A B₁ := exists_eq_eqToIso _
    (S.isId₂_of_isCanonical (S.monoidalCompanions.middleTriangleIso A B₁).hom)
  rightApp A B₁ := exists_eq_eqToIso _
    (S.isId₂_of_isCanonical (S.monoidalCompanions.rightTriangleIso A B₁).hom)
  isCubical := hS.out

end StrictTensor

end CategoryTheory.Bicategory

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {ι : Type} (C : LinearGrayCat.{w, u} k ι) (i : ι)

/-- **The monoidal 2-category of endomorphisms of an object of a linear Gray category is a Gray
monoid.** -/
theorem isGrayMonoid_monoidalBicategory : IsGrayMonoid
    (C.monoidalBicategory i).toTensorAssociator (C.monoidalBicategory i).pentagonator
      (C.monoidalBicategory i).twoUnitors :=
  haveI : Fact (C.strictTensor i).tensor.IsCubical := ⟨C.grayData.comp_isCubical i i i⟩
  (C.strictTensor i).isGrayMonoid

end HigherFusion.LinearGrayCat
