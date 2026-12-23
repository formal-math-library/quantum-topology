/-
The maps on split Grothendieck groups that a 2-functor gives.
-/
import Canon.Lemmas.FurtherTheory.Foamation.IdempotentExtension
import Canon.Lemmas.FoamCategories.Foamation.WebClasses

/-!
# Maps on split Grothendieck groups

An additive 2-functor between 2-categories of formal sums of shifted 1-morphisms gives additive
maps on the split Grothendieck groups of the categories of 1-morphisms. They respect composition
and identities, and are linear over `ℤ[q, q⁻¹]` if the 2-functor keeps the shifts of identities.

* `FurtherTheory.Foamation.karoubiClass`: the class of a 1-morphism of the idempotent completion.
* `FurtherTheory.Foamation.classMap`: the map on classes.
* `FurtherTheory.Foamation.classMap_comp`, `FurtherTheory.Foamation.classMap_smul`: it respects
  composition and the scalars.
-/

universe w v u w' v' u'

open CategoryTheory CategoryTheory.Bicategory KTheory FoamCat Idempotents
open LocalIdempotentCompletion (of)

noncomputable section

namespace FurtherTheory.Foamation

attribute [local instance] Shifted.formalSumsHomShift

section Shift

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b c : FormalSums (Shifted B)}

/-- The class of a shift of the identity. -/
theorem sumClass_id_shift (a : FormalSums (Shifted B)) (t : ℤ) :
    sumClass ((𝟙 a : a ⟶ a)⟦t⟧) = (LaurentPolynomial.T t : LaurentPolynomial ℤ) • 𝟙 _ := by
  have h : ((𝟙 a : a ⟶ a)⟦t⟧) = Shifted.oneSum (Shifted.Hom.mk (𝟙 a.as.as) t) :=
    congrArg (Mat_.mk PUnit) (funext fun _ => Prod.ext rfl (zero_add t))
  rw [h, sumClass_oneSum_shift]
  rfl

/-- The class of a 1-morphism of the idempotent completion. -/
def karoubiClass (P : of a ⟶ of b) : SumClasses a b :=
  SplitK0.of (C := Karoubi (Mat_ (a.as ⟶ b.as))) P

/-- Classes compose as 1-morphisms of the idempotent completion. -/
theorem karoubiClass_comp (P : of a ⟶ of b) (Q : of b ⟶ of c) :
    karoubiClass (P ≫ Q) = karoubiClass P ≫ karoubiClass Q := by
  refine Eq.trans ?_ (SplitGrothendieck.of_comp_of (B := Shifted B) _ _).symm
  refine congrArg SplitK0.of (Karoubi.ext rfl ?_)
  refine (Category.comp_id _).trans ((Category.id_comp _).trans ?_).symm
  show matCompMap P.p Q.p = matCompMap P.p (𝟙 Q.X) ≫ matCompMap (𝟙 P.X) Q.p
  rw [← matCompMap_comp, Category.id_comp, Category.comp_id]

end Shift

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {C : Type u'} [Bicategory.{w', v'} C] [∀ a b : C, Preadditive (a ⟶ b)] [Grading C]
  (Φ : Pseudofunctor (FormalSums (Shifted B)) (FormalSums (Shifted C)))

/-- The functor that a 2-functor gives between the idempotent completions is additive. -/
theorem functorExtension_additive (hadd : ∀ a b, (Φ.mapFunctor a b).Additive)
    (a b : FormalSums (Shifted B)) :
    ((functorExtension₂ (a ⟶ b) (Φ.obj a ⟶ Φ.obj b)).obj (Φ.mapFunctor a b)).Additive :=
  ⟨Karoubi.Hom.ext (hadd a b).map_add⟩

/-- The map on classes that a 2-functor gives. -/
def classMap (hadd : ∀ a b, (Φ.mapFunctor a b).Additive) (a b : FormalSums (Shifted B)) :
    SumClasses a b →+ SumClasses (Φ.obj a) (Φ.obj b) :=
  have := functorExtension_additive Φ hadd a b
  SplitK0.map (C := Karoubi (a ⟶ b)) (D := Karoubi (Φ.obj a ⟶ Φ.obj b))
    ((functorExtension₂ (a ⟶ b) (Φ.obj a ⟶ Φ.obj b)).obj (Φ.mapFunctor a b))

variable {Φ} (hadd : ∀ a b, (Φ.mapFunctor a b).Additive) {a b c : FormalSums (Shifted B)}

/-- The class of `(f, e)` goes to the class of its image `(Φ f, Φ e)`. -/
theorem classMap_karoubiClass (P : of a ⟶ of b) :
    classMap Φ hadd a b (karoubiClass P) = karoubiClass ((completed Φ).map P) := by
  have := functorExtension_additive Φ hadd a b
  refine (SplitK0.map_of _ _).trans (SplitK0.of_iso (C := Karoubi (Φ.obj a ⟶ Φ.obj b)) ?_)
  exact (completedIso Φ (of a) (of b)).symm.app P

/-- Isomorphic 1-morphisms have one class. -/
theorem karoubiClass_congr {P Q : of a ⟶ of b} (e : P ≅ Q) : karoubiClass P = karoubiClass Q :=
  SplitK0.of_iso (C := Karoubi (Mat_ (a.as ⟶ b.as))) e

/-- The map on classes respects composition of 1-morphisms. -/
theorem classMap_karoubiClass_comp (P : of a ⟶ of b) (Q : of b ⟶ of c) :
    classMap Φ hadd a c (karoubiClass P ≫ karoubiClass Q) =
      classMap Φ hadd a b (karoubiClass P) ≫ classMap Φ hadd b c (karoubiClass Q) := by
  rw [← karoubiClass_comp, classMap_karoubiClass, classMap_karoubiClass, classMap_karoubiClass]
  exact (karoubiClass_congr ((completed Φ).mapComp P Q)).trans (karoubiClass_comp _ _)

/-- The map on classes respects composition. -/
theorem classMap_comp (x : SumClasses a b) (y : SumClasses b c) :
    classMap Φ hadd a c (x ≫ y) = classMap Φ hadd a b x ≫ classMap Φ hadd b c y := by
  have h : (Preadditive.compHom (P := (SplitGrothendieck.mk a.as : SplitGrothendieck (Shifted B)))
        (Q := SplitGrothendieck.mk b.as) (R := SplitGrothendieck.mk c.as)).compr₂
          (classMap Φ hadd a c) =
      (Preadditive.compHom.comp (classMap Φ hadd a b)).compl₂ (classMap Φ hadd b c) :=
    SplitK0.hom_ext fun P => SplitK0.hom_ext fun Q => classMap_karoubiClass_comp hadd P Q
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

/-- The class of a sum goes to the class of its image. -/
theorem classMap_sumClass (F : a ⟶ b) : classMap Φ hadd a b (sumClass F) = sumClass (Φ.map F) :=
  (classMap_karoubiClass hadd _).trans (karoubiClass_congr ((completedRestrictIso a b).app F))

/-- The map on classes respects identities. -/
theorem classMap_id (a : FormalSums (Shifted B)) : classMap Φ hadd a a (𝟙 _) = 𝟙 _ :=
  (classMap_sumClass hadd (𝟙 a)).trans (sumClass_congr (Φ.mapId a))

/-- If the 2-functor keeps the shifts of identities, the map on classes is linear over
`ℤ[q, q⁻¹]`. -/
theorem classMap_smul (h : ∀ (a : FormalSums (Shifted B)) (t : ℤ),
      Nonempty (Φ.map ((𝟙 a : a ⟶ a)⟦t⟧) ≅ (𝟙 (Φ.obj a) : Φ.obj a ⟶ Φ.obj a)⟦t⟧))
    (P : LaurentPolynomial ℤ) (x : SumClasses a b) :
    classMap Φ hadd a b (P • x) = P • classMap Φ hadd a b x := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ => rw [add_smul, map_add, hP, hQ, add_smul]
  | C_mul_T t z =>
    have ht : classMap Φ hadd a b ((LaurentPolynomial.T t : LaurentPolynomial ℤ) • x) =
        (LaurentPolynomial.T t : LaurentPolynomial ℤ) • classMap Φ hadd a b x := by
      obtain ⟨e⟩ := h a t
      have e₁ : classMap Φ hadd a a ((LaurentPolynomial.T t : LaurentPolynomial ℤ) • 𝟙 _) =
          (LaurentPolynomial.T t : LaurentPolynomial ℤ) • 𝟙 _ := by
        rw [← sumClass_id_shift, classMap_sumClass, sumClass_congr e, sumClass_id_shift]
      have e₂ := classMap_comp hadd ((LaurentPolynomial.T t : LaurentPolynomial ℤ) • 𝟙 _) x
      rwa [e₁, Linear.smul_comp, Linear.smul_comp, Category.id_comp, Category.id_comp] at e₂
    rw [show LaurentPolynomial.C z = (z : LaurentPolynomial ℤ) from eq_intCast _ z, mul_smul,
      mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul, ht]

end FurtherTheory.Foamation
