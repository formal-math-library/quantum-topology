/-
A translation of the regular boundary beside a free factor.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.FreeTranslation
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularTranslations
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeExternal
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeZigzag
import Canon.Lemmas.FusionFieldTheory.Dualizable.Reading
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.Dual.CompositeExistence
import Canon.Lemmas.TensorCat.ExternalProductTransport

/-!
# Translations beside a free factor

Let `K` be a bimodule category from `A` to `E`, free on the right on `n` with `a ⊙ n ≅ n ⊙ τ a`.
The composite of the regular boundary of `A` and `K` is the regular boundary of `E`, and the
translation by `a` beside `K` becomes the translation by `τ a`. An external product of a regular
boundary with a regular bimodule category is such a `K`, so each factor of a product of regular
boundaries is moved by translations of the product.

* `FusionFieldTheory.Boundary.exists_translationIso`: the comparison in a reading.
* `FusionFieldTheory.Boundary.exists_generator_fst`,
  `FusionFieldTheory.Boundary.exists_generator_snd`: the two external products.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat
open scoped MonoidalLeftAction MonoidalRightAction Bicategory

universe w w₁ v₁ u₁

namespace FusionFieldTheory.Boundary

variable {k : Type w} [Field k] {A E : FinTensorCat.{w, w, w + 1} k}

/-- A functor out of the regular boundary is the action on the image of the unit. -/
theorem nonempty_toFunctor_iso_actionLeft {N : FinBimodCat k (FinTensorCat.vect k) E}
    (f : vectRegular E ⟶ N) {q : N.carrier} (i : f.toFunctor.obj (𝟙_ E.carrier) ≅ q) :
    Nonempty (f.toFunctor ≅ MonoidalRightAction.actionLeft E.carrier q) := by
  let F : E.carrier ⥤ N.carrier := f.toFunctor
  let _ : F.RightLinear E.carrier := f.rightLinear
  exact ⟨Functor.isoWhiskerRight (leftUnitorNatIso E.carrier).symm F ≪≫
    (NatIso.ofComponents (fun x => (Functor.RightLinear.μᵣIso F (𝟙_ E.carrier) x).symm)
      (fun {x y} g => Functor.OplaxRightLinear.δᵣ_naturality_right F (𝟙_ E.carrier) g) :
      tensorLeft (𝟙_ E.carrier) ⋙ F ≅
        MonoidalRightAction.actionLeft E.carrier (F.obj (𝟙_ E.carrier))) ≪≫
    (MonoidalRightAction.curriedAction E.carrier N.carrier).flip.mapIso i⟩

/-- A composite with the regular boundary of `A` of a bimodule category free on the right is the
regular boundary of `E`, translations going to translations. -/
theorem exists_equivalence_translation {K : FinBimodCat k A E}
    {Q : FinBimodCat k (FinTensorCat.vect k) E} (c : Composite (vectRegular A) K Q)
    (n : K.carrier) [(MonoidalRightAction.actionLeft E.carrier n).IsEquivalence]
    (τ : A.carrier → E.carrier) (hn : ∀ a, Nonempty (a ⊙ₗ n ≅ n ⊙ᵣ τ a)) :
    ∃ ψ : Bicategory.Equivalence (vectRegular E) Q,
      ∀ {f : vectRegular A ⟶ vectRegular A} {H : Q ⟶ Q}, c.IsInduced c f (𝟙 K) H →
        ∀ a, Nonempty (f.toFunctor.obj (𝟙_ A.carrier) ≅ a) →
          Nonempty (H.toFunctor.obj (ψ.hom.toFunctor.obj (𝟙_ E.carrier)) ≅
            ψ.hom.toFunctor.obj (𝟙_ E.carrier) ⊙ᵣ τ a) := by
  have : (MonoidalRightAction.actionLeft A.carrier
      (show (vectRegular A).carrier from 𝟙_ A.carrier)).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (leftUnitorNatIso A.carrier).symm
      (Functor.isEquivalence_refl (C := A.carrier))
  let F := c.functor.functor.obj (show (vectRegular A).carrier from 𝟙_ A.carrier)
  have : F.IsEquivalence := Dualizable.isEquivalence_obj_of_free c.isRelativeDeligneProduct
    K.isFiniteAbelian.abelian (vectRegular A).rightAction_bilinear K.leftAction_bilinear _
  have hq : (MonoidalRightAction.actionLeft E.carrier (F.obj n)).IsEquivalence :=
    Functor.isEquivalence_of_iso (Dualizable.actionLeftImageIso F n).symm
  obtain ⟨g, ⟨i⟩⟩ := exists_obj_unit (N := Q) (F.obj n)
  obtain ⟨j⟩ := nonempty_toFunctor_iso_actionLeft g i
  obtain ⟨g', ⟨η⟩, ⟨ε⟩⟩ :=
    exists_inverse_of_isEquivalence g (@Functor.isEquivalence_of_iso _ _ _ _ _ _ j.symm hq)
  refine ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε, fun {f H} h a ha => ?_⟩
  obtain ⟨ea⟩ := ha
  obtain ⟨i₁⟩ := nonempty_induced_pure_unit_iso c c h n ea
  obtain ⟨i₂⟩ := hn a
  let a' : A.carrier := a
  let i₃ : F.obj (a' ⊙ₗ n) ≅ F.obj n ⊙ᵣ τ a :=
    F.mapIso i₂ ≪≫ (Functor.RightLinear.μᵣIso F n (τ a)).symm
  exact ⟨H.toFunctor.mapIso i ≪≫ i₁ ≪≫ i₃ ≪≫
    ((MonoidalRightAction.curriedAction E.carrier Q.carrier).obj (τ a)).mapIso i.symm⟩

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : Dualizable.TCReading k B)

/-- In a reading, the regular boundary of `A` followed by a bimodule category free on the right is
the regular boundary of `E`, the translation by `a` going to the translation by `τ a`. -/
theorem exists_translationIso (K : FinBimodCat k A E) (n : K.carrier)
    [(MonoidalRightAction.actionLeft E.carrier n).IsEquivalence]
    (τ : A.carrier → E.carrier) (hn : ∀ a, Nonempty (a ⊙ₗ n ≅ n ⊙ᵣ τ a)) :
    ∃ j : R.one (vectRegular A) ≫ R.one K ≅ R.one (vectRegular E),
      ∀ (f : vectRegular A ⟶ vectRegular A) (a : A.carrier),
        Nonempty (f.toFunctor.obj (𝟙_ A.carrier) ≅ a) →
          ∃ h : vectRegular E ⟶ vectRegular E,
            R.two f ▷ R.one K ≫ j.hom = j.hom ≫ R.two h ∧
              Nonempty (h.toFunctor.obj (𝟙_ E.carrier) ≅ τ a) := by
  obtain ⟨Q, ⟨c⟩⟩ := exists_composite (vectRegular A) K
  obtain ⟨ψ, hψ⟩ := exists_equivalence_translation c n τ hn
  have e₁ : R.two ψ.inv ≫ R.two ψ.hom = 𝟙 _ := by
    rw [← R.two_comp, ← R.two_id, R.two_eq_iff.2 ⟨ψ.counit⟩]
  have e₂ : R.two ψ.hom ≫ R.two ψ.inv = 𝟙 _ := by
    rw [← R.two_comp, ← R.two_id, R.two_eq_iff.2 ⟨ψ.unit.symm⟩]
  let ji : R.one Q ≅ R.one (vectRegular E) := ⟨R.two ψ.inv, R.two ψ.hom, e₁, e₂⟩
  refine ⟨R.comp c ≪≫ ji, fun f a ha => ?_⟩
  obtain ⟨H, hH⟩ := Dualizable.exists_isInduced c c f (𝟙 K)
  refine ⟨ψ.hom ≫ H ≫ ψ.inv, ?_, ?_⟩
  · have hn' := R.comp_natural hH
    rw [R.two_id, Bicategory.whiskerLeft_id, Category.comp_id] at hn'
    simp only [Iso.trans_hom, Category.assoc, ji]
    rw [R.two_comp, R.two_comp, reassoc_of% hn', reassoc_of% e₁]
  · obtain ⟨i⟩ := hψ hH a ha
    let P' : Q.carrier ⥤ E.carrier := ψ.inv.toFunctor
    let _ : P'.RightLinear E.carrier := ψ.inv.rightLinear
    let x : E.carrier := P'.obj (ψ.hom.toFunctor.obj (𝟙_ E.carrier))
    let u : x ≅ 𝟙_ E.carrier :=
      { hom := ψ.unit.inv.1.app (𝟙_ E.carrier)
        inv := ψ.unit.hom.1.app (𝟙_ E.carrier)
        hom_inv_id := congrArg (fun a => a.1.app (𝟙_ E.carrier)) ψ.unit.inv_hom_id
        inv_hom_id := congrArg (fun a => a.1.app (𝟙_ E.carrier)) ψ.unit.hom_inv_id }
    exact ⟨P'.mapIso i ≪≫ (Functor.RightLinear.μᵣIso P' _ (τ a)).symm ≪≫
      whiskerRightIso u (τ a) ≪≫ MonoidalCategory.leftUnitor (τ a)⟩

variable {C D : FinTensorCat.{w, w, w + 1} k} (P : FinTensorCat.Product D C E)

/-- An external product of the regular boundary of `D` and the regular bimodule category of `C`
is free on `1 ⊠ 1`, which `a` moves as `1 ⊠ a` does. -/
theorem exists_generator_snd {U : FinTensorCat.Product (FinTensorCat.vect k) C C}
    (hU : ∀ a : C.carrier, Nonempty (U.functor.obj (𝟙_ _, a) ≅ a)) {K : FinBimodCat k C E}
    (X : ExternalProduct (vectRegular D) (regular C) U P K) :
    ∃ n : K.carrier, (MonoidalRightAction.actionLeft E.carrier n).IsEquivalence ∧
      ∀ a : C.carrier, Nonempty (a ⊙ₗ n ≅ n ⊙ᵣ P.functor.obj (𝟙_ D.carrier, a)) := by
  let d : (vectRegular D).carrier := 𝟙_ D.carrier
  let c : (regular C).carrier := 𝟙_ C.carrier
  have : (MonoidalRightAction.actionLeft D.carrier d).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (leftUnitorNatIso D.carrier).symm
      (Functor.isEquivalence_refl (C := D.carrier))
  have : (MonoidalRightAction.actionLeft C.carrier c).IsEquivalence :=
    Dualizable.isEquivalence_actionLeft_regular C
  refine ⟨(X.functor.obj d).obj c, Dualizable.isEquivalence_actionLeft_external X d c,
    fun a => ?_⟩
  obtain ⟨e⟩ := hU a
  let one : (FinTensorCat.vect k).carrier := 𝟙_ _
  let i₁ : one ⊙ₗ d ≅ d ⊙ᵣ (show D.carrier from 𝟙_ D.carrier) := λₗ d ≪≫ (ρᵣ d).symm
  let r : (a ⊗ 𝟙_ C.carrier : C.carrier) ≅ 𝟙_ C.carrier ⊗ a :=
    MonoidalCategory.rightUnitor a ≪≫ (MonoidalCategory.leftUnitor a).symm
  let i₂ : a ⊙ₗ c ≅ c ⊙ᵣ a := r
  exact ⟨((MonoidalLeftAction.curriedAction C.carrier K.carrier).mapIso e.symm).app _ ≪≫
    (X.leftIso one a d c).symm ≪≫ bimapIso X.functor i₁ i₂ ≪≫
    X.rightIso d c (𝟙_ D.carrier) a⟩

/-- An external product of the regular bimodule category of `D` and the regular boundary of `C`
is free on `1 ⊠ 1`, which `b` moves as `b ⊠ 1` does. -/
theorem exists_generator_fst {U : FinTensorCat.Product D (FinTensorCat.vect k) D}
    (hU : ∀ b : D.carrier, Nonempty (U.functor.obj (b, 𝟙_ _) ≅ b)) {K : FinBimodCat k D E}
    (X : ExternalProduct (regular D) (vectRegular C) U P K) :
    ∃ n : K.carrier, (MonoidalRightAction.actionLeft E.carrier n).IsEquivalence ∧
      ∀ b : D.carrier, Nonempty (b ⊙ₗ n ≅ n ⊙ᵣ P.functor.obj (b, 𝟙_ C.carrier)) := by
  let d : (regular D).carrier := 𝟙_ D.carrier
  let c : (vectRegular C).carrier := 𝟙_ C.carrier
  have : (MonoidalRightAction.actionLeft D.carrier d).IsEquivalence :=
    Dualizable.isEquivalence_actionLeft_regular D
  have : (MonoidalRightAction.actionLeft C.carrier c).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (leftUnitorNatIso C.carrier).symm
      (Functor.isEquivalence_refl (C := C.carrier))
  refine ⟨(X.functor.obj d).obj c, Dualizable.isEquivalence_actionLeft_external X d c,
    fun b => ?_⟩
  obtain ⟨e⟩ := hU b
  let one : (FinTensorCat.vect k).carrier := 𝟙_ _
  let r : (b ⊗ 𝟙_ D.carrier : D.carrier) ≅ 𝟙_ D.carrier ⊗ b :=
    MonoidalCategory.rightUnitor b ≪≫ (MonoidalCategory.leftUnitor b).symm
  let i₁ : b ⊙ₗ d ≅ d ⊙ᵣ b := r
  let i₂ : one ⊙ₗ c ≅ c ⊙ᵣ (show C.carrier from 𝟙_ C.carrier) := λₗ c ≪≫ (ρᵣ c).symm
  exact ⟨((MonoidalLeftAction.curriedAction D.carrier K.carrier).mapIso e.symm).app _ ≪≫
    (X.leftIso b one d c).symm ≪≫ bimapIso X.functor i₁ i₂ ≪≫
    X.rightIso d c b (𝟙_ C.carrier)⟩

end FusionFieldTheory.Boundary
