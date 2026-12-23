/-
The comparison of tensor products for half-braided endofunctors and module 2-functors is
associative.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.BraidPasting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.MergeAssociativity
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TripleBraiding

/-!
# The associativity cell of the comparison of tensor products

Half-braided endofunctors of a module 2-category give module 2-functors over the endofunctors, and
the comparison of their tensor products merges two of them and then exchanges them by the braiding.
For three of them the two ways to compare agree: merging is associative and natural, and the
braiding reverses three half-braided endofunctors in one way. At an object the cell consists of the
exchange of the three.

* `FurtherProofs.EmergentFermions.omegaPaste`: the pasting of these cells.
* `FurtherProofs.EmergentFermions.sharpOmegaApp`: the cell at an object.
* `FurtherProofs.EmergentFermions.sharpOmega`: the cell.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The pasting of the associativity cell of a comparison of tensor products. -/
def omegaPaste {i i₁ i₂ j j₁ j₂ e h h₁ h₂ h₃ h₄ : B} {T₁ : i ⟶ j} {M₁ : j ⟶ j₁} {B₁ : j₁ ⟶ j₂}
    {A₁ : j₂ ⟶ e} {T₁₁ : i ⟶ i₁} {T₁₂ : i₁ ⟶ j} {M₁' : i₁ ⟶ i₂} {F₁ : i₂ ⟶ j₁} {a : i ⟶ h}
    {N₁ : h ⟶ h₁} {M₂' : h₁ ⟶ h₂} {A₂ : h₂ ⟶ i₂} {H₁ : h₂ ⟶ h₄} {B₂ : h₄ ⟶ e} {N₂ : h₁ ⟶ h₃}
    {M₂ : h₃ ⟶ h₄} {T₂ : h ⟶ h₃} (c₁ : T₁ ≅ T₁₁ ≫ T₁₂) (c₂ : T₁₂ ≫ M₁ ≅ M₁' ≫ F₁)
    (u : T₁₁ ≫ M₁' ≅ a ≫ N₁ ≫ M₂' ≫ A₂) (w : A₂ ≫ F₁ ≫ B₁ ≫ A₁ ≅ H₁ ≫ B₂)
    (c₃ : N₂ ≫ M₂ ≅ M₂' ≫ H₁) (c₄ : T₂ ≅ N₁ ≫ N₂) :
    T₁ ≫ (M₁ ≫ B₁) ≫ A₁ ≅ a ≫ T₂ ≫ M₂ ≫ B₂ :=
  whiskerRightIso c₁ ((M₁ ≫ B₁) ≫ A₁) ≪⊗≫
    whiskerLeftIso T₁₁ (whiskerRightIso c₂ (B₁ ≫ A₁)) ≪⊗≫
    whiskerRightIso u (F₁ ≫ B₁ ≫ A₁) ≪⊗≫ whiskerLeftIso (a ≫ N₁ ≫ M₂') w ≪⊗≫
    whiskerLeftIso (a ≫ N₁) (whiskerRightIso c₃.symm B₂) ≪⊗≫
    whiskerLeftIso a (whiskerRightIso c₄.symm (M₂ ≫ B₂))

/-- The pasting read. -/
theorem core_omegaPaste {o o₁ o₂ q₁ : B} {T₁ : o ⟶ o₁} {M₁ : o₁ ⟶ o₁} {B₁ : o₁ ⟶ o₂}
    {A₁ : o₂ ⟶ o₂} {T₁₁ : o ⟶ o} {T₁₂ : o ⟶ o₁} {M₁' : o ⟶ o} {F₁ : o ⟶ o₁} {a : o ⟶ o}
    {N₁ : o ⟶ o} {M₂' : o ⟶ o} {A₂ : o ⟶ o} {H₁ : o ⟶ q₁} {B₂ : q₁ ⟶ o₂} {N₂ : o ⟶ q₁}
    {M₂ : q₁ ⟶ q₁} {T₂ : o ⟶ q₁} (c₁ : T₁ ≅ T₁₁ ≫ T₁₂) (c₂ : T₁₂ ≫ M₁ ≅ M₁' ≫ F₁)
    (u : T₁₁ ≫ M₁' ≅ a ≫ N₁ ≫ M₂' ≫ A₂) (w : A₂ ≫ F₁ ≫ B₁ ≫ A₁ ≅ H₁ ≫ B₂)
    (c₃ : N₂ ≫ M₂ ≅ M₂' ≫ H₁) (c₄ : T₂ ≅ N₁ ≫ N₂) {p : o ⟶ o₁} {q : o₁ ⟶ o₂} {x : o ⟶ q₁}
    {s : q₁ ⟶ o₂} (W : p ≫ q ≅ x ≫ s) {eT₁ : T₁ ≅ p} {eM₁ : M₁ ≅ 𝟙 o₁} {eB₁ : B₁ ≅ q}
    {eA₁ : A₁ ≅ 𝟙 o₂} {eT₁₁ : T₁₁ ≅ 𝟙 o} {eT₁₂ : T₁₂ ≅ p} {eM₁' : M₁' ≅ 𝟙 o} {eF₁ : F₁ ≅ p}
    {ea : a ≅ 𝟙 o} {eN₁ : N₁ ≅ 𝟙 o} {eM₂' : M₂' ≅ 𝟙 o} {eA₂ : A₂ ≅ 𝟙 o} {eH₁ : H₁ ≅ x}
    {eB₂ : B₂ ≅ s} {eN₂ : N₂ ≅ x} {eM₂ : M₂ ≅ 𝟙 q₁} {eT₂ : T₂ ≅ x}
    (h₁ : Reads c₁.hom eT₁ (readComp eT₁₁ eT₁₂) (λ_ p).inv)
    (h₂ : Reads c₂.hom (readComp eT₁₂ eM₁) (readComp eM₁' eF₁) ((ρ_ p).hom ≫ (λ_ p).inv))
    (hu : Reads u.hom (readComp eT₁₁ eM₁')
      (readComp ea (readComp eN₁ (readComp eM₂' eA₂))) (𝟙 o ◁ (λ_ (𝟙 o)).inv ≫
        𝟙 o ◁ 𝟙 o ◁ (λ_ (𝟙 o)).inv))
    (hw : Reads w.hom (readComp eA₂ (readComp eF₁ (readComp eB₁ eA₁))) (readComp eH₁ eB₂)
      ((λ_ (p ≫ q ≫ 𝟙 o₂)).hom ≫ p ◁ (ρ_ q).hom ≫ W.hom))
    (h₃ : Reads c₃.hom (readComp eN₂ eM₂) (readComp eM₂' eH₁) ((ρ_ x).hom ≫ (λ_ x).inv))
    (h₄ : Reads c₄.hom eT₂ (readComp eN₁ eN₂) (λ_ x).inv) :
    Reads (omegaPaste c₁ c₂ u w c₃ c₄).hom
      (readComp eT₁ (readComp (readComp eM₁ eB₁) eA₁))
      (readComp ea (readComp eT₂ (readComp eM₂ eB₂)))
      (p ◁ ((ρ_ (𝟙 o₁ ≫ q)).hom ≫ (λ_ q).hom) ≫ W.hom ≫ x ◁ (λ_ s).inv ≫ (λ_ _).inv) := by
  have h₃' : Reads c₃.inv (readComp eM₂' eH₁) (readComp eN₂ eM₂) (ρ_ x ≪≫ (λ_ x).symm).inv :=
    Reads.inv (η' := ρ_ x ≪≫ (λ_ x).symm) h₃
  have h₄' : Reads c₄.inv (readComp eN₁ eN₂) eT₂ (λ_ x).hom := Reads.inv (η' := (λ_ x).symm) h₄
  simp only [omegaPaste, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  apply Reads.of_eq
  case e => rfl
  case h =>
    repeat' first
      | with_reducible exact h₁
      | with_reducible exact h₂
      | with_reducible exact hu
      | with_reducible exact hw
      | with_reducible exact h₃'
      | with_reducible exact h₄'
      | with_reducible exact Reads.associator
      | with_reducible exact Reads.associator_inv
      | with_reducible exact Reads.leftUnitor
      | with_reducible exact Reads.leftUnitor_inv
      | with_reducible exact Reads.id
      | with_reducible apply Reads.comp
      | with_reducible apply Reads.whiskerLeft
      | with_reducible apply Reads.whiskerRight
  case e' =>
    simp only [Iso.trans_inv, Iso.symm_inv]
    bicategory

/-- Comparisons next to identities, read. -/
theorem core_readMergeNat {o o' : B} {t : o ⟶ o'} {p : o ⟶ o'} {e e' : t ≅ p} {j : t ⟶ t}
    (hj : j = 𝟙 t) (he : e = e') :
    Reads (j ▷ 𝟙 o' ≫ (ρ_ t ≪≫ (λ_ t).symm).hom) (readComp e (Iso.refl (𝟙 o')))
      (readComp (Iso.refl (𝟙 o)) e') ((ρ_ p).hom ≫ (λ_ p).inv) := by
  subst hj he
  simp [Reads, readComp]

/-- The image of an identity next to an identity. -/
theorem core_imageUnit {E : Type u₂} [Bicategory.{w₂, v₂} E] (F : B ⥤ᵖ E) {a b : B} {t : a ⟶ b}
    {c : E} {s : F.obj b ⟶ c} : F.map₂ (𝟙 t) ▷ s ≫ F.map t ◁ 𝟙 s = 𝟙 (F.map t ≫ s) := by
  simp

/-- A 2-morphism between identities of composites. -/
theorem core_tripleUnit {a b c d e : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {f₃ : c ⟶ d} {f₄ : d ⟶ e}
    {g : a ⟶ e} (t : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ⟶ g) :
    (Iso.refl (f₁ ≫ f₂ ≫ f₃ ≫ f₄) ≪≫ whiskerLeftIso f₁ (Iso.refl (f₂ ≫ f₃ ≫ f₄) ≪≫
      whiskerLeftIso f₂ (Iso.refl (f₃ ≫ f₄)))).symm.hom ≫ t ≫ (Iso.refl g).hom = t := by
  simp

/-- Two trivialisations of composites of trivialised 1-morphisms, read. -/
theorem core_readMergeAssoc {o : B} {s m n m' r : o ⟶ o} {es : s ≅ 𝟙 o} {em : m ≅ 𝟙 o}
    {en : n ≅ 𝟙 o} {em' : m' ≅ 𝟙 o} {er : r ≅ 𝟙 o} :
    Reads (trivComp es em ≪≫ (λ_ (n ≫ m' ≫ r) ≪≫ trivComp en (trivComp em' er)).symm).hom
      (readComp es em) (readComp (Iso.refl (𝟙 o)) (readComp en (readComp em' er)))
      (𝟙 o ◁ (λ_ (𝟙 o)).inv ≫ 𝟙 o ◁ 𝟙 o ◁ (λ_ (𝟙 o)).inv) := by
  have e₁ : trivComp es em = readComp es em ≪≫ λ_ (𝟙 o) := by
    ext
    simp [readComp]
  have e₂ : λ_ (n ≫ m' ≫ r) ≪≫ trivComp en (trivComp em' er) =
      readComp (Iso.refl (𝟙 o)) (readComp en (readComp em' er)) ≪≫ whiskerLeftIso (𝟙 o)
        (whiskerLeftIso (𝟙 o) (λ_ (𝟙 o)) ≪≫ λ_ (𝟙 o)) ≪≫ λ_ (𝟙 o) := by
    ext
    simp only [trivComp, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Iso.refl_hom]
    bicategory
  rw [e₁, e₂]
  generalize readComp es em = x
  generalize readComp (Iso.refl (𝟙 o)) (readComp en (readComp em' er)) = y
  simp only [Reads, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  congr 1
  bicategory

/-- Readings next to identities. -/
theorem core_readOmega {o o₁ o₂ q₁ : B} {T₁ : o ⟶ o₁} {B₁ : o₁ ⟶ o₂} {T₂ : o ⟶ q₁} {B₂ : q₁ ⟶ o₂}
    {p : o ⟶ o₁} {x : o ⟶ q₁} {s : q₁ ⟶ o₂} {W : p ≫ B₁ ≅ x ≫ s} {eT₁ : T₁ ≅ p} {eT₂ : T₂ ≅ x}
    {eB₂ : B₂ ≅ s} {ω : T₁ ≫ (𝟙 o₁ ≫ B₁) ≫ 𝟙 o₂ ⟶ 𝟙 o ≫ T₂ ≫ 𝟙 q₁ ≫ B₂}
    (h : Reads ω (readComp eT₁ (readComp (readComp (Iso.refl (𝟙 o₁)) (Iso.refl B₁))
        (Iso.refl (𝟙 o₂))))
      (readComp (Iso.refl (𝟙 o)) (readComp eT₂ (readComp (Iso.refl (𝟙 q₁)) eB₂)))
      (p ◁ ((ρ_ (𝟙 o₁ ≫ B₁)).hom ≫ (λ_ B₁).hom) ≫ W.hom ≫ x ◁ (λ_ s).inv ≫ (λ_ _).inv)) :
    (readComp eT₁ (ρ_ (𝟙 o₁ ≫ B₁) ≪≫ λ_ B₁) ≪≫ W ≪≫
      (λ_ (T₂ ≫ 𝟙 q₁ ≫ B₂) ≪≫ readComp eT₂ (λ_ B₂ ≪≫ eB₂)).symm).hom = ω := by
  have e : (λ_ (T₂ ≫ 𝟙 q₁ ≫ B₂) ≪≫ readComp eT₂ (λ_ B₂ ≪≫ eB₂)).hom =
      (readComp (Iso.refl (𝟙 o)) (readComp eT₂ (readComp (Iso.refl (𝟙 q₁)) eB₂))).hom ≫
        (λ_ _).hom ≫ x ◁ (λ_ s).hom := by
    simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom]
    bicategory
  unfold Reads at h
  rw [← Iso.trans_assoc, Iso.trans_hom, Iso.symm_hom, Iso.comp_inv_eq, e, ← Category.assoc, h]
  simp [readComp]

/-- The image of a composite with an identity, read. -/
theorem core_readMapUnit {E : Type u₂} [Bicategory.{w₂, v₂} E] (F : B ⥤ᵖ E) {a b : B} {v : a ⟶ b}
    {T N : F.obj a ⟶ F.obj b} {N₀ : F.obj a ⟶ F.obj a} {η : T ⟶ N₀ ≫ N}
    {e : T ≅ F.map (𝟙 a ≫ v)} {e₀ : N₀ ≅ F.map (𝟙 a)} {e' : N ≅ F.map v}
    (h : Reads η e (readComp e₀ e') (F.mapComp (𝟙 a) v).hom) :
    Reads η (e ≪≫ F.map₂Iso (λ_ v)) (readComp (e₀ ≪≫ F.mapId a) e') (λ_ (F.map v)).inv := by
  have h₀ : Reads (F.mapComp (𝟙 a) v).hom (F.map₂Iso (λ_ v))
      (readComp (F.mapId a) (Iso.refl (F.map v))) (λ_ (F.map v)).inv := by
    simp [Reads, readComp, F.map₂_left_unitor]
  have h₁ := Reads.trans h h₀
  rwa [← readComp_trans, Iso.trans_refl] at h₁

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))
  (X Y Z : HalfBraided (LinearModuleEnd.monoidal k A)) (m : M)

/-- Three half-braided endofunctors in the opposite order, as module 2-functors. -/
def sharpTriple :
    sharp.map (L.assocHom.app ((Z, Y), X)) ≫
        sharp.map (L.tensor.map (𝟙 Z ×ₘ L.braidApp Y X)) ≫
          sharp.map (L.braidApp Z (L.tensor.obj (X, Y))) ≫
            sharp.map (L.assocHom.app ((X, Y), Z)) ≅
      sharp.map (L.tensor.map (L.braidApp Z Y ×ₘ 𝟙 X)) ≫
        sharp.map (L.braidApp (L.tensor.obj (Y, Z)) X) :=
  (sharp.mapComp _ _ ≪≫ whiskerLeftIso _ (sharp.mapComp _ _ ≪≫
    whiskerLeftIso _ (sharp.mapComp _ _))).symm ≪≫ sharp.map₂Iso (L.braidTriple X Y Z) ≪≫
      sharp.mapComp _ _

/-- Merging is natural in the first of two half-braided endofunctors. -/
def mergeNatRight {P P' : HalfBraided (LinearModuleEnd.monoidal k A)} (f : P ⟶ P') :
    (OppEnd.monoidal k (evalModule k A)).tensorHom (sharp.map f) (𝟙 (sharpObj Z)) ≫
        sharpMerge L Z P' ≅
      sharpMerge L Z P ≫ sharp.map (L.tensor.map (𝟙 Z ×ₘ f)) :=
  whiskerRightIso ((OppEnd.monoidal k (evalModule k A)).tensorHomIso (Iso.refl _)
    (sharp.mapId Z).symm) _ ≪≫ mergeNat L (𝟙 Z) f

/-- Merging is natural in the second of two half-braided endofunctors. -/
def mergeNatLeft {P P' : HalfBraided (LinearModuleEnd.monoidal k A)} (f : P ⟶ P') :
    (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 (sharpObj X)) (sharp.map f) ≫
        sharpMerge L P' X ≅
      sharpMerge L P X ≫ sharp.map (L.tensor.map (f ×ₘ 𝟙 X)) :=
  whiskerRightIso ((OppEnd.monoidal k (evalModule k A)).tensorHomIso
    (sharp.mapId X).symm (Iso.refl _)) _ ≪≫ mergeNat L f (𝟙 X)


/-- Naturality of merging in the first factor reads as unitors. -/
theorem reads_mergeNatRight {P P' : HalfBraided (LinearModuleEnd.monoidal k A)} (f : P ⟶ P') :
    Reads (cellApp k (evalModule k A) (mergeNatRight L Z f).hom m)
      (readComp (OppEnd.readRight k (evalModule k A) (sharp.map f) (sharpObj Z) m)
        (Iso.refl (𝟙 _)))
      (readComp (Iso.refl (𝟙 _)) (OppEnd.readRight k A (TwoHalfBraiding.Hom.hom f) Z.obj m))
      ((ρ_ _).hom ≫ (λ_ _).inv) :=
  core_readMergeNat (B := M) (core_imageUnit (B := M) (E := M) P.obj.1.toPseudofunctor) rfl

/-- Naturality of merging in the second factor reads as unitors. -/
theorem reads_mergeNatLeft {P P' : HalfBraided (LinearModuleEnd.monoidal k A)} (f : P ⟶ P') :
    Reads (cellApp k (evalModule k A) (mergeNatLeft L X f).hom m)
      (readComp (OppEnd.readLeft k (evalModule k A) (sharpObj X) (sharp.map f) m)
        (Iso.refl (𝟙 _)))
      (readComp (Iso.refl (𝟙 _)) (OppEnd.readLeft k A X.obj (TwoHalfBraiding.Hom.hom f) m))
      ((ρ_ _).hom ≫ (λ_ _).inv) :=
  core_readMergeNat (B := M) (core_imageUnit (B := M) (E := M) X.obj.1.toPseudofunctor) rfl


/-- The comparison of module 2-functors reads as that of the exchanges. -/
theorem reads_sharpTriple :
    Reads (cellApp k (evalModule k A) (sharpTriple L X Y Z).hom m)
      (readComp (readEndAssoc k A Z.obj Y.obj X.obj m)
        (readComp (OppEnd.readRight k A (Y.braiding.app X.obj) Z.obj m)
          (readComp (Iso.refl _) (readEndAssoc k A X.obj Y.obj Z.obj m))))
      (readComp (OppEnd.readLeft k A X.obj (Z.braiding.app Y.obj) m)
        (readTensorBraiding Y Z X.obj m))
      ((λ_ _).hom ≫ sharpApp Y X.obj (Z.obj.1.obj m) ◁ (ρ_ _).hom ≫
        (sharpTripleApp X Y Z m).hom) :=
  (reads_braidTriple L X Y Z m).of_eq
    (core_tripleUnit (B := M) (cellApp k A (L.braidTriple X Y Z).hom.1 m)) rfl

/-- Associativity of merging reads as unitors. -/
theorem reads_mergeAssoc (P Q R : HalfBraided (LinearModuleEnd.monoidal k A)) :
    Reads (cellApp k (evalModule k A) (mergeAssoc L P Q R).hom m)
      (readComp (OppEnd.readRight k (evalModule k A) (sharpMerge L Q R) (sharpObj P) m)
        (Iso.refl (𝟙 _)))
      (readComp (Iso.refl (𝟙 _)) (readComp
        (OppEnd.readLeft k (evalModule k A) (sharpObj R) (sharpMerge L P Q) m ≪≫ R.obj.1.mapId _)
        (readComp (Iso.refl (𝟙 _)) (readEndAssoc k A P.obj Q.obj R.obj m))))
      (𝟙 _ ◁ (λ_ (𝟙 _)).inv ≫ 𝟙 _ ◁ 𝟙 _ ◁ (λ_ (𝟙 _)).inv) :=
  core_readMergeAssoc (B := M)

/-- The composite of merging with the braiding, next to an endofunctor on the right. -/
theorem reads_sharpTensorRight :
    Reads (cellApp k (evalModule k A) (rightComp
        (S := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) (sharpMerge L Y X)
        (sharp.map (L.braidApp Y X)) (sharpObj Z)).hom m)
      (OppEnd.readRight k (evalModule k A) ((sharpTensor L).app (X, Y)) (sharpObj Z) m ≪≫ λ_ _)
      (readComp (OppEnd.readRight k (evalModule k A) (sharpMerge L Y X) (sharpObj Z) m)
        (OppEnd.readRight k (evalModule k A) (sharp.map (L.braidApp Y X)) (sharpObj Z) m))
      (λ_ _).inv :=
  (core_reads_pre (Q := M) (OppEnd.reads_rightComp k (evalModule k A) (sharpMerge L Y X)
    (sharp.map (L.braidApp Y X)) (sharpObj Z) m) (λ_ _)).of_eq rfl (Category.comp_id _)

/-- The composite of merging with the braiding, next to an endofunctor on the left. -/
theorem reads_sharpTensorLeft :
    Reads (cellApp k (evalModule k A) (leftComp
        (S := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) (sharpObj X)
        (sharpMerge L Z Y) (sharp.map (L.braidApp Z Y))).hom m)
      (OppEnd.readLeft k (evalModule k A) (sharpObj X) ((sharpTensor L).app (Y, Z)) m ≪≫
        X.obj.1.map₂Iso (λ_ _))
      (readComp (OppEnd.readLeft k (evalModule k A) (sharpObj X) (sharpMerge L Z Y) m ≪≫
          X.obj.1.mapId _)
        (OppEnd.readLeft k (evalModule k A) (sharpObj X) (sharp.map (L.braidApp Z Y)) m))
      (λ_ _).inv :=
  core_readMapUnit (B := M) (E := M) X.obj.1.toPseudofunctor
    (OppEnd.reads_leftComp k (evalModule k A) (sharpObj X) (sharpMerge L Z Y)
      (sharp.map (L.braidApp Z Y)) m)

/-- The associativity cell as a pasting. -/
def omegaIso : TensorComparison.AssocCell (S := L.tensorAssociator)
    (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) (sharpTensor L) X Y Z :=
  omegaPaste
    (rightComp (S := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) (sharpMerge L Y X)
      (sharp.map (L.braidApp Y X)) (sharpObj Z))
    (mergeNatRight L Z (L.braidApp Y X)) (mergeAssoc L Z Y X) (sharpTriple L X Y Z)
    (mergeNatLeft L X (L.braidApp Z Y))
    (leftComp (S := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) (sharpObj X)
      (sharpMerge L Z Y) (sharp.map (L.braidApp Z Y)))

/-- The associativity cell of the comparison, at an object. -/
def sharpOmegaApp (m : M) :
    ((OppEnd.monoidal k (evalModule k A)).tensorHom ((sharpTensor L).app (X, Y))
          (𝟙 (sharp.obj Z)) ≫
        (sharpTensor L).app (L.tensor.obj (X, Y), Z) ≫
        sharp.map (L.assocHom.app ((X, Y), Z))).hom.trans.app m ≅
      ((OppEnd.monoidal k (evalModule k A)).assocApp (sharp.obj X) (sharp.obj Y) (sharp.obj Z) ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 (sharp.obj X))
          ((sharpTensor L).app (Y, Z)) ≫
        (sharpTensor L).app (X, L.tensor.obj (Y, Z))).hom.trans.app m :=
  readComp (OppEnd.readRight k (evalModule k A) ((sharpTensor L).app (X, Y)) (sharp.obj Z) m ≪≫
      λ_ _) (ρ_ _ ≪≫ λ_ _) ≪≫
    sharpTripleApp X Y Z m ≪≫
    (λ_ _ ≪≫ readComp (OppEnd.readLeft k (evalModule k A) (sharp.obj X)
        ((sharpTensor L).app (Y, Z)) m ≪≫ X.obj.1.map₂Iso (λ_ _))
      (λ_ _ ≪≫ readTensorBraiding Y Z X.obj m)).symm

/-- The components of the pasting. -/
theorem sharpOmegaApp_hom :
    (sharpOmegaApp L X Y Z m).hom = cellApp k (evalModule k A) (omegaIso L X Y Z).hom m := by
  have h := core_omegaPaste (B := M)
    (cellIso k (evalModule k A) (rightComp
      (S := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) (sharpMerge L Y X)
        (sharp.map (L.braidApp Y X)) (sharpObj Z)) m)
    (cellIso k (evalModule k A) (mergeNatRight L Z (L.braidApp Y X)) m)
    (cellIso k (evalModule k A) (mergeAssoc L Z Y X) m)
    (cellIso k (evalModule k A) (sharpTriple L X Y Z) m)
    (cellIso k (evalModule k A) (mergeNatLeft L X (L.braidApp Z Y)) m)
    (cellIso k (evalModule k A) (leftComp
      (S := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) (sharpObj X)
        (sharpMerge L Z Y) (sharp.map (L.braidApp Z Y))) m)
    (sharpTripleApp X Y Z m) (reads_sharpTensorRight L X Y Z m)
    (reads_mergeNatRight L Z m (L.braidApp Y X)) (reads_mergeAssoc L m Z Y X)
    (reads_sharpTriple L X Y Z m) (reads_mergeNatLeft L X m (L.braidApp Z Y))
    (reads_sharpTensorLeft L X Y Z m)
  exact core_readOmega (B := M) h

/-- 2-morphisms with the components of a module modification are natural. -/
theorem naturality_ofComponents {F G : LinearModuleEnd k A} {s t : F ⟶ G} (η : s ⟶ t)
    {e : ∀ m, s.hom.trans.app m ⟶ t.hom.trans.app m} (h : ∀ m, e m = cellApp k A η m) {m m' : M}
    (u : m ⟶ m') :
    F.1.map u ◁ e m' ≫ (t.hom.trans.naturality u).hom =
      (s.hom.trans.naturality u).hom ≫ e m ▷ G.1.map u := by
  rw [h, h]
  exact η.hom.1.as.naturality u

/-- A modification with the components of a module modification is a module modification. -/
theorem isModuleModification_ofComponents {F G : LinearModuleEnd k A} {s t : F ⟶ G} (η : s ⟶ t)
    {ζ : s.hom.trans ⟶ t.hom.trans} (h : ∀ m, ζ.as.app m = cellApp k A η m) :
    ModuleTwoFunctor.Transformation.IsModuleModification (θ := s.hom) (θ' := t.hom) ζ := by
  obtain rfl : ζ = η.hom.1 := Pseudofunctor.StrongTrans.homCategory.ext h
  exact η.hom.2

/-- **The associativity cell of the comparison.** -/
def sharpOmega : TensorComparison.AssocCell (S := L.tensorAssociator)
    (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) (sharpTensor L) X Y Z :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m => sharpOmegaApp L X Y Z m)
      (fun u ↦ naturality_ofComponents (omegaIso L X Y Z).hom (sharpOmegaApp_hom L X Y Z) u))
    (isModuleModification_ofComponents (omegaIso L X Y Z).hom (sharpOmegaApp_hom L X Y Z)))

end FurtherProofs.EmergentFermions

end
