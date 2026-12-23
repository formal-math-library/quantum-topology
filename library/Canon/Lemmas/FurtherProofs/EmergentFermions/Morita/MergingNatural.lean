/-
The tensor product of half-braided endofunctors and their composites agree naturally.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionSquareTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CompositionCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangePseudofunctor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Merging

/-!
# Merging is natural

Two half-braided endofunctors give exchanges with the action, whose composite is that of the tensor
product. This comparison is natural in the two half-braided endofunctors.

* `FurtherProofs.EmergentFermions.sharpHomSquare_tensor`: the square of a tensor product of two
  1-morphisms.
* `FurtherProofs.EmergentFermions.mergeNat`: the comparison is natural.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.ModuleTwoFunctor (postTransformation preTransformation)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {E : Type u₂} [Bicategory.{w₂, v₂} E]

/-- Squares of two composites with identities correspond under the unitors, if the squares next to
the identities are compared by them. -/
theorem core_mergeModification (F : D ⥤ᵖ E) {o₁ o₂ : D} {p₁ p₂ : E} {t : o₁ ⟶ o₂} {s : p₁ ⟶ p₂}
    {P Q₁ : F.obj o₁ ⟶ p₁} {P' Q₂ : F.obj o₂ ⟶ p₂} {r : Q₁ ≅ P} {r' : Q₂ ≅ P'}
    {a : F.map t ≫ P' ≅ P ≫ s} {b : F.map t ≫ Q₂ ≅ Q₁ ≫ s}
    (hb : b = whiskerLeftIso _ r' ≪≫ a ≪≫ whiskerRightIso r.symm _)
    {n₁ : F.map (t ≫ 𝟙 o₂) ≫ Q₂ ≅ P ≫ s ≫ 𝟙 p₂} {n₂ : F.map (𝟙 o₁ ≫ t) ≫ Q₂ ≅ P ≫ 𝟙 p₁ ≫ s}
    (h₁ : LegsComm n₁ (sqVPaste a (squareOfIso (F.mapId o₂) r')) (F.mapComp t (𝟙 o₂)).hom (𝟙 _))
    (h₂ : LegsComm n₂ (sqVPaste (squareOfIso (F.mapId o₁) r) b) (F.mapComp (𝟙 o₁) t).hom (𝟙 _)) :
    LegsComm n₁ n₂ (F.map₂ (ρ_ t ≪≫ (λ_ t).symm).hom) (ρ_ s ≪≫ (λ_ s).symm).hom := by
  subst hb
  have e₁ : n₁.hom = (F.mapComp t (𝟙 o₂)).hom ▷ Q₂ ≫
      (sqVPaste a (squareOfIso (F.mapId o₂) r')).hom := by
    simpa [LegsComm] using h₁.symm
  have e₂ : n₂.hom = (F.mapComp (𝟙 o₁) t).hom ▷ Q₂ ≫ (sqVPaste (squareOfIso (F.mapId o₁) r)
      (whiskerLeftIso _ r' ≪≫ a ≪≫ whiskerRightIso r.symm _)).hom := by
    simpa [LegsComm] using h₂.symm
  have el : F.map₂ (λ_ t).inv ≫ (F.mapComp (𝟙 o₁) t).hom =
      (λ_ (F.map t)).inv ≫ (F.mapId o₁).inv ▷ F.map t := by
    rw [← cancel_epi (F.map₂ (λ_ t).hom), ← F.map₂_comp_assoc, Iso.hom_inv_id, F.map₂_id,
      Category.id_comp, F.map₂_left_unitor]
    simp
  unfold LegsComm
  rw [e₁, e₂, Iso.trans_hom, Iso.symm_hom, F.map₂_comp, F.map₂_right_unitor, comp_whiskerRight,
    Category.assoc, ← comp_whiskerRight_assoc (F.map₂ (λ_ t).inv), el]
  simp only [sqVPaste, squareOfIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (F.mapComp t (𝟙 o₂)).hom ▷ Q₂ ⊗≫ F.map t ◁ (F.mapId o₂).hom ▷ Q₂ ⊗≫
          ((F.mapId o₁).inv ▷ (F.map t ≫ Q₂) ≫ F.map (𝟙 o₁) ◁ (F.map t ◁ r'.hom ≫ a.hom ≫
            r.inv ▷ s)) ⊗≫ (F.mapId o₁).hom ▷ (Q₁ ≫ s) ⊗≫ r.hom ▷ s ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (F.mapComp t (𝟙 o₂)).hom ▷ Q₂ ⊗≫ F.map t ◁ (F.mapId o₂).hom ▷ Q₂ ⊗≫
          F.map t ◁ r'.hom ⊗≫ a.hom ⊗≫ r.inv ▷ s ⊗≫
            ((F.mapId o₁).inv ≫ (F.mapId o₁).hom) ▷ (Q₁ ≫ s) ⊗≫ r.hom ▷ s ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (F.mapComp t (𝟙 o₂)).hom ▷ Q₂ ⊗≫ F.map t ◁ (F.mapId o₂).hom ▷ Q₂ ⊗≫
          F.map t ◁ r'.hom ⊗≫ a.hom ⊗≫ (r.inv ≫ r.hom) ▷ s ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

/-- The square next to an identity can be replaced by an equal one. -/
theorem core_legsSecond {a b c a' b' c' : E} {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'}
    {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} {u₀ : a ⟶ c} {v₀ : a' ⟶ c'} {n : u₀ ≫ z ≅ x ≫ v₀}
    {σ σ' : u ≫ y ≅ x ≫ u'} {τ τ' : v ≫ z ≅ y ≫ v'} {s : u₀ ⟶ u ≫ v} {t : v₀ ⟶ u' ≫ v'}
    (h : LegsComm n (sqVPaste σ τ) s t) (hσ : σ = σ') (hτ : τ = τ') :
    LegsComm n (sqVPaste σ' τ') s t := by
  subst hσ hτ
  exact h

/-- A square over a composite pasted in two directions. -/
theorem core_tensorSquare {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : E} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {v₀ : b₀ ⟶ c₀} {v₁ : b₁ ⟶ c₁} {v₂ : b₂ ⟶ c₂} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂}
    {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {z₁ : c₀ ⟶ c₁} {z₂ : c₁ ⟶ c₂} {σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁}
    {σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂} {τ₁ : v₀ ≫ z₁ ≅ y₁ ≫ v₁} {τ₂ : v₁ ≫ z₂ ≅ y₂ ≫ v₂}
    {σ : u₀ ≫ y₁ ≫ y₂ ≅ (x₁ ≫ x₂) ≫ u₂} {τ : v₀ ≫ z₁ ≫ z₂ ≅ (y₁ ≫ y₂) ≫ v₂} {t : a₀ ⟶ c₀}
    {μ : t ≅ u₀ ≫ v₀} {a : t ≫ z₁ ≫ z₂ ≅ (x₁ ≫ x₂) ≫ u₂ ≫ v₂} {x : a₀ ⟶ a₂} {z : c₀ ⟶ c₂}
    {b : t ≫ z ≅ x ≫ u₂ ≫ v₂} {r e : x ≅ x₁ ≫ x₂} {r' e' : z ≅ z₁ ≫ z₂}
    (hb : b = whiskerLeftIso _ e' ≪≫ (whiskerRightIso μ _ ≪≫
      pasteNat (sqVPaste σ₁ τ₁) (sqVPaste σ₂ τ₂)) ≪≫ whiskerRightIso e.symm _)
    (ha : LegsComm a (sqVPaste σ τ) μ.hom (𝟙 _)) (hσ : σ = pasteNat σ₁ σ₂)
    (hτ : τ = pasteNat τ₁ τ₂) (he : r = e) (he' : r' = e') :
    b = whiskerLeftIso _ r' ≪≫ a ≪≫ whiskerRightIso r.symm _ := by
  subst hb hσ hτ he he'
  obtain rfl : a = whiskerRightIso μ _ ≪≫ sqVPaste (pasteNat σ₁ σ₂) (pasteNat τ₁ τ₂) := by
    ext
    simpa [LegsComm] using ha.symm
  rw [pasteNat_sqVPaste]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))
  {X Y X' Y' : HalfBraided (LinearModuleEnd.monoidal k A)}

/-- The square of the tensor product of two 1-morphisms is that of the composite of their
transformations. -/
theorem sharpHomSquare_tensor (f : X ⟶ X') (g : Y ⟶ Y') (G : LinearModuleEnd k A) (m : M) :
    sharpHomSquare (L.tensor.map (f ×ₘ g)) G m =
      whiskerLeftIso _ (readTensorBraiding X' Y' G m) ≪≫
        actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom (sharp.map g)
          (sharp.map f)).hom G m ≪≫
          whiskerRightIso (readTensorBraiding X Y G m).symm _ :=
  core_tensorSquare (E := M)
    (endCellSquare_tensorCell (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell g) G m)
    (actionSquare_comp (postTransformation (sharpMap f) (sharpFunctor Y))
      (preTransformation (sharpFunctor X') (sharpMap g)) G m)
    ((actionSquare_post (sharpMap f) (sharpFunctor Y) G m).trans
      (congrArg₂ pasteNat (exchangeNat_sharpFunctor Y G _)
        (congrArg Y.obj.1.toPseudofunctor.mapSquare (comparisonSquare_sharpComparison f G m))))
    ((actionSquare_pre (sharpFunctor X') (sharpMap g) G m).trans
      (congrArg (pasteNat · _) (comparisonSquare_sharpComparison g G (X'.obj.1.obj m))))
    (readTensorBraiding_eq X Y G m) (readTensorBraiding_eq X' Y' G m)

/-- Merging is natural, at an object. -/
def mergeNatApp (f : X ⟶ X') (g : Y ⟶ Y') (m : M) :
    ((OppEnd.monoidal k (evalModule k A)).tensorHom (sharp.map g) (sharp.map f) ≫
        sharpMerge L X' Y').hom.trans.app m ≅
      (sharpMerge L X Y ≫ sharp.map (L.tensor.map (f ×ₘ g))).hom.trans.app m :=
  ρ_ _ ≪≫ (λ_ _).symm

/-- The comparison is natural in the object. -/
theorem squareComm_mergeNatApp (f : X ⟶ X') (g : Y ⟶ Y') {m m' : M} (u : m ⟶ m') :
    SquareComm
      (((OppEnd.monoidal k (evalModule k A)).tensorHom (sharp.map g) (sharp.map f) ≫
        sharpMerge L X' Y').hom.trans.naturality u)
      ((sharpMerge L X Y ≫ sharp.map (L.tensor.map (f ×ₘ g))).hom.trans.naturality u)
      (mergeNatApp L f g m).hom (mergeNatApp L f g m').hom :=
  (SquareComm.rightUnitor_hom (C := M) _).comp (SquareComm.leftUnitor_inv (C := M) _)

/-- The comparison is compatible with the exchange. -/
theorem legsComm_mergeNatApp (f : X ⟶ X') (g : Y ⟶ Y') (G : LinearModuleEnd k A) (m : M) :
    LegsComm
      (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom (sharp.map g) (sharp.map f) ≫
        sharpMerge L X' Y').hom G m)
      (actionSquare (sharpMerge L X Y ≫ sharp.map (L.tensor.map (f ×ₘ g))).hom G m)
      (G.1.map₂ (mergeNatApp L f g m).hom) (mergeNatApp L f g (G.1.obj m)).hom :=
  core_mergeModification (D := M) (E := M) G.1.toPseudofunctor (sharpHomSquare_tensor L f g G m)
    (core_legsSecond (E := M) (actionSquare_comp _ (sharpMerge L X' Y').hom G m) rfl
      (comparisonSquare_merge L X' Y' G m))
    (core_legsSecond (E := M) (actionSquare_comp (sharpMerge L X Y).hom
      (sharp.map (L.tensor.map (f ×ₘ g))).hom G m) (comparisonSquare_merge L X Y G m)
      (comparisonSquare_sharpComparison (L.tensor.map (f ×ₘ g)) G m))

/-- Merging is natural. -/
def mergeNat (f : X ⟶ X') (g : Y ⟶ Y') :
    (OppEnd.monoidal k (evalModule k A)).tensorHom (sharp.map g) (sharp.map f) ≫
        sharpMerge L X' Y' ≅
      sharpMerge L X Y ≫ sharp.map (L.tensor.map (f ×ₘ g)) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m => mergeNatApp L f g m)
      (fun u ↦ squareComm_mergeNatApp L f g u))
    ((isModuleModification_iff _).2 fun G m ↦ legsComm_mergeNatApp L f g G m))

end FurtherProofs.EmergentFermions

end
