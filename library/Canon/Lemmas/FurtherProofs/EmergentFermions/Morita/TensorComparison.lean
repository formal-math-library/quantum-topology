/-
The comparison of tensor products for half-braided endofunctors and module 2-functors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.MergingNatural

/-!
# The comparison of tensor products

Half-braided endofunctors of a module 2-category give module 2-functors over the endofunctors. The
composite of two of these is compared with the tensor product in the other order, and the braiding
exchanges the two factors. The comparison is a transformation of two variables.

* `FurtherProofs.EmergentFermions.mergeTrans`: the tensor product in the other order.
* `FurtherProofs.EmergentFermions.sharpTensor`: the comparison of tensor products.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Comparisons next to identities are natural. -/
theorem core_mergeNat {a b : Q} {t t' : a ⟶ b} (x : t ⟶ t') :
    x ▷ 𝟙 b ≫ (ρ_ t' ≪≫ (λ_ t').symm).hom = (ρ_ t ≪≫ (λ_ t).symm).hom ≫ 𝟙 a ◁ x := by
  simp

/-- Comparisons next to identities at an identity. -/
theorem core_mergeId {a : Q} {t : a ⟶ a} {i j : t ⟶ 𝟙 a} (h : i = j) :
    (ρ_ t ≪≫ (λ_ t).symm).hom ≫ 𝟙 a ◁ i = j ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv := by
  subst h
  simp [unitors_equal]

/-- Comparisons next to identities at a composite. -/
theorem core_mergeComp {a b c : Q} {t : a ⟶ c} {t₁ : a ⟶ b} {t₂ : b ⟶ c} {i j : t ⟶ t₁ ≫ t₂}
    (h : i = j) : (ρ_ t ≪≫ (λ_ t).symm).hom ≫ 𝟙 a ◁ i =
      j ▷ 𝟙 c ≫ (α_ _ _ _).hom ≫ t₁ ◁ (ρ_ t₂ ≪≫ (λ_ t₂).symm).hom ≫ (α_ _ _ _).inv ≫
        (ρ_ t₁ ≪≫ (λ_ t₁).symm).hom ▷ t₂ ≫ (α_ _ _ _).hom := by
  subst h
  simp

/-- A cell composed with identities. -/
theorem core_cellUnit {D : Type u₁} [Bicategory.{w₁, v₁} D] {E : Type u₂} [Bicategory.{w₂, v₂} E]
    (F : D ⥤ᵖ E) {a b : D} {t : a ⟶ b} {c : E} {s : F.obj b ⟶ c} {r : F.obj a ⟶ c}
    {i j : F.map t ≫ s ⟶ r} (h : i = j) :
    i ≫ 𝟙 r = (F.map₂ (𝟙 t) ▷ s ≫ F.map t ◁ 𝟙 s) ≫ j := by
  subst h
  simp

end Plain

section Swap

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : B × B ⥤ᵖ D)

/-- Swapping the factors first keeps the comparisons of identities. -/
theorem swapComp_mapId (P : B × B) :
    (((Bicategory.Prod.swap B B).toPseudofunctor.comp F).mapId P).hom = (F.mapId (P.2, P.1)).hom :=
  (congrArg (· ≫ (F.mapId (P.2, P.1)).hom) (F.map₂_id (𝟙 (P.2, P.1)))).trans (Category.id_comp _)

/-- Swapping the factors first keeps the comparisons of composites. -/
theorem swapComp_mapComp {P P' P'' : B × B} (f : P ⟶ P') (g : P' ⟶ P'') :
    (((Bicategory.Prod.swap B B).toPseudofunctor.comp F).mapComp f g).hom =
      (F.mapComp (f.2 ×ₘ f.1) (g.2 ×ₘ g.1)).hom :=
  (congrArg (· ≫ (F.mapComp (f.2 ×ₘ f.1) (g.2 ×ₘ g.1)).hom)
    (F.map₂_id ((f.2 ×ₘ f.1) ≫ (g.2 ×ₘ g.1)))).trans (Category.id_comp _)

end Swap

/-- The braiding of half-braided objects, from the tensor product in the other order. -/
def CentreLaws.braidSwap {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
    (L : CentreLaws MC) :
    (Bicategory.Prod.swap (HalfBraided MC) (HalfBraided MC)).toPseudofunctor.comp L.tensor ⟶
      L.tensor where
  app P := L.braidApp P.2 P.1
  naturality f := L.braid.bNat f.2 f.1
  naturality_naturality {P P' f g} η := L.braid.hom.naturality_naturality (f := f.2 ×ₘ f.1)
    (g := g.2 ×ₘ g.1) (η.2 ×ₘ η.1)
  naturality_id P := by
    have h := L.braid.hom.naturality_id (P.2, P.1)
    rw [swapComp_mapId] at h ⊢
    exact h
  naturality_comp f g := by
    have h := L.braid.hom.naturality_comp (f.2 ×ₘ f.1) (g.2 ×ₘ g.1)
    rw [swapComp_mapComp] at h ⊢
    exact h

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))

/-- Merging respects 2-morphisms. -/
theorem mergeNat_natural {X X' Y Y' : HalfBraided (LinearModuleEnd.monoidal k A)} {f f' : X ⟶ X'}
    {g g' : Y ⟶ Y'} (η : f ⟶ f') (θ : g ⟶ g') :
    (OppEnd.monoidal k (evalModule k A)).tensor.map₂ (sharp.map₂ θ ×ₘ sharp.map₂ η) ▷
        sharpMerge L X' Y' ≫ (mergeNat L f' g').hom =
      (mergeNat L f g).hom ≫ sharpMerge L X Y ◁ sharp.map₂ (L.tensor.map₂ (η ×ₘ θ)) := by
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m ↦ ?_))
  exact core_mergeNat (Q := M) _

/-- Merging respects identities. -/
theorem mergeNat_id (X Y : HalfBraided (LinearModuleEnd.monoidal k A)) :
    (mergeNat L (𝟙 X) (𝟙 Y)).hom ≫
        sharpMerge L X Y ◁ (sharp.map₂ (L.tensor.mapId (X, Y)).hom ≫ (sharp.mapId _).hom) =
      ((OppEnd.monoidal k (evalModule k A)).tensor.map₂
        ((sharp.mapId Y).hom ×ₘ (sharp.mapId X).hom) ≫
          ((OppEnd.monoidal k (evalModule k A)).tensor.mapId (sharpObj Y, sharpObj X)).hom) ▷
        sharpMerge L X Y ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m ↦ ?_))
  exact core_mergeId (Q := M) (core_cellUnit (E := M) Y.obj.1.toPseudofunctor
    ((HigherFusion.LinearModuleEnd.cellApp_tensorIdIso k A X.obj Y.obj m).trans
      (OppEnd.cellApp_tensorIdIso k (evalModule k A) (sharpObj Y) (sharpObj X) m).symm))

/-- Merging respects composites. -/
theorem mergeNat_comp {X X' X'' Y Y' Y'' : HalfBraided (LinearModuleEnd.monoidal k A)}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    (mergeNat L (f ≫ f') (g ≫ g')).hom ≫ sharpMerge L X Y ◁
        (sharp.map₂ (L.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom ≫ (sharp.mapComp _ _).hom) =
      ((OppEnd.monoidal k (evalModule k A)).tensor.map₂
        ((sharp.mapComp g g').hom ×ₘ (sharp.mapComp f f').hom) ≫
          ((OppEnd.monoidal k (evalModule k A)).tensor.mapComp (sharp.map g ×ₘ sharp.map f)
            (sharp.map g' ×ₘ sharp.map f')).hom) ▷ sharpMerge L X'' Y'' ≫ (α_ _ _ _).hom ≫
        _ ◁ (mergeNat L f' g').hom ≫ (α_ _ _ _).inv ≫ (mergeNat L f g).hom ▷ _ ≫
          (α_ _ _ _).hom := by
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m ↦ ?_))
  have h := core_cellUnit (E := M) Y.obj.1.toPseudofunctor
    ((HigherFusion.LinearModuleEnd.cellApp_mapComp k A (TwoHalfBraiding.Hom.hom f)
      (TwoHalfBraiding.Hom.hom f') (TwoHalfBraiding.Hom.hom g) (TwoHalfBraiding.Hom.hom g') m).trans
        (OppEnd.cellApp_mapComp k (evalModule k A) (sharp.map g) (sharp.map g') (sharp.map f)
          (sharp.map f') m).symm)
  exact core_mergeComp (Q := M) h

/-- Merging, as a transformation. -/
def mergeTrans : (sharp.prod sharp).comp (OppEnd.monoidal k (evalModule k A)).tensor ⟶
    ((Bicategory.Prod.swap (HalfBraided (LinearModuleEnd.monoidal k A))
      (HalfBraided (LinearModuleEnd.monoidal k A))).toPseudofunctor.comp L.tensor).comp
        (sharp (k := k) (A := A)) where
  app P := sharpMerge L P.2 P.1
  naturality f := mergeNat L f.2 f.1
  naturality_naturality η := mergeNat_natural L η.2 η.1
  naturality_id P := by
    rw [comp_mapId_hom (Bicategory.Prod.swap _ _ |>.toPseudofunctor.comp L.tensor), swapComp_mapId]
    exact mergeNat_id L P.2 P.1
  naturality_comp f g := by
    rw [comp_mapComp_hom (Bicategory.Prod.swap _ _ |>.toPseudofunctor.comp L.tensor),
      swapComp_mapComp]
    exact mergeNat_comp L f.2 g.2 f.1 g.1

/-- **The comparison of tensor products**: merging, then the braiding. -/
def sharpTensor : (sharp.prod sharp).comp (OppEnd.monoidal k (evalModule k A)).tensor ⟶
    L.tensor.comp (sharp (k := k) (A := A)) where
  app P := sharpMerge L P.2 P.1 ≫ sharp.map (L.braidApp P.2 P.1)
  naturality f := pasteNat (mergeNat L f.2 f.1) (sharp.mapSquare (L.braid.bNat f.2 f.1))
  naturality_naturality η :=
    (mergeTrans L ≫ postHom L.braidSwap (sharp (k := k) (A := A))).naturality_naturality η
  naturality_id P := (mergeTrans L ≫ postHom L.braidSwap (sharp (k := k) (A := A))).naturality_id P
  naturality_comp f g :=
    (mergeTrans L ≫ postHom L.braidSwap (sharp (k := k) (A := A))).naturality_comp f g

end FurtherProofs.EmergentFermions

end
