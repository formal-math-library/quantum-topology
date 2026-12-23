import Canon.HigherCat.HomotopyRightKan
import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.CoherentDiscrete
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherFusion.Ribbon.CoherentInverse

/-!
# Natural families of values at framed pictures

For a diagram of sets on cells, the sets of natural families, for the operators of cells, of values
at framed pictures give a homotopy right Kan extension: no replacement is needed, as a diagram of
sets consists of Kan complexes and is a natural retract of its cobar resolution by evaluation at
the identities.

## Main definitions

* `FurtherTheory.identityPicture`
* `HigherFusion.naturalFamilies`, `HigherFusion.valueAtIdentity`

## Main results

* `HigherFusion.isWeakEquivalence_reindex_valueAtIdentity`
* `HigherFusion.isRightKanExtension_transpose_naturalFamilies`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

noncomputable section

namespace FurtherTheory

/-- The identity is universal among the framed pictures into a cell. -/
def identityPicture (K : FramedPictureCell) : UniversalElement (yoneda.obj K) (op K) where
  elt := 𝟙 K
  arrow p := p.op
  map_arrow p := Category.comp_id p
  arrow_map g := congrArg Quiver.Hom.op (Category.comp_id g.unop)

end FurtherTheory

namespace HigherFusion

open FurtherTheory

/-- The natural families, for the operators, of values at the framed pictures into a cell. -/
def naturalFamilies (W : BoxCellᵒᵖ ⥤ Type) : FramedPictureCellᵒᵖ ⥤ Type where
  obj K := BoxCell.toFramed.op ⋙ yoneda.obj K.unop ⟶ W
  map g := ↾fun θ => Functor.whiskerLeft BoxCell.toFramed.op (yoneda.map g.unop) ≫ θ
  map_id K := by
    ext θ J p
    exact congrArg (θ.app J) (Category.comp_id p)
  map_comp g g' := by
    ext θ J p
    exact congrArg (θ.app J) (Category.assoc p g'.unop g.unop).symm

/-- The value of a natural family at the identity picture. -/
def valueAtIdentity (W : BoxCellᵒᵖ ⥤ Type) : BoxCell.toFramed.op ⋙ naturalFamilies W ⟶ W where
  app J := ↾fun θ => θ.app J (𝟙 _)
  naturality J J' g := by
    ext θ
    refine Eq.trans ?_ (NatTrans.naturality_apply θ g (𝟙 (BoxCell.toFramed.obj J.unop)))
    exact congrArg (θ.app J') ((Category.id_comp (BoxCell.toFramed.map g.unop)).trans
      (Category.comp_id _).symm)

/-- A coherent transformation between diagrams of sets is determined by its values. -/
theorem coherentNat_ext_values {C : Type} [SmallCategory C] {P W : C ⥤ Type}
    {Δ : SimplexCategoryᵒᵖ} (φ ψ : (coherentNat (P ⋙ discrete) (W ⋙ discrete)).obj Δ)
    (h : ∀ J (p : P.obj J),
      (coherentNat.evalAt (F := P ⋙ discrete) (G := W ⋙ discrete) J p).app Δ φ =
        (coherentNat.evalAt (F := P ⋙ discrete) (G := W ⋙ discrete) J p).app Δ ψ) : φ = ψ :=
  Subtype.ext (CoherentFamily.ext_of_evalAt φ.2 ψ.2 fun J p => SSet.yonedaEquiv.injective (h J p))

/-- Restricting the transformations out of a framed picture into natural families and taking the
values at the identities is a weak equivalence. -/
theorem isWeakEquivalence_reindex_valueAtIdentity (W : BoxCellᵒᵖ ⥤ Type) (K : FramedPictureCell) :
    IsWeakEquivalence
      (coherentNat.reindex BoxCell.toFramed.op (yoneda.obj K ⋙ discrete) (naturalFamilies W ⋙ discrete) ≫
        coherentNat.postcomp _ (Functor.whiskerRight (valueAtIdentity W) discrete)) := by
  let G := naturalFamilies W ⋙ discrete
  let s := (identityPicture K).coherentNatSection G
  have hs : IsWeakEquivalence s := ((identityPicture K).isWeakEquivalence_evalAt G).of_comp_right
    ((identityPicture K).coherentNatSection_evalAt G ▸ isWeakEquivalence_id _)
  refine hs.of_comp_left ?_
  let P := BoxCell.toFramed.op ⋙ yoneda.obj K
  let m := s ≫ coherentNat.reindex BoxCell.toFramed.op (yoneda.obj K ⋙ discrete) G ≫
    coherentNat.postcomp _ (Functor.whiskerRight (valueAtIdentity W) discrete)
  have hv : ∀ Δ (θ : P ⟶ W) J (p : P.obj J),
      (coherentNat.evalAt (F := P ⋙ discrete) (G := W ⋙ discrete) J p).app Δ (m.app Δ θ) =
        θ.app J p := fun Δ θ J p => by
    refine congrArg (θ.app J) ?_
    change 𝟙 _ ≫ BoxCell.toFramed.map (𝟙 J).unop ≫ p = p
    rw [Category.id_comp, unop_id, BoxCell.toFramed.map_id]
    exact Category.id_comp p
  have hb : ∀ Δ, Function.Bijective (m.app Δ) := fun Δ => by
    refine ⟨fun (θ : P ⟶ W) (θ' : P ⟶ W) h => ?_, fun φ => ?_⟩
    · change θ = θ'
      ext J p
      exact (hv Δ θ J p).symm.trans ((congrArg _ h).trans (hv Δ θ' J p))
    · let θ : P ⟶ W :=
        { app := fun J => ↾fun p =>
            (coherentNat.evalAt (F := P ⋙ discrete) (G := W ⋙ discrete) J p).app Δ φ
          naturality := fun J J' g => by
            ext p
            exact ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app t Δ)
              (coherentNat.evalAt_map (F := P ⋙ discrete) (G := W ⋙ discrete) g
                (hasConstantPaths_discrete _) p)) φ }
      exact ⟨θ, coherentNat_ext_values (P := P) (W := W) _ φ fun J p => hv Δ θ J p⟩
  have : ∀ Δ, IsIso (m.app Δ) := fun Δ => (isIso_iff_bijective _).2 (hb Δ)
  have : IsIso m := NatIso.isIso_of_isIso_app m
  exact isWeakEquivalence_of_isIso m

/-- For a diagram of sets evaluation at the identities is a natural retraction of the cobar
resolution. -/
def cobarEvalOfSets {C : Type} [SmallCategory C] (W : C ⥤ Type) :
    cobar (W ⋙ discrete) ⟶ W ⋙ discrete where
  app d := cobar.eval (W ⋙ discrete) d
  naturality d d' h := by
    refine (coherentNat.precomp_evalAt _ d' _).trans (Eq.trans ?_
      (coherentNat.evalAt_map (F := corepresented d ⋙ discrete) (G := W ⋙ discrete) h
        (hasConstantPaths_discrete _) (ULift.up (𝟙 d))))
    exact congrArg (coherentNat.evalAt (F := corepresented d ⋙ discrete) (G := W ⋙ discrete) d')
      (ULift.ext _ _ ((Category.comp_id h).trans (Category.id_comp h).symm))

/-- Natural families exhibit their homotopy right Kan extension also through the cobar
resolution. -/
theorem isRightKanExtension_transpose_naturalFamilies (W : BoxCellᵒᵖ ⥤ Type) :
    IsHomotopyRightKanExtension BoxCell.toFramed (G := naturalFamilies W ⋙ discrete)
      (cobar.transpose (coherentNat.ofNatTrans
        (Functor.whiskerRight (valueAtIdentity W) discrete :
          BoxCell.toFramed.op ⋙ naturalFamilies W ⋙ discrete ⟶ W ⋙ discrete))) := by
  refine ⟨W ⋙ discrete, cobarEvalOfSets W, fun _ => discrete_kanComplex _,
    fun c => cobar.isWeakEquivalence_eval _ c, fun K => ?_⟩
  have h : cobar.unit (W ⋙ discrete) ≫ cobarEvalOfSets W = 𝟙 _ :=
    NatTrans.ext (funext fun d => cobar.unit_eval _ d)
  rw [cobar.transpose_ofNatTrans, Category.assoc, h, Category.comp_id]
  exact isWeakEquivalence_reindex_valueAtIdentity W K

end HigherFusion

end
