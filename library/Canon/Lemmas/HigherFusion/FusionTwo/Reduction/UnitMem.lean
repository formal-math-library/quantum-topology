/-
The left unitor is compatible with tensored augmentations.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AssocMem

/-!
# The left unitor between augmented objects

The 2-unitor `λ`, being natural in its last variable, shows that the left unitor `I ⊗ Y ⟶ Y`
carries the augmentation of the source to that of the target.

* `HigherFusion.Reduction.mem_lApp`: compatibility of the left unitor.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M] (MC : MonoidalBicategory M) {e : M} {a : e ⟶ e}
  (μ : a ≫ a ⟶ a) (η : 𝟙 e ⟶ a) (m : (endMonad MC.toTensorAssociator μ η).Alg)

/-- The left unitor `I ⊗ Y ⟶ Y` is compatible. -/
theorem mem_lApp :
    (endMonad MC.toTensorAssociator μ η).Mem
      (tensorAlg MC.toTensorAssociator μ η MC.tensorUnit.unit m) m
      (MC.tensorUnit.lApp m.obj) := by
  let S := MC.toTensorAssociator
  let U := MC.tensorUnit
  let L := (Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp MC.tensor
  have hL : ∀ X : M, L.mapId X = MC.tensor.mapId (U.unit, X) := fun X =>
    Iso.ext ((congrArg (· ≫ _) (MC.tensor.map₂_id _)).trans (Category.id_comp _))
  let m₁ := mapSquare MC.tensor
    (tX := (MC.tensorHom (𝟙 U.unit) (𝟙 m.obj) ×ₘ a :
      (MC.tensorObj U.unit m.obj, e) ⟶ _))
    (tY := (𝟙 m.obj ×ₘ a : (m.obj, e) ⟶ _))
    (F := (U.lApp m.obj ×ₘ 𝟙 e : (MC.tensorObj U.unit m.obj, e) ⟶ (m.obj, e)))
    (Iso.prod (U.lNat (𝟙 m.obj)).symm (idNat a).symm)
  let m₂ := (U.lNat (MC.tensorHom (𝟙 m.obj) a)).symm
  have h₂ : Compat (rightAug S μ η U.unit m) m.aug m₂ := by
    refine (compat_naturality U.leftUnitor.hom (b := MC.tensorHom (𝟙 m.obj) a) m.aug).congr
      ?_ (Category.comp_id _) rfl
    rw [show ((Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp MC.tensor).mapId
      (MC.tensorObj m.obj e) = _ from hL _]
    rfl
  have hν : IsNatural m₁ (pasteSquare (assocSquare S a U.unit m.obj) m₂)
      (MC.twoUnitors.lambda m.obj e).hom := by
    have h := MC.twoUnitors.lambda_naturality (𝟙 m.obj) a
    have e₁ : m₁.hom = (MC.tensorNat (U.lNat (𝟙 m.obj)) (idNat a)).inv :=
      (tensorNat_symm MC (U.lNat (𝟙 m.obj)) (idNat a)).symm
    have e₂ : (pasteSquare (assocSquare S a U.unit m.obj) m₂).hom =
        (pasteNat (MC.assocNat (𝟙 U.unit) (𝟙 m.obj) a)
          (U.lNat (MC.tensorHom (𝟙 m.obj) a))).inv := (pasteNat_symm _ _).symm
    unfold IsNatural
    refine (congrArg (_ ≫ ·) e₂).trans (Eq.trans ?_ (congrArg (· ≫ _) e₁.symm))
    exact (Iso.eq_inv_comp _).mpr ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq _).mpr h.symm))
  have h₁ := ((compat_assocSquare S μ η U.unit m).comp h₂).of_iso _ hν
  have hc := h₁.conj (leftTripleIso S a U.unit m.obj)
    (MC.tensor.map₂Iso (Iso.refl (𝟙 m.obj ×ₘ a : (m.obj, e) ⟶ (m.obj, e))))
  refine hc.congr rfl ((congrArg (· ≫ _) (MC.tensor.map₂_id _)).trans (Category.id_comp _)) ?_
  refine (conjSquare_mapSquare _ _ _).trans (congrArg (mapSquare MC.tensor)
    (Iso.ext (Prod.ext ?_ ?_)))
  · have h := congrArg Iso.hom (conjSquare_transSquare_id U.leftUnitor.hom (X := m.obj))
    rw [show ((Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp MC.tensor).mapId m.obj = _
      from hL _] at h
    exact h
  · change 𝟙 e ◁ 𝟙 a ≫ ((λ_ a).hom ≫ (ρ_ a).inv) ≫ 𝟙 a ▷ 𝟙 e = (λ_ a).hom ≫ (ρ_ a).inv
    simp

end HigherFusion.Reduction
