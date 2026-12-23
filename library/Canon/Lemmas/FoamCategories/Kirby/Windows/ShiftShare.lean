/-
Quantum degrees shared between the two sides of a layer, exactly commuting with dots.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.BlockDot

/-!
# Shifts shared around a middle stage

The outer two of three stages share their quantum degrees in any way, through the middle one.
This sharing passes the dots below and above the block, and takes a dot on top of the lowest
stage to the dot where its strand leaves the middle one, all exactly.

## Main definitions

* `FoamCat.blockShareIso`: the sharing.

## Main results

* `FoamCat.blockShare_dot_below`, `FoamCat.blockShare_dot_above`, `FoamCat.blockShare_dot_pass`:
  it passes dots.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n m₁ m₂ c : ℕ} {hₓ hy hz qx qy qz rx rz p : ℤ}
  {u w v : List PlanarPiece} (hu : wordAfter n u = m₁) (hw : wordAfter m₁ w = m₂)
  (hv : wordAfter m₂ v = c)
  (hyz : ∀ b, towerAfter m₁ [(hy, qy, w), (hz, b, v)] = c)
  (hxy : ∀ a, towerAfter n [(hₓ, a, u), (hy, qy, w)] = m₂)
  (hB : ∀ a b, towerAfter n [(hₓ, a, u), (hy, qy, w), (hz, b, v)] = c)

/-- **The degrees of the outer stages shared anew**, `p` being that of the middle one on the
way. -/
def blockShareIso (e₁ : p + rx = qy + qx) (e₂ : rz + qy = qz + p) :
    towerArrow k n [(hₓ, qx, u), (hy, qy, w), (hz, qz, v)] (hB qx qz) ≅
      towerArrow k n [(hₓ, rx, u), (hy, qy, w), (hz, rz, v)] (hB rx rz) :=
  blockArrowIso (hₓ, qx, u) (hy, qy, w) (hz, qz, v) hu hw hv (hyz qz) (hB qx qz) ≪≫
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (stageShareIso hₓ qx hy qy hu hw e₁) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (stageShareIso hy p hz qz hw hv e₂)) ≪≫
    (blockArrowIso (hₓ, rx, u) (hy, qy, w) (hz, rz, v) hu hw hv (hyz rz) (hB rx rz)).symm

/-- Sharing passes a dot below the block. -/
theorem blockShare_dot_below (e₁ : p + rx = qy + qx) (e₁' : p + (rx + 2) = qy + (qx + 2))
    (e₂ : rz + qy = qz + p) (i : Fin n) :
    extendAbove (k := k) (B := [(hₓ, qx, u)]) (B' := [(hₓ, qx + 2, u)])
        [(hy, qy, w), (hz, qz, v)] hu hu (hyz qz) (hB qx qz) (hB (qx + 2) qz)
        (stageDot hₓ qx u hu (boundaryEquiv n m₁ (Sum.inl i))) ≫
        (blockShareIso hu hw hv hyz hB e₁' e₂).hom =
      (blockShareIso hu hw hv hyz hB e₁ e₂).hom ≫
        extendAbove (B := [(hₓ, rx, u)]) (B' := [(hₓ, rx + 2, u)])
          [(hy, qy, w), (hz, rz, v)] hu hu (hyz rz) (hB rx rz) (hB (rx + 2) rz)
          (stageDot hₓ rx u hu (boundaryEquiv n m₁ (Sum.inl i))) := by
  refine (cancel_mono (blockArrowIso (k := k) (hₓ, rx + 2, u) (hy, qy, w) (hz, rz, v) hu hw hv
    (hyz rz) (hB (rx + 2) rz)).hom).1 ?_
  have eA := extendAbove_blockArrowIso (k := k) (x := (hₓ, qx, u)) (x' := (hₓ, qx + 2, u))
    (hy, qy, w) (hz, qz, v) hu hu hw hv (hyz qz) (hB qx qz) (hB (qx + 2) qz)
    (stageDot hₓ qx u hu (boundaryEquiv n m₁ (Sum.inl i)))
  have eB := extendAbove_blockArrowIso (k := k) (x := (hₓ, rx, u)) (x' := (hₓ, rx + 2, u))
    (hy, qy, w) (hz, rz, v) hu hu hw hv (hyz rz) (hB rx rz) (hB (rx + 2) rz)
    (stageDot hₓ rx u hu (boundaryEquiv n m₁ (Sum.inl i)))
  simp only [blockShareIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, reassoc_of% eA, eB, Iso.inv_hom_id_assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, stageDot_share_below,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, whisker_exchange]

/-- Sharing passes a dot above the block. -/
theorem blockShare_dot_above (e₁ : p + rx = qy + qx) (e₂ : rz + qy = qz + p)
    (e₂' : rz + 2 + qy = qz + 2 + p) (i : Fin c) :
    extendBelow (k := k) (B := [(hz, qz, v)]) (B' := [(hz, qz + 2, v)])
        [(hₓ, qx, u), (hy, qy, w)] (hxy qx) hv hv (hB qx qz) (hB qx (qz + 2))
        (stageDot hz qz v hv (boundaryEquiv m₂ c (Sum.inr i))) ≫
        (blockShareIso hu hw hv hyz hB e₁ e₂').hom =
      (blockShareIso hu hw hv hyz hB e₁ e₂).hom ≫
        extendBelow (B := [(hz, rz, v)]) (B' := [(hz, rz + 2, v)])
          [(hₓ, rx, u), (hy, qy, w)] (hxy rx) hv hv (hB rx rz) (hB rx (rz + 2))
          (stageDot hz rz v hv (boundaryEquiv m₂ c (Sum.inr i))) := by
  refine (cancel_mono (blockArrowIso (k := k) (hₓ, rx, u) (hy, qy, w) (hz, rz + 2, v) hu hw hv
    (hyz (rz + 2)) (hB rx (rz + 2))).hom).1 ?_
  have eA := extendBelow_blockArrowIso (k := k) (hₓ, qx, u) (hy, qy, w) (z := (hz, qz, v))
    (z' := (hz, qz + 2, v)) hu hw hv hv (hxy qx) (hyz qz) (hyz (qz + 2)) (hB qx qz)
    (hB qx (qz + 2)) (stageDot hz qz v hv (boundaryEquiv m₂ c (Sum.inr i)))
  have eB := extendBelow_blockArrowIso (k := k) (hₓ, rx, u) (hy, qy, w) (z := (hz, rz, v))
    (z' := (hz, rz + 2, v)) hu hw hv hv (hxy rx) (hyz rz) (hyz (rz + 2)) (hB rx rz)
    (hB rx (rz + 2)) (stageDot hz rz v hv (boundaryEquiv m₂ c (Sum.inr i)))
  simp only [blockShareIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, reassoc_of% eA, eB, Iso.inv_hom_id_assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp, stageDot_share_above, whiskerLeft_comp]

/-- **Sharing takes a dot on top of the lowest stage along its strand**, to the sign times the
dot below the highest. -/
theorem blockShare_dot_pass (e₁ : p + rx = qy + qx) (e₁' : p + 2 + rx = qy + (qx + 2))
    (e₂ : rz + qy = qz + p) (e₂' : rz + 2 + qy = qz + (p + 2)) {i : Fin m₁} {i' : Fin m₂} {s : k}
    (hd : stageDot (k := k) hy p w hw (boundaryEquiv m₁ m₂ (Sum.inl i)) =
      s • stageDot hy p w hw (boundaryEquiv m₁ m₂ (Sum.inr i'))) :
    extendAbove (k := k) (B := [(hₓ, qx, u)]) (B' := [(hₓ, qx + 2, u)])
        [(hy, qy, w), (hz, qz, v)] hu hu (hyz qz) (hB qx qz) (hB (qx + 2) qz)
        (stageDot hₓ qx u hu (boundaryEquiv n m₁ (Sum.inr i))) ≫
        (blockShareIso hu hw hv hyz hB e₁' e₂').hom =
      s • ((blockShareIso hu hw hv hyz hB e₁ e₂).hom ≫
        extendBelow (B := [(hz, rz, v)]) (B' := [(hz, rz + 2, v)])
          [(hₓ, rx, u), (hy, qy, w)] (hxy rx) hv hv (hB rx rz) (hB rx (rz + 2))
          (stageDot hz rz v hv (boundaryEquiv m₂ c (Sum.inl i')))) := by
  refine (cancel_mono (blockArrowIso (k := k) (hₓ, rx, u) (hy, qy, w) (hz, rz + 2, v) hu hw hv
    (hyz (rz + 2)) (hB rx (rz + 2))).hom).1 ?_
  have eA := extendAbove_blockArrowIso (k := k) (x := (hₓ, qx, u)) (x' := (hₓ, qx + 2, u))
    (hy, qy, w) (hz, qz, v) hu hu hw hv (hyz qz) (hB qx qz) (hB (qx + 2) qz)
    (stageDot hₓ qx u hu (boundaryEquiv n m₁ (Sum.inr i)))
  have eB := extendBelow_blockArrowIso (k := k) (hₓ, rx, u) (hy, qy, w) (z := (hz, rz, v))
    (z' := (hz, rz + 2, v)) hu hw hv hv (hxy rx) (hyz rz) (hyz (rz + 2)) (hB rx rz)
    (hB rx (rz + 2)) (stageDot hz rz v hv (boundaryEquiv m₂ c (Sum.inl i')))
  simp only [blockShareIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, Linear.smul_comp, Iso.inv_hom_id, Category.comp_id,
    reassoc_of% eA, eB, Iso.inv_hom_id_assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, stageDot_share_seam,
    comp_whiskerRight_assoc, hd, TangleBicat.whiskerLeft_smul, TangleBicat.smul_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, stageDot_share_seam,
    whiskerLeft_comp]

end FoamCat

end
