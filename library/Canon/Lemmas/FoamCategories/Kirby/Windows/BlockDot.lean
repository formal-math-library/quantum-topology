/-
Dots next to the middle one of three stages pass it along its strands.
-/
import Canon.Lemmas.FoamCategories.Kirby.TangleBicategoryLinear
import Canon.Lemmas.FoamCategories.Kirby.Windows.SeamDot
import Canon.Lemmas.FoamCategories.Kirby.Windows.ShiftedBlock

/-!
# Dots around the middle stage of a block

In a block of three stages two quantum degrees move from the lowest to the highest.  Where a strand
of the middle stage carries equal dots up to a sign, so do the points that it joins in the outer
stages: through the middle stage up to this move, on one side of it without any.

## Main definitions

* `FoamCat.blockShiftIso`: two quantum degrees moved from the lowest stage to the highest.

## Main results

* `FoamCat.blockDot_pass`: from the lowest stage through the middle one to the highest.
* `FoamCat.blockDot_turn_below`, `FoamCat.blockDot_turn_above`: turning in the middle one.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n m₁ m₂ c : ℕ} {hₓ hy hz qx qy qz : ℤ}
  {u w v : List PlanarPiece} (hu : wordAfter n u = m₁) (hw : wordAfter m₁ w = m₂)
  (hv : wordAfter m₂ v = c)

variable (hyz : towerAfter m₁ [(hy, qy, w), (hz, qz, v)] = c)
  (hyz' : towerAfter m₁ [(hy, qy, w), (hz, qz + 2, v)] = c)
  (hxy : towerAfter n [(hₓ, qx, u), (hy, qy, w)] = m₂)
  (h₀ : towerAfter n [(hₓ, qx, u), (hy, qy, w), (hz, qz, v)] = c)
  (h₁ : towerAfter n [(hₓ, qx + 2, u), (hy, qy, w), (hz, qz, v)] = c)
  (h₂ : towerAfter n [(hₓ, qx, u), (hy, qy, w), (hz, qz + 2, v)] = c)

/-- **Two quantum degrees moved from the lowest of three stages to the highest.** -/
def blockShiftIso :
    towerArrow k n [(hₓ, qx + 2, u), (hy, qy, w), (hz, qz, v)] h₁ ≅
      towerArrow k n [(hₓ, qx, u), (hy, qy, w), (hz, qz + 2, v)] h₂ :=
  blockArrowIso (hₓ, qx + 2, u) (hy, qy, w) (hz, qz, v) hu hw hv hyz h₁ ≪≫
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (seamStageIso hₓ qx hy qy hu hw) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (seamStageIso hy qy hz qz hw hv)) ≪≫
    (blockArrowIso (hₓ, qx, u) (hy, qy, w) (hz, qz + 2, v) hu hw hv hyz' h₂).symm

/-- Equal dots below and above the middle stage, seen from the stage below it. -/
theorem whiskerRight_stageDot_seam {i : Fin m₁} {X₁ : Fin (m₁ + m₂)} {s : k}
    (hd : stageDot (k := k) hy qy w hw (boundaryEquiv m₁ m₂ (Sum.inl i)) =
      s • stageDot hy qy w hw X₁) :
    stageDot (k := k) hₓ qx u hu (boundaryEquiv n m₁ (Sum.inr i)) ▷
        towerArrow k m₁ [(hy, qy, w)] hw ≫ (seamStageIso hₓ qx hy qy hu hw).hom =
      s • towerArrow k n [(hₓ, qx, u)] hu ◁ stageDot hy qy w hw X₁ := by
  rw [stageDot_seam, hd, TangleBicat.whiskerLeft_smul]

include hu hw hv

/-- **A dot passes the middle stage**: on top of the lowest stage it is, after the move of the
shift, the sign times the dot below the highest. -/
theorem blockDot_pass {i : Fin m₁} {i' : Fin m₂} {s : k}
    (hd : stageDot (k := k) hy qy w hw (boundaryEquiv m₁ m₂ (Sum.inl i)) =
      s • stageDot hy qy w hw (boundaryEquiv m₁ m₂ (Sum.inr i'))) :
    extendAbove (k := k) (B := [(hₓ, qx, u)]) (B' := [(hₓ, qx + 2, u)])
        [(hy, qy, w), (hz, qz, v)] hu hu
        hyz h₀ h₁ (stageDot hₓ qx u hu (boundaryEquiv n m₁ (Sum.inr i))) ≫
        (blockShiftIso hu hw hv hyz hyz' h₁ h₂).hom =
      s • extendBelow (k := k) (B := [(hz, qz, v)]) (B' := [(hz, qz + 2, v)])
        [(hₓ, qx, u), (hy, qy, w)]
        hxy hv hv h₀ h₂ (stageDot hz qz v hv (boundaryEquiv m₂ c (Sum.inl i'))) := by
  have eA := extendAbove_blockArrowIso (k := k) (x := (hₓ, qx, u)) (x' := (hₓ, qx + 2, u))
    (hy, qy, w) (hz, qz, v) hu hu hw hv hyz h₀ h₁
    (stageDot hₓ qx u hu (boundaryEquiv n m₁ (Sum.inr i)))
  have eB := extendBelow_blockArrowIso (k := k) (hₓ, qx, u) (hy, qy, w) (z := (hz, qz, v))
    (z' := (hz, qz + 2, v)) hu hw hv hv hxy hyz hyz' h₀ h₂
    (stageDot hz qz v hv (boundaryEquiv m₂ c (Sum.inl i')))
  refine (cancel_mono
    (blockArrowIso (k := k) (hₓ, qx, u) (hy, qy, w) (hz, qz + 2, v) hu hw hv hyz'
    h₂).hom).1 ?_
  simp only [blockShiftIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ((reassoc_of% eA) _).trans (Eq.trans ?_ ((congrArg (s • ·) eB.symm).trans
    (Linear.smul_comp _ _ _ s _ _).symm))
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    whiskerRight_stageDot_seam hu hw hd, TangleBicat.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, Linear.comp_smul, associator_naturality_middle_assoc,
    Iso.inv_hom_id_assoc, ← whiskerLeft_comp, stageDot_seam]

/-- **Dots at two points on top of the lowest stage**, joined in the middle one. -/
theorem blockDot_turn_below {i i' : Fin m₁} {s : k}
    (hd : stageDot (k := k) hy qy w hw (boundaryEquiv m₁ m₂ (Sum.inl i)) =
      s • stageDot hy qy w hw (boundaryEquiv m₁ m₂ (Sum.inl i'))) :
    extendAbove (k := k) (B := [(hₓ, qx, u)]) (B' := [(hₓ, qx + 2, u)])
        [(hy, qy, w), (hz, qz, v)] hu hu
        hyz h₀ h₁ (stageDot hₓ qx u hu (boundaryEquiv n m₁ (Sum.inr i))) =
      s • extendAbove (k := k) (B := [(hₓ, qx, u)]) (B' := [(hₓ, qx + 2, u)])
        [(hy, qy, w), (hz, qz, v)]
        hu hu hyz h₀ h₁ (stageDot hₓ qx u hu (boundaryEquiv n m₁ (Sum.inr i'))) := by
  have key : stageDot (k := k) hₓ qx u hu (boundaryEquiv n m₁ (Sum.inr i)) ▷
      towerArrow k m₁ [(hy, qy, w)] hw =
        s • stageDot hₓ qx u hu (boundaryEquiv n m₁ (Sum.inr i')) ▷
          towerArrow k m₁ [(hy, qy, w)] hw := by
    rw [← cancel_mono (seamStageIso hₓ qx hy qy hu hw).hom, whiskerRight_stageDot_seam hu hw hd,
      Linear.smul_comp, stageDot_seam]
  have e : ∀ j : Fin m₁, _ := fun j => extendAbove_blockArrowIso (k := k) (x := (hₓ, qx, u))
    (x' := (hₓ, qx + 2, u)) (hy, qy, w) (hz, qz, v) hu hu hw hv hyz h₀ h₁
    (stageDot hₓ qx u hu (boundaryEquiv n m₁ (Sum.inr j)))
  refine (cancel_mono (blockArrowIso (k := k) (hₓ, qx + 2, u) (hy, qy, w) (hz, qz, v) hu hw hv hyz
    h₁).hom).1 ((e i).trans (Eq.trans ?_ ((congrArg (s • ·) (e i').symm).trans
      (Linear.smul_comp _ _ _ s _ _).symm)))
  rw [whiskerRight_comp, key, TangleBicat.smul_whiskerRight, whiskerRight_comp]
  simp only [Linear.smul_comp, Linear.comp_smul]

include hyz hyz' in
/-- **Dots at two points below the highest stage**, joined in the middle one. -/
theorem blockDot_turn_above {i i' : Fin m₂} {s : k}
    (hd : stageDot (k := k) hy qy w hw (boundaryEquiv m₁ m₂ (Sum.inr i)) =
      s • stageDot hy qy w hw (boundaryEquiv m₁ m₂ (Sum.inr i'))) :
    extendBelow (k := k) (B := [(hz, qz, v)]) (B' := [(hz, qz + 2, v)])
        [(hₓ, qx, u), (hy, qy, w)] hxy hv
        hv h₀ h₂ (stageDot hz qz v hv (boundaryEquiv m₂ c (Sum.inl i))) =
      s • extendBelow (k := k) (B := [(hz, qz, v)]) (B' := [(hz, qz + 2, v)])
        [(hₓ, qx, u), (hy, qy, w)]
        hxy hv hv h₀ h₂ (stageDot hz qz v hv (boundaryEquiv m₂ c (Sum.inl i'))) := by
  have key : towerArrow k m₁ [(hy, qy, w)] hw ◁
      stageDot (k := k) hz qz v hv (boundaryEquiv m₂ c (Sum.inl i)) = s •
        towerArrow k m₁ [(hy, qy, w)] hw ◁
          stageDot hz qz v hv (boundaryEquiv m₂ c (Sum.inl i')) := by
    rw [← stageDot_seam hy qy hz qz hw hv, ← stageDot_seam hy qy hz qz hw hv, hd,
      TangleBicat.smul_whiskerRight, Linear.smul_comp]
  have e : ∀ j : Fin m₂, _ := fun j => extendBelow_blockArrowIso (k := k) (hₓ, qx, u) (hy, qy, w)
    (z := (hz, qz, v)) (z' := (hz, qz + 2, v)) hu hw hv hv hxy hyz hyz' h₀ h₂
    (stageDot hz qz v hv (boundaryEquiv m₂ c (Sum.inl j)))
  refine (cancel_mono
    (blockArrowIso (k := k) (hₓ, qx, u) (hy, qy, w) (hz, qz + 2, v) hu hw hv hyz'
    h₂).hom).1 ((e i).trans (Eq.trans ?_ ((congrArg (s • ·) (e i').symm).trans
      (Linear.smul_comp _ _ _ s _ _).symm)))
  rw [key, TangleBicat.whiskerLeft_smul, Linear.comp_smul]

end FoamCat

end
