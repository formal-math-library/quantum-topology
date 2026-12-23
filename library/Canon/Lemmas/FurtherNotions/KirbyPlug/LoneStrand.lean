/-
A strand that runs alone through a new 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.BentPlug
import Canon.Lemmas.FurtherNotions.KirbyPlug.SlideBox

/-!
# A strand that runs alone through a handle

The coupon of a foot through which one strand runs upwards alone is one of the feet of
`KirbyPlug.SlideBox`.  When the strand is taken back from the other foot along its whole component,
the handle goes away.

## Main results

* `FurtherNotions.KirbyPlug.plug_comp_turned`: the two coupons of the handle meet.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat

noncomputable section

namespace FurtherNotions.KirbyPlug

attribute [local instance] KirbyValue.rightRigidCategory arrowMonoid

open Enlargement

variable {N : ℕ} (j : Fin N) (e : Bool)

/-- No maxima beside one strand on the right are this strand. -/
theorem capLeft_zero : capLeft 0 1 = 𝟙 strand :=
  eq_of_heq ((capLeft_heq 0 1).trans (heq_of_eq (id_whiskerRight (𝟙_ KirbyTangleCat) strand)))

/-- No maxima beside one strand on the left are this strand. -/
theorem capRight_zero : capRight 1 0 = 𝟙 strand :=
  eq_of_heq ((capRight_heq 1 0).trans (heq_of_eq (whiskerLeft_id strand (𝟙_ KirbyTangleCat))))

/-- The coupon of a foot with one strand above it and none below it. -/
theorem plug_eq_foot : plug j e 0 1 = foot j strand e := by
  refine (Arrow.mk_inj _ _).1 ?_
  cases e
  · have h := arrow_mk_comp_whiskerLeft (𝟙 (𝟙_ (KirbyFeet N))) (firstFoot strand j)
    rw [Category.id_comp] at h
    refine Eq.trans ?_ (h.trans (one_mul (Arrow.mk (firstFoot strand j : 𝟙_ (KirbyFeet N) ⟶ _))))
    change Arrow.mk (firstPlug j (KirbyTangleCat.mk 0) (KirbyTangleCat.mk 1)) = _
    rw [firstPlug, evaluation_capLeft, capLeft_zero]
    exact congrArg Arrow.mk (congrArg ((ρ_ _).inv ≫ ·) (Category.comp_id _))
  · let f : 𝟙_ (KirbyFeet N) ⟶ strands 1 := secondFoot strand j
    obtain ⟨h, e⟩ := IsStrict.exists_rightUnitor_eq (strands 1 : KirbyFeet N)
    have h' := rightUnitor_inv_naturality f
    rw [← unitors_inv_equal, e, eqToIso.inv] at h'
    refine Eq.trans ?_ ((congrArg Arrow.mk h'.symm).trans (Arrow.arrow_mk_comp_eqToHom _ _))
    change Arrow.mk (secondPlug j (KirbyTangleCat.mk 0) (KirbyTangleCat.mk 1)) = _
    rw [secondPlug, evaluation_capRight, capRight_zero,
      dualTensor_eq (KirbyTangleCat.mk 0) (KirbyTangleCat.mk 1) rfl, eqToHom_refl]
    exact congrArg Arrow.mk (congrArg ((λ_ _).inv ≫ ·) ((Category.comp_id _).trans
      (congrArg (· ▷ 𝟙_ (KirbyFeet N)) (Category.comp_id f))))

/-- The coupon of a foot with one strand below it and none above it. -/
theorem turned_plug : turned (plug j e 0 1) =
    (ρ_ (strands 1)).inv ≫ (strands 1 : KirbyFeet N) ◁ foot j strand e ≫ maximum := by
  rw [plug_eq_foot]
  let f : (strands 0 : KirbyFeet N) ⟶ strands 1 := foot j strand e
  have h₁ : ε_ (strands 1 : KirbyFeet N) (strands 1)ᘁ = maximum :=
    congrArg incl ((bundlePairing_evaluation strand).trans nestedCap_strand)
  have h₂ : ε_ (strands 0 : KirbyFeet N) (strands 0)ᘁ = (ρ_ (𝟙_ (KirbyFeet N))).hom := by
    have h : ε_ (KirbyTangleCat.mk 0) (KirbyTangleCat.mk 0)ᘁ = capAt (KirbyTangleCat.mk 0) :=
      bundlePairing_evaluation (KirbyTangleCat.mk 0)
    have h' : (ρ_ (𝟙_ KirbyTangleCat)).hom = capAt (KirbyTangleCat.mk 0) := by
      rw [rightUnitor_eq]
      rfl
    exact congrArg incl (h.trans h'.symm)
  have h := rightAdjointMate_comp_evaluation f
  rw [h₁, h₂] at h
  have h' := rightUnitor_naturality (turned f : (strands 1 : KirbyFeet N) ⟶ 𝟙_ _)
  exact (Iso.eq_inv_comp _).2 (h'.symm.trans h)

/-- **A strand that runs alone through a handle** is taken back along its component: its two feet
meet, and the handle goes away. -/
theorem plug_comp_turned : plug j e 0 1 ≫ turned (plug j (!e) 0 1) =
    used (X := 𝟙_ (KirbyFeet N)) (Y := 𝟙_ (KirbyFeet N)) {j} (𝟙 (𝟙_ KirbyTangleCat)) := by
  rw [plug_eq_foot, turned_plug]
  exact foot_comp_maximum j e

open KirbyHandles.NormalForm in
/-- **A dotted unknot round one strand** is a handle: the strand goes into one foot and comes out of
the other one. -/
theorem turned_comp_plug : turned (plug j e 0 1) ≫ plug j (!e) 0 1 =
    used (X := strands 1) (Y := strands 1) {j} (ringAt strand) := by
  have h : bendFirst capOne (standing strand) = ringAt strand := by
    rw [standing, ← bendFirst_comp, nestedCup_strand, bendFirst_capOne_cupOne, Category.id_comp]
  rw [← h, turned_plug, plug_eq_foot]
  refine Eq.trans ?_ ((congrArg (bendFirst maximum) (foot_tensorHom_foot j e strand)).trans
    (bendFirst_incl_used {j} capOne _))
  let f : 𝟙_ (KirbyFeet N) ⟶ strands 1 := foot j strand e
  let g : 𝟙_ (KirbyFeet N) ⟶ strands 1 := foot j strand !e
  change ((ρ_ (strands 1)).inv ≫ (strands 1 : KirbyFeet N) ◁ f ≫ maximum) ≫ g =
    bendFirst maximum ((λ_ (𝟙_ (KirbyFeet N))).inv ≫ (f ⊗ₘ g))
  calc _ = (ρ_ (strands 1)).inv ≫ (strands 1 : KirbyFeet N) ◁ f ≫ (ρ_ _).inv ≫
        (maximum ▷ 𝟙_ (KirbyFeet N) ≫ 𝟙_ (KirbyFeet N) ◁ g) ≫ (λ_ (strands 1)).hom := by
        monoidal
    _ = _ := by
        rw [← whisker_exchange, bendFirst, MonoidalCategory.tensorHom_def]
        monoidal

end FurtherNotions.KirbyPlug

end
