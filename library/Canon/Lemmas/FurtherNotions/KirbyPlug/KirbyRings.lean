/-
Dotted unknots are rings in the category of Kirby tangles and in its linearisation.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.RingNaturality
import Canon.Lemmas.FurtherNotions.KirbyPlug.Rings
import Canon.Lemmas.FurtherNotions.KirbyValue.LinearRibbon
import Canon.Lemmas.FurtherNotions.KirbyValue.RibbonStructure

/-!
# The rings of Kirby tangles

A dotted unknot around a bundle of strands of a Kirby tangle is a ring in the sense of
`FurtherNotions.KirbyPlug.Rings`.  The rings of a ribbon category are rings in the category of formal
linear combinations of its morphisms.

## Main definitions

* `FurtherNotions.KirbyPlug.kirbyRings`: the rings of Kirby tangles.
* `FurtherNotions.KirbyPlug.Rings.linear`: the rings of a category, in its linearisation.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace FurtherNotions.KirbyPlug

section Kirby

open Kirby Kirby.KirbyTangleCat

attribute [local instance] KirbyValue.rightRigidCategory

/-- Every strand passes freely round a bundle in a dotted unknot. -/
theorem isTransparent_ringAt (A : KirbyTangleCat) : IsTransparent (ringAt A) := fun Z => by
  rw [BraidedCategory.braiding_naturality_left_assoc, KirbyHandles.ringAt_comp_braiding,
    BraidedCategory.braiding_inv_naturality_right, Iso.hom_inv_id_assoc]

/-- A dotted unknot may be moved along its bundle of strands over a minimum. -/
theorem coevaluation_ringAt (A : KirbyTangleCat) :
    η_ A Aᘁ ≫ ringAt A ▷ Aᘁ = η_ A Aᘁ ≫ A ◁ ringAt Aᘁ := by
  have h : η_ A Aᘁ = cupAt A := bundlePairing_coevaluation A
  rw [h]
  exact ringAt_turn_cup A

/-- Dotted unknots are rings in the category of Kirby tangles. -/
def kirbyRings : Rings KirbyValue.twist where
  ring := ringAt
  naturality f := (KirbyHandles.ringAt_naturality f).symm
  coevaluation := coevaluation_ringAt
  isTransparent := isTransparent_ringAt
  comp_twist := KirbyHandles.ringAt_comp_bundleTwist true
  comp_ring := KirbyHandles.ringAt_comp_ringAt

end Kirby

open LinearRibbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory

variable (k : Type w) [CommRing k] (R : Rings θ)
include R

/-- In the linearisation a ring may pass every morphism of the given category. -/
theorem Rings.naturality_of {X Y : C} (f : Free.of k X ⟶ Free.of k Y) :
    f ≫ of k (R.ring Y) = of k (R.ring X) ≫ f := by
  have h := extend_comp_of (k := k) (fun g : X ⟶ Y => g) (fun g => g) (R.ring Y) (R.ring X)
    (fun g => R.naturality g) f
  rwa [extend_id] at h

/-- The rings of a ribbon category, in the category of linear combinations of its morphisms. -/
noncomputable def Rings.linear : Rings (twist k θ) where
  ring X := (Free.embedding k C).map (R.ring (un X))
  naturality f := R.naturality_of (C := C) k f
  coevaluation X := by
    have h := congrArg (of k) (R.coevaluation (un X))
    simp only [of_comp, ← whiskerLeft_of, ← of_whiskerRight] at h
    exact h
  isTransparent X Y := by
    have h := congrArg (of k) (R.isTransparent (un X) (un Y))
    simp only [of_comp, ← of_whiskerRight] at h
    exact h
  comp_twist X := by
    have h := congrArg (of k) (R.comp_twist (un X))
    simp only [of_comp] at h
    exact h
  comp_ring X Y := by
    have h := congrArg (of k) (R.comp_ring (un X) (un Y))
    simp only [of_comp, ← whiskerLeft_of, tensorHom_def, ← of_whiskerRight] at h
    exact h

end FurtherNotions.KirbyPlug
