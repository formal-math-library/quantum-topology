/-
The category of Kirby tangles is a ribbon category.
-/
import Canon.Lemmas.Kirby.Handlebody.Twist
import Canon.Lemmas.Kirby.Handlebody.SlideCancel
import Canon.Lemmas.Pivotal.CurlRibbon
import Canon.TensorCat.Ribbon

/-!
# The ribbon structure of Kirby tangles

A bundle of strands is its own dual by nested minima and maxima.  The curl of a bundle is natural:
it passes crossings, maxima, minima and dotted unknots.  So Kirby tangles form a ribbon category.

## Main definitions

* `FurtherNotions.KirbyValue.rightRigidCategory`: every bundle is its own dual.
* `FurtherNotions.KirbyValue.twist`: the curls of bundles.

## Main results

* `FurtherNotions.KirbyValue.isRibbon_twist`: the curls are a ribbon structure.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherNotions.KirbyValue

open Kirby Kirby.KirbyTangleCat

attribute [local instance] strandPairing

/-- Every bundle is its own dual, by nested minima and maxima. -/
@[reducible] def rightRigidCategory : RightRigidCategory KirbyTangleCat where
  rightDual A := { rightDual := A, exact := bundlePairing A }

/-- The curl of two bundles side by side is their double crossing followed by the curls of both. -/
theorem bundleTwist_tensor_true (A B : KirbyTangleCat) : bundleTwist true (A ⊗ B) =
    (β_ A B).hom ≫ (β_ B A).hom ≫ (bundleTwist true A ⊗ₘ bundleTwist true B) := by
  rw [bundleTwist_tensor, ← signedBraiding_omega]
  change _ ≫ (β_ A B).hom ≫ (β_ B A).hom = _
  simp

/-- The curl of the bundle of one strand is the curl of the strand. -/
theorem bundleTwist_true_strand : bundleTwist true strand = Curl.curlRight strand :=
  bundleTwist_strand true

section

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  [ExactPairing X X] (hX : Curl.curlRight X = Curl.curlLeft X)
include hX

/-- A double crossing and two curls above a minimum cancel. -/
theorem coevaluation_monodromy_curl : η_ X X ≫ (β_ X X).hom ≫ (β_ X X).hom ≫
    (Curl.curlRight X ⊗ₘ Curl.curlRight X) = η_ X X := by
  have h := Curl.coevaluation_braiding_curl hX
  rw [tensorHom_def, ← BraidedCategory.braiding_naturality_right_assoc,
    ← BraidedCategory.braiding_naturality_left, whisker_exchange_assoc, reassoc_of% h,
    BraidedCategory.braiding_naturality_right, h]

/-- A double crossing and two curls below a maximum cancel. -/
theorem monodromy_curl_evaluation : (β_ X X).hom ≫ (β_ X X).hom ≫
    (Curl.curlRight X ⊗ₘ Curl.curlRight X) ≫ ε_ X X = ε_ X X := by
  have h := Curl.braiding_curl_evaluation hX
  rw [tensorHom_def', Category.assoc, ← BraidedCategory.braiding_naturality_left_assoc, h, h]

end

/-- The curl of a bundle passes everything. -/
theorem homMk_comp_bundleTwist {a b : ℕ} (f : KirbyDiagram a b) :
    homMk f ≫ bundleTwist true ⟨b⟩ = bundleTwist true ⟨a⟩ ≫ homMk f := by
  induction f with
  | id a => rw [homMk_id, Category.id_comp, Category.comp_id]
  | comp f g hf hg => rw [homMk_comp, Category.assoc, hg, reassoc_of% hf]
  | @tensor a b c d f g hf hg =>
    change (homMk f ⊗ₘ homMk g) ≫ bundleTwist true ((KirbyTangleCat.mk b) ⊗ (KirbyTangleCat.mk d)) =
      bundleTwist true ((KirbyTangleCat.mk a) ⊗ (KirbyTangleCat.mk c)) ≫ (homMk f ⊗ₘ homMk g)
    rw [bundleTwist_tensor_true, bundleTwist_tensor_true]
    simp [hf, hg]
  | crossing a b =>
    change (β_ (KirbyTangleCat.mk a) (KirbyTangleCat.mk b)).hom ≫
      bundleTwist true ((KirbyTangleCat.mk b) ⊗ (KirbyTangleCat.mk a)) =
        bundleTwist true ((KirbyTangleCat.mk a) ⊗ (KirbyTangleCat.mk b)) ≫
          (β_ (KirbyTangleCat.mk a) (KirbyTangleCat.mk b)).hom
    rw [bundleTwist_tensor_true, bundleTwist_tensor_true]
    simp
  | crossingInv a b =>
    change (β_ (KirbyTangleCat.mk a) (KirbyTangleCat.mk b)).inv ≫
      bundleTwist true ((KirbyTangleCat.mk a) ⊗ (KirbyTangleCat.mk b)) =
        bundleTwist true ((KirbyTangleCat.mk b) ⊗ (KirbyTangleCat.mk a)) ≫
          (β_ (KirbyTangleCat.mk a) (KirbyTangleCat.mk b)).inv
    rw [bundleTwist_tensor_true, bundleTwist_tensor_true]
    simp
  | cup =>
    change cupOne ≫ bundleTwist true (strand ⊗ strand) =
      bundleTwist true (𝟙_ KirbyTangleCat) ≫ cupOne
    rw [bundleTwist_tensor_true, bundleTwist_unit, Category.id_comp, bundleTwist_true_strand]
    exact coevaluation_monodromy_curl curlRight_eq_curlLeft
  | cap =>
    change capOne ≫ bundleTwist true (𝟙_ KirbyTangleCat) =
      bundleTwist true (strand ⊗ strand) ≫ capOne
    rw [bundleTwist_tensor_true, bundleTwist_unit, Category.comp_id, bundleTwist_true_strand,
      Category.assoc, Category.assoc]
    exact (monodromy_curl_evaluation curlRight_eq_curlLeft).symm
  | ring n => exact (isRingNatural_bundleTwist true ⟨n⟩).ringAt_comm

/-- The curls of bundles. -/
def twist : 𝟭 KirbyTangleCat ≅ 𝟭 KirbyTangleCat :=
  NatIso.ofComponents
    (fun A => ⟨bundleTwist true A, bundleTwist false A, bundleTwist_comp true A,
      bundleTwist_comp false A⟩) fun {A B} f => by
    obtain ⟨f, rfl⟩ := homMk_surjective f
    exact homMk_comp_bundleTwist f

/-- The twist of an object is the curl of its bundle. -/
theorem twist_hom_app (A : KirbyTangleCat) : twist.hom.app A = bundleTwist true A :=
  rfl

/-- The curls of bundles are a twist: over a tensor product the double crossing comes in. -/
theorem isTwist_twist : TensorCat.IsTwist twist :=
  bundleTwist_tensor_true

/-- Kirby tangles form a ribbon category, for any choice of duals. -/
theorem isRibbon_twist [RightRigidCategory KirbyTangleCat] : TensorCat.IsRibbon twist := by
  have key : ∀ n : ℕ, Pivotal.rightMate (KirbyTangleCat.mk n) (KirbyTangleCat.mk n)ᘁ
      (KirbyTangleCat.mk n) (KirbyTangleCat.mk n)ᘁ (twist.hom.app (KirbyTangleCat.mk n)) =
        twist.hom.app (KirbyTangleCat.mk n)ᘁ := by
    intro n
    induction n with
    | zero => exact isTwist_twist.rightMate_app_unit _
    | succ n ih =>
      refine isTwist_twist.rightMate_app_tensor_rightDual (X := KirbyTangleCat.mk n) (Y := strand)
        ih (TensorCat.rightMate_twist_of_rightMate_twist strand strand _ ?_)
      apply Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := strand) (X' := strand)
      rw [Pivotal.rightMate_evaluation, twist_hom_app, bundleTwist_true_strand]
      exact (Curl.curl_turn curlRight_eq_curlLeft).symm
  exact ⟨isTwist_twist, fun A => key A.ends⟩

end FurtherNotions.KirbyValue
