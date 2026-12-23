/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CanonicalRank
import Canon.Lemmas.FurtherTheory.GraphHQFT.KinkPresentation

/-!
# The value of the surgery formula on a kink

The surgery formula has one value for the sphere, whether it is presented without a link or by
surgery on an unknot with framing `-1`.

## Main results

* `FurtherTheory.GraphHQFT.value_kink`: the formula gives `Δ⁻² Δ₋ = Δ⁻¹` for the kink.
-/

open CategoryTheory TensorCat DefectTQFT HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- Drawn as surgery on the kink, the sphere has the value `Δ⁻² Δ₋ = Δ⁻¹`. -/
theorem value_kink (hS : IsAnomalyFree S) {n : G → ℕ} {J : ∀ a, Fin (n a) → C}
    (hJ : S.grading.IsRepresentativeSet k n J) :
    (PlainPresentation.kink φ).toSurgeryPresentation.value
      (P := .ofXCobordism S φ (SphereCobordism.xCobordism x)) (PlainPresentation.kink φ).drawing
        hS hJ = hS.canonicalRank⁻¹ := by
  refine (congrArg (_ * ·) ((colourSum_kink φ _ hJ).trans
    (hS.neutralGaussSum_eq_canonicalRank (hJ.isRepresentativeSimples 1) false))).trans ?_
  change hS.canonicalRank ^ (-(1 : ℤ) - 1) * _ = _
  rcases eq_or_ne hS.canonicalRank 0 with h | h
  · rw [h, mul_zero, inv_zero]
  · rw [zpow_sub_one₀ h, zpow_neg_one, inv_mul_cancel_right₀ h]

end FurtherTheory.GraphHQFT

end
