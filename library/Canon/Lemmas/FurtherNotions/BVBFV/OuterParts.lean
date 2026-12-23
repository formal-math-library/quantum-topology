/-
The boundary of a glued manifold and its fields, in terms of the pieces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Restriction

/-!
# The boundary fields of a glued manifold

The boundary of the glued manifold consists of the boundaries of the pieces without the seam, so
its fields are those of the first piece off the seam and those of the second off the seam.

## Main results

* `FurtherNotions.GluedState.image_outer_aPart`, `FurtherNotions.GluedState.image_outer_bPart`
* `FurtherNotions.GluedState.exists_outerEquiv`: a field on a part is a pair of fields on the pieces.
-/

open scoped Manifold ContDiff
open Manifold Module Set Function
open BVBFV BVBFV.BoundaryGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.GluedState

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The `A`-part of the glued manifold is that of the first piece and that of the second without
the seam. -/
theorem image_outer_aPart :
    G.outer '' P.aPart = Sum.inl '' P₁.aPart ∪ Sum.inr '' (P₂.aPart \ range G.seam₂) := by
  rw [G.outer_spec.2.2.2.2, image_preimage_eq_inter_range, G.outer_spec.2.2.1]
  ext (y | y)
  · have : y ∈ P₁.aPart → y ∉ range G.seam₁ := fun h h' => G.seam₁_spec.2.2.2.2 h' h
    simpa using fun h => by simpa using this h
  · simp

/-- The `B`-part of the glued manifold is that of the first piece without the seam and that of the
second. -/
theorem image_outer_bPart :
    G.outer '' P.bPart = Sum.inl '' (P₁.bPart \ range G.seam₁) ∪ Sum.inr '' P₂.bPart := by
  have h : P.bPart = G.outer ⁻¹' (Sum.inl '' P₁.bPart ∪ Sum.inr '' P₂.bPart) := by
    show P.aPartᶜ = _
    rw [G.outer_spec.2.2.2.2, ← preimage_compl]
    refine congrArg _ ?_
    ext (y | y) <;> simp [PolarisedManifold.bPart]
  rw [h, image_preimage_eq_inter_range, G.outer_spec.2.2.1]
  ext (y | y)
  · simp
  · have : y ∈ P₂.bPart → y ∉ range G.seam₂ := fun h h' => h (G.seam₂_spec.2.2.2.2 h')
    simpa using fun h => by simpa using this h

/-- Smooth forms on two manifolds give one on their disjoint union. -/
theorem isSmoothForm_sumForm {q : ℕ} {β₁ : (x : P₁.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    {β₂ : (x : P₂.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} (h₁ : IsSmoothForm (𝓡 n) β₁)
    (h₂ : IsSmoothForm (𝓡 n) β₂) : IsSmoothForm (𝓡 n) (sumForm β₁ β₂) := by
  have hl : ∀ x : P₁.N, Bijective (mfderiv (𝓡 n) (𝓡 n) (@Sum.inl P₁.N P₂.N) x) := fun x => by
    rw [mfderiv_sumInl (M := P₁.N) (M' := P₂.N) (p := Sum.inl x)]
    exact bijective_id
  have hr : ∀ x : P₂.N, Bijective (mfderiv (𝓡 n) (𝓡 n) (@Sum.inr P₁.N P₂.N) x) := fun x => by
    rw [mfderiv_sumInr (M := P₁.N) (M' := P₂.N) (q' := x)]
    exact bijective_id
  obtain ⟨η₁, s₁, z₁, e₁⟩ := exists_isSmoothForm_pullback_eq_of_injective
    (ContMDiff.inl (M := P₁.N) (M' := P₂.N)) Sum.inl_injective hl isClosed_range_inl h₁
  obtain ⟨η₂, s₂, z₂, e₂⟩ := exists_isSmoothForm_pullback_eq_of_injective
    (ContMDiff.inr (M := P₁.N) (M' := P₂.N)) Sum.inr_injective hr isClosed_range_inr h₂
  have h : sumForm β₁ β₂ = η₁ + η₂ := by
    rw [← sumForm_pullback (η₁ + η₂), pullback_add, pullback_add, e₁, e₂,
      show pullback (𝓡 n) (𝓡 n) Sum.inl η₂ = 0 from funext fun x =>
        BoundaryKernel.pullback_eq_zero_apply (z₂ _ (by simp)),
      show pullback (𝓡 n) (𝓡 n) Sum.inr η₁ = 0 from funext fun x =>
        BoundaryKernel.pullback_eq_zero_apply (z₁ _ (by simp)), add_zero, zero_add]
  exact h ▸ s₁.add s₂

variable {G} {s : Set P.N} {s₁ : Set P₁.N} {s₂ : Set P₂.N}

/-- **Fields on a part of the glued boundary**: they are the pairs of fields on the two parts of the
boundaries of the pieces that it consists of. -/
theorem bijective_restrict (h : G.outer '' s = Sum.inl '' s₁ ∪ Sum.inr '' s₂)
    (h₁ : ∀ w y, G.outer w = Sum.inl y → w ∈ s → y ∈ s₁)
    (h₂ : ∀ w y, G.outer w = Sum.inr y → w ∈ s → y ∈ s₂) (q : ℕ) :
    Bijective ((G.restrictLeft h₁ q).prod (G.restrictRight h₂ q)) := by
  constructor
  · refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun α hα => Subtype.ext ?_)
    have hα₁ : G.restrictLeft h₁ q α = 0 := congrArg Prod.fst hα
    have hα₂ : G.restrictRight h₂ q α = 0 := congrArg Prod.snd hα
    rw [(G.restrict_spec h₁ h₂ α).2, hα₁, hα₂]
    refine funext fun y => BoundaryKernel.pullback_eq_zero_apply ?_
    rcases G.outer y with z | z <;> rfl
  · rintro ⟨α₁, α₂⟩
    have hmem : ∀ y, (∀ w, G.outer y = Sum.inl w → w ∈ s₁ → y ∈ s) ∧
        ∀ w, G.outer y = Sum.inr w → w ∈ s₂ → y ∈ s := fun y => by
      constructor <;> intro w hw hws
      · obtain ⟨y', hy', he⟩ := h.ge (Or.inl ⟨w, hws, rfl⟩)
        exact G.outer_spec.2.1 (he.trans hw.symm) ▸ hy'
      · obtain ⟨y', hy', he⟩ := h.ge (Or.inr ⟨w, hws, rfl⟩)
        exact G.outer_spec.2.1 (he.trans hw.symm) ▸ hy'
    let α : formsOn P s q := ⟨pullback (𝓡 n) (𝓡 n) G.outer (sumForm α₁.1 α₂.1),
      (isSmoothForm_sumForm α₁.2.1 α₂.2.1).pullback G.outer_spec.1, fun y hy =>
        BoundaryKernel.pullback_eq_zero_apply (by
          rcases ho : G.outer y with w | w
          · exact α₁.2.2 w fun hw => hy ((hmem y).1 w ho hw)
          · exact α₂.2.2 w fun hw => hy ((hmem y).2 w ho hw))⟩
    have h0 : ∀ p, α₁.1 (G.seam₁ p) = 0 ∧ α₂.1 (G.seam₂ p) = 0 := fun p =>
      ⟨α₁.2.2 _ fun hp => G.inl_seam₁_notMem_range_outer p
        ((image_subset_range _ _) (h.ge (Or.inl ⟨_, hp, rfl⟩))),
      α₂.2.2 _ fun hp => G.inr_seam₂_notMem_range_outer p
        ((image_subset_range _ _) (h.ge (Or.inr ⟨_, hp, rfl⟩)))⟩
    obtain ⟨hu₁, hu₂⟩ := G.restrict_unique h₁ h₂ α α₁ α₂ h0 rfl
    exact ⟨α, Prod.ext hu₁.symm hu₂.symm⟩

variable (G) in
/-- **The fields of one kind on the glued boundary** are the pairs of fields on the parts of the
boundaries of the pieces, each field being the pullback of the pair. -/
theorem exists_outerEquiv (h : G.outer '' s = Sum.inl '' s₁ ∪ Sum.inr '' s₂) (q : ℕ) :
    ∃ e : formsOn P s q ≃ₗ[ℝ] formsOn P₁ s₁ q × formsOn P₂ s₂ q,
      ∀ α, α.1 = pullback (𝓡 n) (𝓡 n) G.outer (sumForm (e α).1.1 (e α).2.1) := by
  have h₁ : ∀ w y, G.outer w = Sum.inl y → w ∈ s → y ∈ s₁ := fun w y hw hs => by
    simpa using h.le ⟨w, hs, hw⟩
  have h₂ : ∀ w y, G.outer w = Sum.inr y → w ∈ s → y ∈ s₂ := fun w y hw hs => by
    simpa using h.le ⟨w, hs, hw⟩
  exact ⟨LinearEquiv.ofBijective _ (bijective_restrict h h₁ h₂ q),
    fun α => (G.restrict_spec h₁ h₂ α).2⟩

end FurtherNotions.GluedState
