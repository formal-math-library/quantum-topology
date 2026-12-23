/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossedProduct.SectionsStar
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.TensorSection

/-!
# Multiplication of the sections of an exterior product by the second factor

For a pairing of twistings the sections `b` of the second twisting multiply the sections of the
target from both sides, as the operators `1 ⊗ b`.

## Main definitions

* `KTheory.CompactOperatorBundle.Pairing.mulLeft`: multiplication by `1 ⊗ b` from the left.
* `KTheory.CompactOperatorBundle.Pairing.mulRight`: multiplication by `1 ⊗ b` from the right.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1)

include hf in
/-- Two sections with the same values on products of frames are equal. -/
theorem sections_ext {c c' : τ.Sections} (h : ∀ p q, c (μ.frame p q) = c' (μ.frame p q)) : c = c' :=
  μ.section_ext hf.surjective h

include hf in
/-- The norm of a section is the least bound of its values on products of frames. -/
theorem norm_le_of_frame {c : τ.Sections} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p q, ‖c (μ.frame p q)‖ ≤ C) : ‖c‖ ≤ C :=
  (Sections.norm_le hC).2 fun r => by
    obtain ⟨p, q, u, rfl⟩ := μ.exists_act_frame_eq hf.surjective r
    rw [c.isSection.2.2.1, CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star,
      CStarRing.norm_coe_unitary_mul]
    exact h p q

include hf in
/-- The operators `1 ⊗ b` multiply the sections of the target from the left. -/
theorem exists_mulLeft : ∃ m : τ₂.Sections →L[ℂ] τ.Sections →L[ℂ] τ.Sections,
    ∀ b c p q, m b c (μ.frame p q) = μ.right (b q) * c (μ.frame p q) := by
  choose m h using fun (b : τ₂.Sections) (c : τ.Sections) =>
    (μ.exists_section_mul hf (μ.continuous_right.comp (b.isSection.1.comp continuous_snd))
      (μ.isCovariant_right b) (fun _ q => (μ.norm_right_le _).trans (b.norm_apply_le q)) c).1
  change τ₂.Sections → τ.Sections → τ.Sections at m
  change ∀ b c p q, m b c (μ.frame p q) = μ.right (b q) * c (μ.frame p q) at h
  exact ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ m
    (fun b b' c => μ.sections_ext hf fun p q => by
      simp only [Sections.add_apply, h, map_add, add_mul])
    (fun z b c => μ.sections_ext hf fun p q => by
      simp only [Sections.smul_apply, h, map_smul, smul_mul_assoc])
    (fun b c c' => μ.sections_ext hf fun p q => by simp only [Sections.add_apply, h, mul_add])
    fun z b c => μ.sections_ext hf fun p q => by
      simp only [Sections.smul_apply, h, mul_smul_comm]) 1
    fun b c => μ.norm_le_of_frame hf (by positivity) fun p q => by
      rw [LinearMap.mk₂_apply, h, one_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul ((μ.norm_right_le _).trans (b.norm_apply_le q))
        (c.norm_apply_le _) (norm_nonneg _) (norm_nonneg _)), h⟩

/-- Multiplication of the sections of the target by `1 ⊗ b` from the left. -/
def mulLeft : τ₂.Sections →L[ℂ] τ.Sections →L[ℂ] τ.Sections :=
  (μ.exists_mulLeft hf).choose

/-- The values on products of frames. -/
theorem mulLeft_frame (b : τ₂.Sections) (c : τ.Sections) (p : P₁) (q : P₂) :
    μ.mulLeft hf b c (μ.frame p q) = μ.right (b q) * c (μ.frame p q) :=
  (μ.exists_mulLeft hf).choose_spec b c p q

/-- Multiplication of the sections of the target by `1 ⊗ b` from the right. -/
def mulRight (b : τ₂.Sections) (c : τ.Sections) : τ.Sections :=
  star (μ.mulLeft hf (star b) (star c))

/-- The values on products of frames. -/
theorem mulRight_frame (b : τ₂.Sections) (c : τ.Sections) (p : P₁) (q : P₂) :
    μ.mulRight hf b c (μ.frame p q) = c (μ.frame p q) * μ.right (b q) := by
  change star (μ.mulLeft hf (star b) (star c) (μ.frame p q)) = _
  rw [mulLeft_frame, star_mul, ← μ.right_star]
  change star (star (c (μ.frame p q))) * μ.right (star (star (b q))) = _
  rw [star_star, star_star]

/-- The adjoint of a multiple from the left. -/
theorem star_mulLeft (b : τ₂.Sections) (c : τ.Sections) :
    star (μ.mulLeft hf b c) = μ.mulRight hf (star b) (star c) := by
  rw [mulRight, star_star, star_star]

/-- The adjoint of a multiple from the right. -/
theorem star_mulRight (b : τ₂.Sections) (c : τ.Sections) :
    star (μ.mulRight hf b c) = μ.mulLeft hf (star b) (star c) := by
  rw [mulRight, star_star]

/-- Products of sections from the left. -/
theorem mulLeft_mulLeft (b b' : τ₂.Sections) (c : τ.Sections) :
    μ.mulLeft hf b (μ.mulLeft hf b' c) = μ.mulLeft hf (b * b') c :=
  μ.sections_ext hf fun p q => by
    simp only [mulLeft_frame, Sections.mul_apply, map_mul, mul_assoc]

/-- Products of sections from the right. -/
theorem mulRight_mulRight (b b' : τ₂.Sections) (c : τ.Sections) :
    μ.mulRight hf b (μ.mulRight hf b' c) = μ.mulRight hf (b' * b) c :=
  μ.sections_ext hf fun p q => by
    simp only [mulRight_frame, Sections.mul_apply, map_mul, mul_assoc]

/-- Multiplication from the left commutes with products of sections of the target. -/
theorem mulLeft_mul (b : τ₂.Sections) (c c' : τ.Sections) :
    μ.mulLeft hf b (c * c') = μ.mulLeft hf b c * c' :=
  μ.sections_ext hf fun p q => by simp only [mulLeft_frame, Sections.mul_apply, mul_assoc]

/-- Multiplication from the right commutes with products of sections of the target. -/
theorem mulRight_mul (b : τ₂.Sections) (c c' : τ.Sections) :
    μ.mulRight hf b (c * c') = c * μ.mulRight hf b c' :=
  μ.sections_ext hf fun p q => by simp only [mulRight_frame, Sections.mul_apply, mul_assoc]

/-- A section of the second factor between two sections of the target. -/
theorem mulRight_mul_eq (b : τ₂.Sections) (c c' : τ.Sections) :
    μ.mulRight hf b c * c' = c * μ.mulLeft hf b c' :=
  μ.sections_ext hf fun p q => by
    simp only [mulLeft_frame, mulRight_frame, Sections.mul_apply, mul_assoc]

/-- The translate of a multiple. -/
theorem sectionsTranslate_mulLeft (g : G) (b : τ₂.Sections) (c : τ.Sections) :
    τ.sectionsTranslate g (μ.mulLeft hf b c) =
      μ.mulLeft hf (τ₂.sectionsTranslate g b) (τ.sectionsTranslate g c) :=
  μ.sections_ext hf fun p q => by
    rw [mulLeft_frame, sectionsTranslate_apply, sectionsTranslate_apply, sectionsTranslate_apply,
      ← μ.frame_smul, mulLeft_frame]

/-- The multiple of a tensor product from the left. -/
theorem mulLeft_tensorSection (b b' : τ₂.Sections) (a : τ₁.Sections) :
    μ.mulLeft hf b (μ.tensorSection hf a b') = μ.tensorSection hf a (b * b') :=
  μ.sections_ext hf fun p q => by
    rw [mulLeft_frame, tensorSection_frame, tensorSection_frame, Sections.mul_apply, map_mul,
      ← mul_assoc, ← (μ.commute_left_right _ _).eq, mul_assoc]

/-- The multiple of a tensor product from the right. -/
theorem mulRight_tensorSection (b b' : τ₂.Sections) (a : τ₁.Sections) :
    μ.mulRight hf b (μ.tensorSection hf a b') = μ.tensorSection hf a (b' * b) :=
  μ.sections_ext hf fun p q => by
    rw [mulRight_frame, tensorSection_frame, tensorSection_frame, Sections.mul_apply, map_mul,
      mul_assoc]

/-- A value of a multiple from the left is a multiple of the value. -/
theorem exists_mulLeft_apply (b : τ₂.Sections) (r : P) :
    ∃ M : H →L[ℂ] H, ∀ c : τ.Sections, μ.mulLeft hf b c r = M * c r := by
  obtain ⟨p, q, u, rfl⟩ := μ.exists_act_frame_eq hf.surjective r
  refine ⟨star (u : H →L[ℂ] H) * μ.right (b q) * u, fun c => ?_⟩
  rw [Sections.isSection _ |>.2.2.1, c.isSection.2.2.1, mulLeft_frame]
  calc star (u : H →L[ℂ] H) * (μ.right (b q) * c (μ.frame p q)) * u
      = star (u : H →L[ℂ] H) * μ.right (b q) * 1 * c (μ.frame p q) * u := by
        simp only [mul_one, mul_assoc]
    _ = _ := by
        rw [← Unitary.mul_star_self_of_mem u.2]
        simp only [mul_assoc]

end KTheory.CompactOperatorBundle.Pairing
