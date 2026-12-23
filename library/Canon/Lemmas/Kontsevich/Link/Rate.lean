/-
The rate at which the integrals of the cut-off pictures of a Morse link converge.
-/
import Canon.Lemmas.Kontsevich.Link.VariationProof
import Canon.Lemmas.Kontsevich.Link.RateVariation
import Canon.Lemmas.Kontsevich.Link.TruncRegular
import Canon.Lemmas.Kontsevich.Link.WordIntegrable
import Canon.Lemmas.Kontsevich.Invariance.Rate

/-!
# The rate of convergence of the cut-off integrals of a link picture

The picture of a Morse link is cut off at the distance `η` from its critical levels
(`LinkPicture.trunc`, `LinkPicture.truncFamily`).  In the size `η` of the cut the cut-off
pictures form a regular family, so that a linear functional of the part of degree `m` of their
integral is a continuous function of `η` which, off a finite set of sizes, has the boundary
terms of the variation as its derivative.  These are at most `C η ^ (-3/4)`, and the integrals
of the cut-offs converge to the integral of the picture as `η` decreases to zero.  Hence the
integral of the picture and that of its cut-off of size `η` differ by at most `4 C η ^ (1/4)`,
with a constant that is uniform over a compact interval of times of a family.

## Main results

* `Kontsevich.LinkInvariance.LinkPicture.apply_term`: a linear functional on the part of degree
  `m` of the integral of a link picture.
* `Kontsevich.LinkInvariance.LinkPicture.IsMorseLike.norm_apply_term_sub_le`: the rate for one
  link picture.
* `Kontsevich.LinkInvariance.LinkPictureFamily.IsMorseLikeOn.exists_rate`: the rate along a
  family.
-/

open MeasureTheory ChordDiagram Set Filter Topology

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-! ### The part of degree `m` of the integral under a linear functional -/

/-- A linear functional on the part of degree `m` of the integral of a picture: the sum over the
words of the sign times the iterated integral times the value on the class of the diagram. -/
theorem LinkPicture.apply_term (M : LinkPicture k) (m : ℕ) (ℓ : ReducedSpace ℂ k →ₗ[ℂ] ℂ) :
    ℓ (M.term m) = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
      ∑ w : Fin m → Fin M.c × Fin M.c,
        if ∀ j, (w j).1 < (w j).2 then
          ((wordSign M.up w : ℤ) : ℂ) * M.wordIntegral w *
            ℓ (ReducedSpace.of ℂ (wordDiagram M.up M.comp M.rank w))
        else 0 := by
  unfold LinkPicture.term
  rw [map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [map_smul, smul_eq_mul]
  · rw [map_zero]

/-! ### The rate -/

theorem LinkPicture.IsMorseLike.norm_apply_term_sub_le {M : LinkPicture k} (hM : M.IsMorseLike)
    (m : ℕ)
    (ℓ : ReducedSpace ℂ k →ₗ[ℂ] ℂ) {C η₀ : ℝ} (hR : M.truncFamily.IsRegularOn (Ioo 0 η₀))
    {T : Set ℝ} (hT : T.Countable)
    (hO : ∀ η ∈ Ioo 0 η₀, η ∉ T →
      ∃ ε > 0, M.truncFamily.HasConstantOrderOn (Ioo (η - ε) (η + ε)))
    (hC : ∀ η ∈ Ioo 0 η₀, ‖ℓ (M.truncFamily.termVariation m η)‖ ≤ C * η ^ (-(3 / 4) : ℝ))
    {η : ℝ} (hη : η ∈ Ioo 0 η₀) :
    ‖ℓ (M.term m) - ℓ ((M.truncFamily.pic η).term m)‖ ≤ 4 * C * η ^ (1 / 4 : ℝ) := by
  have hg : ∀ ξ, ℓ ((M.truncFamily.pic ξ).term m) =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m * ∑ w : Fin m → Fin M.c × Fin M.c,
        if ∀ j, (w j).1 < (w j).2 then
          ((wordSign M.up w : ℤ) : ℂ) * (M.truncFamily.pic ξ).wordIntegral w *
            ℓ (ReducedSpace.of ℂ (wordDiagram M.up M.comp M.rank w))
        else 0 := fun ξ => (M.truncFamily.pic ξ).apply_term m ℓ
  -- the value of the functional is continuous in the size of the cut
  have hc : ContinuousOn (fun ξ => ℓ ((M.truncFamily.pic ξ).term m)) (Ioo 0 η₀) := by
    simp only [hg]
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun w _ => ?_)
    by_cases hw : ∀ j, (w j).1 < (w j).2
    · simp only [if_pos hw]
      exact (continuousOn_const.mul (hR.continuousOn_wordIntegral isOpen_Ioo w)).mul
        continuousOn_const
    · simp only [if_neg hw]
      exact continuousOn_const
  -- off the countable set it has the boundary terms as its derivative
  have hd : ∀ s ∈ Ioo 0 η₀, s ∉ T →
      HasDerivAt (fun ξ => ℓ ((M.truncFamily.pic ξ).term m))
        (ℓ (M.truncFamily.termVariation m s)) s := by
    intro s hs hsT
    obtain ⟨ε, hε, hord⟩ := hO s hs hsT
    have hU : IsOpen (Ioo (s - ε) (s + ε) ∩ Ioo 0 η₀) := isOpen_Ioo.inter isOpen_Ioo
    exact M.truncFamily.hasDerivAt_term hM.mem_order hM.nodup_order hU
      (hR.mono inter_subset_right) (hord.mono inter_subset_left) m ℓ
      ⟨⟨by linarith, by linarith⟩, hs⟩
  -- and it converges to the value on the integral of the picture
  have hlim : Tendsto (fun ξ => ℓ ((M.truncFamily.pic ξ).term m)) (𝓝[>] 0)
      (𝓝 (ℓ (M.term m))) := by
    rw [M.apply_term m ℓ]
    simp only [hg]
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun w _ => ?_)
    by_cases hw : ∀ j, (w j).1 < (w j).2
    · simp only [if_pos hw]
      by_cases hD : (wordDiagram M.up M.comp M.rank w).HasIsolatedChord
      · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, map_zero]
        simp only [mul_zero]
        exact tendsto_const_nhds
      · exact ((hM.tendsto_wordIntegral_trunc w hw hD).const_mul _).mul_const _
    · simp only [if_neg hw]
      exact tendsto_const_nhds
  exact norm_sub_le_of_norm_deriv_le_rpow_of_tendsto hT hc hd hC hlim hη.1 hη.2

/-- The integral of a picture of a Morse knot differs from the integral of its cut-off by
at most `C η ^ (1/4)`, uniformly over a compact interval of times. -/
theorem LinkPictureFamily.IsMorseLikeOn.exists_rate {F : LinkPictureFamily k} {Λ : Set ℝ}
    (hΛ : IsOpen Λ)
    (h : F.IsMorseLikeOn Λ) {a b : ℝ} (hΛab : Icc a b ⊆ Λ) (m : ℕ)
    (ℓ : ReducedSpace ℂ k →ₗ[ℂ] ℂ) :
    ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ u ∈ Icc a b, ∀ η ∈ Ioo 0 η₀,
      ‖ℓ ((F.pic u).term m) - ℓ (((F.trunc η).pic u).term m)‖ ≤ C * η ^ (1 / 4 : ℝ) := by
  obtain ⟨C, η₁, hη₁, hC⟩ := h.exists_norm_termVariation_truncFamily_le hΛ hΛab m ℓ
  obtain ⟨η₂, hη₂, hreg⟩ := h.exists_isRegularOn_truncFamily
  refine ⟨4 * C, min η₁ η₂, lt_min hη₁ hη₂, fun u hu η hη => ?_⟩
  obtain ⟨hR, T, hT⟩ := hreg u (hΛab hu)
  have hsub₁ : Ioo 0 (min η₁ η₂) ⊆ Ioo 0 η₁ := Ioo_subset_Ioo_right (min_le_left _ _)
  have hsub₂ : Ioo 0 (min η₁ η₂) ⊆ Ioo 0 η₂ := Ioo_subset_Ioo_right (min_le_right _ _)
  exact (h.pic (hΛab hu)).norm_apply_term_sub_le m ℓ (hR.mono hsub₂) T.countable_toSet
    (fun s hs hsT => hT s (hsub₂ hs) hsT) (fun s hs => hC u hu s (hsub₁ hs)) hη

end LinkInvariance

end Kontsevich

end
