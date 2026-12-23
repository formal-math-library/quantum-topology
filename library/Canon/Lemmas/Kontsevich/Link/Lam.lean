/-
The variation in the time of the integral of the cut-off family of a family of link pictures.
-/
import Canon.Lemmas.Kontsevich.Link.TimeVariation
import Canon.Lemmas.Kontsevich.Link.TruncRegular
import Canon.Lemmas.Kontsevich.Link.VariationProof
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The integral of the cut-off family of link pictures between two times

Along a family of pictures of Morse links whose critical levels are pairwise different at the
times of a compact interval, the part of degree `m` of the integral of the family cut off at the
size `η` changes between two times of the interval by at most a constant times `η ^ (1 / 4)`:
the derivative in the time consists of the boundary terms of the variation, which are that
small, and the mean value inequality bounds the change.
-/

open ChordDiagram Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-- While the critical levels of a family of pictures of Morse links are pairwise different at
the times of a compact interval, the part of degree `m` of the integral of the family cut off
at the size `η` changes between the two ends of the interval by at most a constant times
`η ^ (1 / 4)`, for all small `η`. -/
theorem LinkPictureFamily.IsMorseLikeOn.exists_lam {F : LinkPictureFamily k} {Λ : Set ℝ}
    (hΛ : IsOpen Λ)
    (h : F.IsMorseLikeOn Λ) {a b : ℝ} (hab : a ≤ b) (hΛab : Icc a b ⊆ Λ)
    (hs : ∀ u ∈ Icc a b, F.IsStrictAt u) (m : ℕ) (ℓ : ReducedSpace ℂ k →ₗ[ℂ] ℂ) :
    ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
      ‖ℓ (((F.trunc η).pic b).term m) - ℓ (((F.trunc η).pic a).term m)‖ ≤ C * η ^ (1 / 4 : ℝ) := by
  obtain ⟨η₁, a', b', hη₁, ha', hb', -, hreg⟩ :=
    h.exists_hasConstantOrderOn_trunc hΛ hab hΛab hs
  obtain ⟨C, η₂, hη₂, hC⟩ := h.exists_norm_termVariation_trunc_le hΛ hab hΛab hs m ℓ
  refine ⟨C * (b - a), min η₁ η₂, lt_min hη₁ hη₂, fun η hη => ?_⟩
  have hη₁' : η ∈ Ioo 0 η₁ := ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  have hη₂' : η ∈ Ioo 0 η₂ := ⟨hη.1, hη.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hr, ho⟩ := hreg η hη₁'
  have hsub : Icc a b ⊆ Ioo a' b' := fun u hu => ⟨ha'.trans_le hu.1, hu.2.trans_lt hb'⟩
  have hderiv : ∀ u ∈ Icc a b,
      HasDerivWithinAt (fun x => ℓ (((F.trunc η).pic x).term m))
        (ℓ ((F.trunc η).termVariation m u)) (Icc a b) u := fun u hu =>
    ((F.trunc η).hasDerivAt_term h.mem_order h.nodup_order isOpen_Ioo hr ho m ℓ
      (hsub hu)).hasDerivWithinAt
  have key := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun u hu => hC η hη₂' u hu) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at key
  calc ‖ℓ (((F.trunc η).pic b).term m) - ℓ (((F.trunc η).pic a).term m)‖
      ≤ C * η ^ (1 / 4 : ℝ) * (b - a) := key
    _ = C * (b - a) * η ^ (1 / 4 : ℝ) := by ring

end LinkInvariance

end Kontsevich

end
