/-
An arc of a surface which contains two banded points.
-/
import Canon.Lemmas.Manifold.SlideAlongArc
import Canon.WRT.BandedPoints

/-!
# Two banded points on one arc

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsWideInterval`: an arc with two banded points on its left and right
  quarters.

## Main statements

* `FurtherTheorems.GraphLikeBasis.IsWideInterval.exists_slide`: the surface can be slid along the arc.
-/

open scoped Manifold ContDiff
open Function Manifold Set WRT BordismB

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {P : BandedPoints S} {i₁ i₂ : Fin P.count}
  {γ : ℝ → S.surface.carrier}

variable (P i₁ i₂ γ) in
/-- The arc `γ` is a **wide interval** for the banded points `i₁` and `i₂` of `P`: they lie on its
left and right quarters, and the other banded points do not meet it. -/
structure IsWideInterval : Prop where
  /-- The curve is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ
  /-- Its velocity vanishes nowhere. -/
  mfderiv_ne_zero : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0
  /-- The arc is embedded. -/
  injOn : InjOn γ (Icc (-1) 1)
  /-- The first point lies on the left. -/
  left : ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i₁ t = γ ((t - 2) / 4)
  /-- The second point lies on the right. -/
  right : ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i₂ t = γ ((t + 2) / 4)
  /-- The other points lie off the arc. -/
  off : ∀ i, i ≠ i₁ → i ≠ i₂ → ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∉ γ '' Icc (-1) 1

/-- The two points of a wide interval are different. -/
theorem IsWideInterval.ne (h : IsWideInterval P i₁ i₂ γ) : i₁ ≠ i₂ := fun e => by
  have h1 := h.left 0 (by norm_num)
  subst e
  have h2 := h.injOn (by norm_num) (by norm_num) (h1.symm.trans (h.right 0 (by norm_num)))
  norm_num at h2

/-- **A slide along a wide interval** moves the surface by an increasing map of the arc, and fixes
the other banded points. -/
theorem IsWideInterval.exists_slide (h : IsWideInterval P i₁ i₂ γ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ t, 0 < deriv φ t) (hφ₀ : φ (-1) = -1) (hφ₁ : φ 1 = 1) :
    ∃ D : ℝ → S.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S.surface.carrier => D q.1 q.2) ∧
      (∀ x, D 0 x = x) ∧
      (∀ s, ∀ t ∈ Icc (-1 : ℝ) 1,
        D s (γ t) = γ (SlideAlongArc.slide φ (Real.smoothTransition s) t)) ∧
      ∀ i, i ≠ i₁ → i ≠ i₂ → ∀ s, ∀ t ∈ Icc (-1 : ℝ) 1,
        D s (P.interval i t) = P.interval i t := by
  let arc : {i // i ≠ i₂} → ℝ → S.surface.carrier := fun i => update P.interval i₁ γ i.1
  let ψ : {i // i ≠ i₂} → ℝ → ℝ := fun i => update (fun _ => id) i₁ φ i.1
  have arc₁ : ∀ i : {i // i ≠ i₂}, i.1 = i₁ → arc i = γ ∧ ψ i = φ := fun i hi => by
    simp only [arc, ψ, hi, update_self, and_self]
  have arc₂ : ∀ i : {i // i ≠ i₂}, i.1 ≠ i₁ → arc i = P.interval i ∧ ψ i = id := fun i hi => by
    simp only [arc, ψ, update_of_ne hi, and_self]
  have hv : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t ≠ 0 :=
    fun t ht => by
      rw [mfderivWithin_eq_mfderiv
        ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).uniqueMDiffOn t ht)
        ((h.contMDiff t).mdifferentiableAt (by simp))]
      exact h.mfderiv_ne_zero t
  obtain ⟨D, hD, hD0, -, hslide⟩ := exists_diffeotopy_slide (γ := arc) (φ := ψ) (I := 𝓡 2)
    (fun i => by
      by_cases hi : i.1 = i₁
      exacts [(arc₁ i hi).1 ▸ h.contMDiff.contMDiffOn, (arc₂ i hi).1 ▸ P.contMDiffOn_interval _])
    (fun i => by
      by_cases hi : i.1 = i₁
      exacts [(arc₁ i hi).1 ▸ hv, (arc₂ i hi).1 ▸ P.mfderivWithin_interval_ne_zero _])
    (fun i k t ht s hs e => by
      by_cases hi : i.1 = i₁ <;> by_cases hk : k.1 = i₁
      · rw [(arc₁ i hi).1, (arc₁ k hk).1] at e
        exact ⟨Subtype.ext (hi.trans hk.symm), h.injOn ht hs e⟩
      · rw [(arc₁ i hi).1, (arc₂ k hk).1] at e
        exact (h.off _ hk k.2 s hs ⟨t, ht, e⟩).elim
      · rw [(arc₂ i hi).1, (arc₁ k hk).1] at e
        exact (h.off _ hi i.2 t ht ⟨s, hs, e.symm⟩).elim
      · rw [(arc₂ i hi).1, (arc₂ k hk).1] at e
        exact (P.interval_injective _ _ t ht s hs e).imp_left Subtype.ext)
    (fun i => by
      by_cases hi : i.1 = i₁
      exacts [(arc₁ i hi).2 ▸ hφ, (arc₂ i hi).2 ▸ contDiff_id])
    (fun i t _ => by
      by_cases hi : i.1 = i₁
      exacts [(arc₁ i hi).2 ▸ hφ' t, (arc₂ i hi).2 ▸ by simp])
    (fun i => by
      by_cases hi : i.1 = i₁
      exacts [(arc₁ i hi).2 ▸ hφ₀, (arc₂ i hi).2 ▸ rfl])
    (fun i => by
      by_cases hi : i.1 = i₁
      exacts [(arc₁ i hi).2 ▸ hφ₁, (arc₂ i hi).2 ▸ rfl])
  refine ⟨D, hD, hD0, fun s t ht => ?_, fun i hi₁ hi₂ s t ht => ?_⟩
  · have := hslide ⟨i₁, h.ne⟩ s t ht
    rwa [(arc₁ ⟨i₁, h.ne⟩ rfl).1, (arc₁ ⟨i₁, h.ne⟩ rfl).2] at this
  · have := hslide ⟨i, hi₂⟩ s t ht
    rw [(arc₂ ⟨i, hi₂⟩ hi₁).1, (arc₂ ⟨i, hi₂⟩ hi₁).2] at this
    rw [this, SlideAlongArc.slide, id, sub_self, mul_zero, add_zero]

end FurtherTheorems.GraphLikeBasis
