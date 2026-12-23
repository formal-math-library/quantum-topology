/-
A compact domain of a chart, cut out of a bordism.
-/
import Canon.Lemmas.Bordism.LevelCut
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Cutting a domain out of a bordism

A compact domain with smooth boundary of a manifold, placed in a bordism from the empty manifold by
an injective local diffeomorphism, is one piece of the bordism and its exterior is the other one.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_isGluing_domain`.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB Manifold

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A smooth function of a height `t` which is `1 / 2 + s - t` near the heights up to `s` and zero
above the height one. -/
def levelDrop (s t : ℝ) : ℝ :=
  (1 / 2 + s - t) * (1 - Real.smoothTransition ((2 * t - (1 + s)) / (1 - s)))

variable {s t : ℝ}

theorem levelDrop_of_le (hs : s < 1) (ht : t ≤ (1 + s) / 2) : levelDrop s t = 1 / 2 + s - t := by
  rw [levelDrop, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)), sub_zero, mul_one]

theorem levelDrop_of_one_le (hs : s < 1) (ht : 1 ≤ t) : levelDrop s t = 0 := by
  rw [levelDrop, Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    sub_self, mul_zero]

theorem levelDrop_lt (ht : s < t) : levelDrop s t < 1 / 2 := by
  have h0 := Real.smoothTransition.nonneg ((2 * t - (1 + s)) / (1 - s))
  have h1 := Real.smoothTransition.le_one ((2 * t - (1 + s)) / (1 - s))
  rw [levelDrop]
  rcases le_total 0 (1 / 2 + s - t) with h | h <;> nlinarith

variable {m : ℕ} {M L' : ClosedOrientedManifold m} [IsEmpty M.carrier] {W : BordismB M L'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
  {ψ : N → W.carrier} {ρ : N → ℝ}

/-- **Cutting out a domain.**  In a bordism from the empty manifold the points of an open part below
a regular level of a function form one piece, and the others a second piece. -/
theorem exists_isGluing_domain (hψ : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ψ)
    (hi : Injective ψ) (hρ : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ ρ) (hK : IsCompact {q | ρ q ≤ 1})
    (hs : s < 1) (hreg : ∀ q, ρ q = s → ¬ IsCriticalPoint (𝓡 (m + 1)) ρ q) :
    ∃ (L : ClosedOrientedManifold m) (W₁ : BordismB M L) (W₂ : BordismB L L')
      (j₁ : W₁.carrier → W.carrier) (j₂ : W₂.carrier → W.carrier),
      IsGluing W₁ W₂ W j₁ j₂ ∧ range j₁ = ψ '' {q | ρ q ≤ s} ∧
        range j₂ = (ψ '' {q | ρ q < s})ᶜ := by
  let f : W.carrier → ℝ := fun x => 1 - extend ψ (levelDrop s ∘ ρ) 0 x
  have hfψ : ∀ q, f (ψ q) = 1 - levelDrop s (ρ q) := fun q =>
    congrArg (1 - ·) (hi.extend_apply _ _ q)
  have hfr : ∀ x, x ∉ range ψ → f x = 1 := fun x hx => by
    simp only [f, extend_apply' _ _ _ hx, Pi.zero_apply, sub_zero]
  have hd : ContDiff ℝ ∞ (levelDrop s) := (contDiff_const.sub contDiff_id).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)))
  have hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f := contMDiff_const.sub
    (contMDiff_extend_zero hψ hi (hd.contMDiff.comp hρ) hK fun q hq =>
      levelDrop_of_one_le hs (not_le.1 hq).le)
  have hout : ∀ y, f (W.outEnd y) = 1 := fun y => hfr _ fun ⟨q, hq⟩ => by
    have h := ((hψ q).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
    rw [hq] at h
    exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 h
      (show W.outEnd y ∈ (𝓡∂ (m + 1)).boundary W.carrier from
        W.boundary_eq ▸ Or.inr ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
  have hlt : ∀ q, f (ψ q) ≤ 1 / 2 ↔ ρ q ≤ s := fun q => by
    rw [hfψ]
    constructor
    · intro h
      by_contra h1
      linarith [levelDrop_lt (not_le.1 h1)]
    · intro h
      rw [levelDrop_of_le hs (by linarith)]
      linarith
  have hge : ∀ q, 1 / 2 ≤ f (ψ q) ↔ s ≤ ρ q := fun q => by
    rw [hfψ]
    constructor
    · intro h
      by_contra h1
      rw [levelDrop_of_le hs (by linarith)] at h
      linarith
    · intro h
      rcases h.eq_or_lt with h | h
      · rw [levelDrop_of_le hs (by linarith)]
        linarith
      · linarith [levelDrop_lt h]
  obtain ⟨L, W₁, W₂, j₁, j₂, hG, -, -, -, ⟨h₁, h₂⟩, -⟩ := exists_cut_of_regular_level f hf
    (fun x => isEmptyElim x) hout (c := 1 / 2) (by norm_num) (by norm_num) fun x hx hcrit => by
      obtain ⟨q, rfl⟩ : x ∈ range ψ := by
        by_contra h
        rw [hfr x h] at hx
        norm_num at hx
      have hq : ρ q = s := le_antisymm ((hlt q).1 hx.le) ((hge q).1 hx.ge)
      have h1 := ((isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hψ q)
        (hf.mdifferentiableAt (by simp))).2 hcrit).2
      have h2 : ρ =ᶠ[𝓝 q] fun q => f (ψ q) - (1 / 2 - s) := by
        filter_upwards [(isOpen_lt hρ.continuous continuous_const).mem_nhds
          (show ρ q < (1 + s) / 2 by rw [hq]; linarith)] with q' hq'
        rw [hfψ, levelDrop_of_le hs (le_of_lt hq')]
        ring
      refine hreg q hq ⟨hρ.mdifferentiableAt (by simp), ?_⟩
      rw [h2.mfderiv_eq]
      exact ((((hf.comp hψ.contMDiff).mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hasMFDerivAt_const (1 / 2 - s) q)).mfderiv).trans ((sub_zero _).trans h1)
  refine ⟨L, W₁, W₂, j₁, j₂, hG, h₁.trans (Set.ext fun x => ?_), h₂.trans (Set.ext fun x => ?_)⟩
  · constructor
    · intro hx
      obtain ⟨q, rfl⟩ : x ∈ range ψ := by
        by_contra h
        have hx' : f x ≤ 1 / 2 := hx
        rw [hfr x h] at hx'
        norm_num at hx'
      exact mem_image_of_mem _ ((hlt q).1 hx)
    · rintro ⟨q, hq, rfl⟩
      exact (hlt q).2 hq
  · constructor
    · rintro hx ⟨q, hq, rfl⟩
      exact absurd ((hge q).1 hx) (not_le.2 hq)
    · intro hx
      show 1 / 2 ≤ f x
      by_cases h : x ∈ range ψ
      · obtain ⟨q, rfl⟩ := h
        exact (hge q).2 (not_lt.1 fun hq => hx (mem_image_of_mem _ hq))
      · rw [hfr x h]
        norm_num

end FurtherTheorems.GraphLikeBasis
