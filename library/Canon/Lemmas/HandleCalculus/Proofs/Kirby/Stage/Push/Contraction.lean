/-
Contractions of the plane along one direction, with compact support.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Contractions along lines

The plane is contracted along the lines of one direction towards the level `c` of a coordinate by
a factor cut off by a function which nowhere increases away from that level.

## Main definitions

* `HandleCalculus.Calculus.fallStep`: a smooth step down.

## Main results

* `HandleCalculus.Calculus.exists_axisContraction`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace HandleCalculus.Calculus

/-- A smooth step from one up to `a` to zero from `b` on. -/
def fallStep (a b x : ℝ) : ℝ := Real.smoothTransition ((b - x) / (b - a))

/-- The step down is smooth. -/
theorem contDiff_fallStep (a b : ℝ) : ContDiff ℝ ∞ (fallStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The step down lies between zero and one. -/
theorem fallStep_mem (a b x : ℝ) : fallStep a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

section Steps

variable {a b : ℝ} (hab : a < b)

include hab

/-- The step down is one before. -/
theorem fallStep_eq_one {x : ℝ} (hx : x ≤ a) : fallStep a b x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (sub_pos.2 hab)]; linarith)

/-- The step down is zero afterwards. -/
theorem fallStep_eq_zero {x : ℝ} (hx : b ≤ x) : fallStep a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_pos.2 hab).le)

/-- The step down decreases. -/
theorem antitone_fallStep : Antitone (fallStep a b) := fun x y h =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hab).le)

end Steps

/-- A function which decreases away from the level has such a derivative. -/
theorem fderiv_apply_mul_nonpos {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) (c : ℝ)
    (q : ℂ) (h : ∀ s : ℝ, 0 ≤ s → (c < ℓ q → χ (q + s • v) ≤ χ q) ∧
      (ℓ q < c → χ (q - s • v) ≤ χ q)) : fderiv ℝ χ q v * (ℓ q - c) ≤ 0 := by
  have key : ∀ u : ℂ, (∀ s : ℝ, 0 ≤ s → χ (q + s • u) ≤ χ q) → fderiv ℝ χ q u ≤ 0 := fun u hu => by
    have hd : HasDerivAt (fun t : ℝ => χ (q + t • u)) (fderiv ℝ χ q u) 0 :=
      (hχ.differentiable (by simp) q).hasFDerivAt.hasLineDerivAt u
    refine le_of_tendsto hd.tendsto_slope_zero_right
      (eventually_nhdsWithin_of_forall fun s hs => ?_)
    simp only [zero_add, zero_smul, add_zero]
    exact smul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (le_of_lt hs))
      (sub_nonpos.2 (hu s (le_of_lt hs)))
  rcases lt_trichotomy (ℓ q) c with hlt | heq | hgt
  · have := key (-v) fun s hs => by simpa [smul_neg, ← sub_eq_add_neg] using (h s hs).2 hlt
    rw [map_neg] at this
    nlinarith
  · simp [heq]
  · have := key v fun s hs => (h s hs).1 hgt
    nlinarith

/-- **A contraction along lines ends an isotopy** supported where it is cut off. -/
theorem exists_axisContraction {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ01 : ∀ w, χ w ∈ Icc (0 : ℝ) 1) {K : Set ℂ} (hK : IsCompact K)
    (hχK : ∀ w ∉ K, χ w = 0) (ℓ : ℂ →L[ℝ] ℝ) {v : ℂ} (hv : ℓ v = 1) {c κ : ℝ}
    (hκ : κ ∈ Ico (0 : ℝ) 1)
    (hmono : ∀ w, ∀ s : ℝ, 0 ≤ s → (c < ℓ w → χ (w + s • v) ≤ χ w) ∧
      (ℓ w < c → χ (w - s • v) ≤ χ w)) :
    ∃ f : ℂ → ℂ, Canon.IsIsotopicToIdIn 𝓘(ℝ, ℂ) K f ∧
      ∀ w, f w = w - (κ * χ w * (ℓ w - c)) • v := by
  set D : ℂ → ℝ := fun w => -(κ * χ w * (ℓ w - c)) with hDdef
  have hD : ContDiff ℝ ∞ D := ((contDiff_const.mul hχ).mul (ℓ.contDiff.sub contDiff_const)).neg
  obtain ⟨B, hB⟩ := hD.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro hK fun w hw => by simp [hDdef, hχK w hw])
  have hpos : ∀ q, 0 < 1 + fderiv ℝ D q v := fun q => by
    have h1 : HasFDerivAt D (-((κ * χ q) • ℓ + (ℓ q - c) • (κ • fderiv ℝ χ q))) q :=
      (((hχ.differentiable (by simp) q).hasFDerivAt.const_mul κ).mul
        (ℓ.hasFDerivAt.sub_const c)).neg
    rw [h1.fderiv]
    simp only [neg_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hv, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left (hχ01 q).2 hκ.1, hκ.2,
      mul_nonpos_of_nonneg_of_nonpos hκ.1 (fderiv_apply_mul_nonpos hχ ℓ v c q (hmono q))]
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, hTv⟩ :=
    Canon.exists_isotopy_along hD (B := B) (fun q => hB q) v hpos
  let Φ : ℝ → ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := fun τ =>
    { toFun := T τ
      invFun := U τ
      left_inv := hUT τ
      right_inv := hTU τ
      contMDiff_toFun := (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hU.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  have hcm : ∀ F : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (uncurry F) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℂ => F p.1 p.2 := fun F hF => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hF.contMDiff
  refine ⟨T 1, ⟨Φ, hcm T hT, hcm U hU, hT0, rfl, K, hK, subset_rfl, fun τ q hq => ?_⟩, fun w => ?_⟩
  · obtain ⟨a, ha⟩ := hTv τ
    show T τ q = q
    simp [ha, hDdef, hχK q hq]
  · rw [hT1, hDdef, sub_eq_add_neg, neg_smul]

end HandleCalculus.Calculus

end
