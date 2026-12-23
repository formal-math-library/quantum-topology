/-
Coordinates about a disc in space which find the zeros of a function near the disc.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Coordinates about a disc in space

Near a point of a smoothly immersed disc in space every point is a point of the disc plus a multiple
of one fixed vector.  A function whose differential vanishes along the disc, but not everywhere,
has at most one zero on each line in the direction of that vector, so its zeros over zeros on the
disc lie on the disc.

## Main results

* `FloerNaturality.FlatBall.exists_normal_coordinates`.
-/

open scoped ContDiff Topology
open Set Metric Module Function Filter Asymptotics

noncomputable section

namespace FloerNaturality.FlatBall

/-- Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A plane in space and a vector which is not in it span the space. -/
theorem exists_complement {D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hD : Injective D) :
    ∃ (n : EuclideanSpace ℝ (Fin 3)) (A : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)),
      ∀ p, A p = D p.1 + p.2 • n := by
  obtain ⟨n, hn⟩ : ∃ n, n ∉ D.range := by
    by_contra h
    push Not at h
    have h1 : D.range = ⊤ := eq_top_iff.2 fun x _ => h x
    have h2 := LinearMap.finrank_range_le (D : ℂ →ₗ[ℝ] E3)
    have h3 : finrank ℝ D.range = 3 := by rw [h1, finrank_top, finrank_euclideanSpace_fin]
    rw [Complex.finrank_real_complex] at h2
    change finrank ℝ D.range ≤ 2 at h2
    omega
  let L : ℂ × ℝ →ₗ[ℝ] E3 :=
    (D : ℂ →ₗ[ℝ] E3).coprod (LinearMap.toSpanSingleton ℝ E3 n)
  have hL : ∀ p, L p = D p.1 + p.2 • n := fun p => by simp [L]
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, s⟩ h
    rw [hL] at h
    have hs : s = 0 := by
      by_contra hs
      refine hn ⟨-s⁻¹ • w, ?_⟩
      show D (-s⁻¹ • w) = n
      rw [map_smul, eq_neg_of_add_eq_zero_left h, smul_neg, neg_smul, neg_neg]
      exact inv_smul_smul₀ hs n
    subst hs
    have hw : D w = 0 := by simpa using h
    rw [(injective_iff_map_eq_zero D).1 hD w hw]
    rfl
  exact ⟨n, (LinearEquiv.ofInjectiveOfFinrankEq L hinj (by
    simp [Complex.finrank_real_complex])).toContinuousLinearEquiv, hL⟩

/-- **Coordinates about a disc in space.** -/
theorem exists_normal_coordinates {d : ℂ → EuclideanSpace ℝ (Fin 3)} {W : Set ℂ} (hW : IsOpen W)
    (hd : ContDiffOn ℝ ∞ d W) {z₀ : ℂ} (hz₀ : z₀ ∈ W) (hdi : Injective (fderiv ℝ d z₀)) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (π : EuclideanSpace ℝ (Fin 3) → ℂ), IsOpen U ∧
      d z₀ ∈ U ∧ ContDiffOn ℝ ∞ π U ∧ π (d z₀) = z₀ ∧ MapsTo π U W ∧
      ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffAt ℝ ∞ g (d z₀) → fderiv ℝ g (d z₀) ≠ 0 →
        (∀ w, fderiv ℝ g (d z₀) (fderiv ℝ d z₀ w) = 0) →
        ∀ᶠ y in 𝓝 (d z₀), g y = 0 → g (d (π y)) = 0 → y = d (π y) := by
  obtain ⟨n, A, hA⟩ := exists_complement hdi
  have hdz : HasFDerivAt d (fderiv ℝ d z₀) z₀ :=
    ((hd.contDiffAt (hW.mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt
  set Θ : ℂ × ℝ → E3 := fun p => d p.1 + p.2 • n with hΘ
  have hΘs : ContDiffOn ℝ ∞ Θ (W ×ˢ univ) :=
    (hd.comp contDiffOn_fst fun p hp => hp.1).add (contDiffOn_snd.smul contDiffOn_const)
  have hΘA : HasFDerivAt Θ (A : ℂ × ℝ →L[ℝ] E3) (z₀, 0) := by
    refine ((hdz.comp (z₀, (0 : ℝ)) hasFDerivAt_fst).add
      (hasFDerivAt_snd.smul_const n)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    simp [hA]
  obtain ⟨Γ, hmem, hsub, hΓ, -, hΓs⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    (hW.prod isOpen_univ) (show (z₀, (0 : ℝ)) ∈ W ×ˢ univ from ⟨hz₀, mem_univ _⟩) hΘs hΘA
  have h0 : Γ (z₀, 0) = d z₀ := by simp [hΓ, Θ]
  have hd0 : d z₀ ∈ Γ.target := h0 ▸ Γ.map_source hmem
  have hs0 : Γ.symm (d z₀) = (z₀, 0) := by rw [← h0, Γ.left_inv hmem]
  refine ⟨Γ.target, fun y => (Γ.symm y).1, Γ.open_target, hd0, contDiff_fst.comp_contDiffOn hΓs,
    congrArg Prod.fst hs0, fun y hy => (hsub (Γ.map_target hy)).1, fun g hg hg0 hgd => ?_⟩
  have hgn : fderiv ℝ g (d z₀) n ≠ 0 := fun h => hg0 (ContinuousLinearMap.ext fun v => by
    obtain ⟨p, rfl⟩ := A.surjective v
    rw [hA, map_add, map_smul, hgd, h]
    simp)
  -- the function is strictly monotone along the lines
  have hstrict := (hg.hasStrictFDerivAt (by simp)).isLittleO
  have hπc : ContinuousAt (fun y => d (Γ.symm y).1) (d z₀) := by
    have h1 : ContinuousAt (fun y => (Γ.symm y).1) (d z₀) :=
      continuous_fst.continuousAt.comp (Γ.continuousAt_symm hd0)
    refine ContinuousAt.comp (g := d) ?_ h1
    rw [hs0]
    exact hdz.continuousAt
  have htend : Tendsto (fun y => (y, d (Γ.symm y).1)) (𝓝 (d z₀)) (𝓝 (d z₀, d z₀)) := by
    have := (continuousAt_id (x := d z₀)).prodMk hπc
    rw [ContinuousAt, hs0] at this
    exact this
  have hn : 0 < ‖n‖ := norm_pos_iff.2 fun h => hgn (by rw [h, map_zero])
  have hc : 0 < |fderiv ℝ g (d z₀) n| / (2 * ‖n‖) := by positivity
  filter_upwards [(hstrict.comp_tendsto htend).def hc, Γ.open_target.mem_nhds hd0]
    with y hy hyt h1 h2
  have hyv : y = d (Γ.symm y).1 + (Γ.symm y).2 • n := by
    conv_lhs => rw [← Γ.right_inv hyt, hΓ]
  set s := (Γ.symm y).2
  have hdiff : y - d (Γ.symm y).1 = s • n := by
    nth_rewrite 1 [hyv]
    rw [add_sub_cancel_left]
  simp only [comp_apply, h1, h2, sub_self, zero_sub, norm_neg, hdiff, map_smul, norm_smul] at hy
  have hs : s = 0 := by
    by_contra hs
    have hs' : 0 < ‖s‖ := norm_pos_iff.2 hs
    have h3 : |fderiv ℝ g (d z₀) n| / (2 * ‖n‖) * (‖s‖ * ‖n‖) =
        ‖s‖ * ‖fderiv ℝ g (d z₀) n‖ / 2 := by
      rw [Real.norm_eq_abs (fderiv ℝ g (d z₀) n)]
      field_simp
    rw [h3] at hy
    have h4 : 0 < ‖s‖ * ‖fderiv ℝ g (d z₀) n‖ := mul_pos hs' (norm_pos_iff.2 hgn)
    linarith
  rwa [hs, zero_smul, add_zero] at hyv

end FloerNaturality.FlatBall

end
