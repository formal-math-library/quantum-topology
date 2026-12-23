/-
The strips along the curves of the isotopy that parks the fingers are immersed.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegSystem
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.ParkedCurve

/-!
# Parked curves are immersed

At all times of the isotopy that parks the fingers of a leg system, the curve and the strip along it
have independent directions.

## Main results

* `FurtherProofs.ContactClass.injective_mfderiv_parkedCurve`: the differential of the strip.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {q : ℝ → M} {t Θ W : ℝ → ℝ}
  {O : Set ℝ} {N m : ℕ} {l : ℕ → ℝ} {b ρ : ℤ → ℝ} {δ r c s₀ K Ξ : ℝ}

/-- The differential of the isotopy in the coordinates. -/
theorem fderiv_parkedPlace {Z : Set ℝ} (ht : ContDiff ℝ ∞ t) (hN : IsNodes t Z m b ρ Θ W)
    (a u α β : ℝ) : fderiv ℝ (parkedPlace t Θ W b ρ K Ξ a) (u, 0) (α, β) =
      (α * ((1 - a) * deriv t u + a * deriv Θ u) + β * (1 - 2 * fingerBump b ρ u),
        α * (a * (K * (deriv W u + deriv (fingerRise b ρ) u))),
        α * (1 - a + a * deriv (fingerFold b ρ) u) - β * (Ξ * fingerBump b ρ u * deriv t u)) := by
  have hB : ContDiff ℝ ∞ (parkedPlace t Θ W b ρ K Ξ a) :=
    (contDiff_parkedPlace ht hN).comp (contDiff_const.prodMk contDiff_id)
  have h1 : ∀ x y : ℝ, HasDerivAt (fun s : ℝ => x + s * y) y 0 := fun x y => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  have h2 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      HasDerivAt (fun s : ℝ => f (u + s * α)) (deriv f u * α) 0 := fun hf =>
    ((hf.differentiable (by simp) u).hasDerivAt).comp_of_eq (0 : ℝ) (h1 u α) (by simp)
  have h3 := (hB.differentiable (by simp) (u, 0)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    ((h1 u α).prodMk (h1 0 β)) (by simp)
  refine h3.unique ?_
  have h4 := h2 ht
  have h5 := h2 hN.contDiff_phase
  have h6 := h2 hN.contDiff_bump
  have h7 := h2 (contDiff_infty_iff_deriv.1 ht).2
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
  · refine (((h4.const_mul (1 - a)).add (h5.const_mul a)).add
      (((h6.const_mul 2).const_sub 1).mul (h1 0 β))).congr_deriv ?_
    simp
    ring
  · exact ((((h2 hN.contDiff_depth).add (h2 hN.contDiff_rise)).const_mul K).const_mul
      a).congr_deriv (by ring)
  · refine ((((h1 u α).const_mul (1 - a)).add ((h2 hN.contDiff_fold).const_mul a)).sub
      (((h6.const_mul Ξ).mul h7).mul (h1 0 β))).congr_deriv ?_
    simp
    ring

/-- **The strips are immersed** when the fingers are parked. -/
theorem injective_mfderiv_parkedCurve (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hL : IsLegSystem π T V Φ q t N l δ r s₀ O)
    (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ W) (hK : 0 < K)
    (hΞ : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → 1 < Ξ * deriv t u ^ 2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu₀ : u ∉ O) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (parkedCurve H Φ q t Θ W b ρ K Ξ a) (u, 0)) := by
  have hB : ContDiff ℝ ∞ (parkedPlace t Θ W b ρ K Ξ a) :=
    (contDiff_parkedPlace hL.contDiff_height hN).comp (contDiff_const.prodMk contDiff_id)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨α, β⟩ : ℝ × ℝ := v
  -- the equations
  have h1 := ((hΦ.contMDiff_legMap h hL.contMDiff).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (u, (0 : ℝ)) (hB.differentiable (by simp) (u, 0)).hasFDerivAt.hasMFDerivAt
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (legMap H Φ q) (parkedPlace t Θ W b ρ K Ξ a (u, 0))
      (fderiv ℝ (parkedPlace t Θ W b ρ K Ξ a) (u, 0) (α, β)) = 0 :=
    (DFunLike.congr_fun h1.mfderiv (α, β)).symm.trans hv
  rw [fderiv_parkedPlace hL.contDiff_height hN] at h2
  obtain ⟨h3, h4⟩ := hΦ.eq_zero_of_mfderiv_eq_zero h hL.contMDiff hL.page h2
  have hx : (parkedPlace t Θ W b ρ K Ξ a (u, 0)).2.2 = (1 - a) * u + a * fingerFold b ρ u := by
    simp [parkedPlace]
  set x := (parkedPlace t Θ W b ρ K Ξ a (u, 0)).2.2
  rw [(hN.hasDerivAt_fold u).deriv, (hN.hasDerivAt_rise u).deriv] at h4
  let Q : Space3 := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q x (1 : ℝ)
  let v : Space3 := V (q x)
  set k := nodeIndex b ρ u
  set y := (u - b k) / ρ k with hy
  have hρ := hN.radius_pos k
  have hc : fingerBump b ρ u = bumpProfile y := rfl
  have hf : fingerFold b ρ u = b k + ρ k * foldProfile y := rfl
  rw [hc] at h3
  replace h4 : (α * (1 - a + a * deriv foldProfile y) - β * (Ξ * bumpProfile y * deriv t u)) • Q +
    (α * (a * (K * (deriv W u + deriv riseProfile y / ρ k)))) • v = 0 := h4
  have huy : u = b k + ρ k * y := by
    rw [hy, mul_div_cancel₀ _ hρ.ne', add_sub_cancel]
  -- off the fingers the curve is folded forwards
  have hfar : 3 < |y| → 0 < 1 - a + a * deriv foldProfile y := fun h5 => by
    have h6 := deriv_foldProfile_pos h5
    rcases ha.1.eq_or_lt with h7 | h7
    · rw [← h7]
      norm_num
    · have := ha.2
      positivity
  have hself : 4 ≤ |y| → x = u := fun h5 => by
    rw [hx, hf, foldProfile_eq_self h5, ← huy]
    ring
  by_cases hu : ∃ i ≤ N, |t u - l i| ≤ δ
  · -- the parameter of the leg is regular too
    obtain ⟨i, hi, hxi⟩ : ∃ i ≤ N, |t x - l i| ≤ δ := by
      rcases le_or_gt 4 |y| with h5 | h5
      · rwa [hself h5]
      refine hN.mem k x ?_
      have h6 := abs_lt.1 h5
      have h7 := abs_lt.1 (abs_foldProfile_lt h5)
      have h8 : x - b k = ρ k * ((1 - a) * y + a * foldProfile y) := by
        rw [hx, hf]
        nth_rewrite 1 [huy]
        ring
      rw [h8, abs_mul, abs_of_pos hρ, mul_comm]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hρ.le <;> nlinarith [ha.1, ha.2]
    obtain ⟨h5, h6⟩ := hL.eq_zero i hi x hxi _ _ h4
    obtain ⟨i', hi', hui⟩ := hu
    have hs := hΞ i' hi' u hui
    have hcm := bumpProfile_mem y
    by_cases hα : α = 0
    · subst hα
      rw [zero_mul, zero_add] at h3
      rw [zero_mul, zero_sub, neg_eq_zero] at h5
      rcases mul_eq_zero.1 h3 with rfl | h7
      · rfl
      have h8 : bumpProfile y = 1 / 2 := by linarith
      rw [h8] at h5
      rcases mul_eq_zero.1 h5 with rfl | h9
      · rfl
      rw [show Ξ * deriv t u ^ 2 = 2 * (Ξ * (1 / 2) * deriv t u) * deriv t u by ring, h9] at hs
      norm_num at hs
    exfalso
    rcases lt_or_ge 3 |y| with h7 | h7
    · rw [bumpProfile_eq_zero (by linarith), mul_zero, zero_mul, mul_zero, sub_zero] at h5
      exact (hfar h7).ne' ((mul_eq_zero.1 h5).resolve_left hα)
    have h8 : |u - b k| ≤ 5 * ρ k := by
      rw [huy, add_sub_cancel_left, abs_mul, abs_of_pos hρ]
      nlinarith
    have h9 : deriv W u = 0 := by
      have h10 : W =ᶠ[𝓝 u] fun _ => W u := hN.depth_eq k u h8
      rw [h10.deriv_eq, deriv_const]
    rw [h9, deriv_riseProfile h7, zero_add] at h6
    have hg := mul_nonneg (pos_of_mul_pos_left (one_pos.trans hs) (sq_nonneg _)).le
      (mul_nonneg ha.1 (hN.deriv_mul_nonneg u))
    have hy0 : a = 0 ∨ y = 0 := by
      simpa [hα, hK.ne', hρ.ne'] using h6
    have h10 : Ξ * bumpProfile y * deriv t u * ((1 - a) * deriv t u + a * deriv Θ u) +
        (1 - 2 * bumpProfile y) * (1 - a + a * deriv foldProfile y) = 0 :=
      mul_left_cancel₀ hα (by linear_combination Ξ * bumpProfile y * deriv t u * h3 +
        (1 - 2 * bumpProfile y) * h5)
    rcases hy0 with rfl | hy0
    · simp only [sub_zero, zero_mul, add_zero, mul_one] at h10
      rcases hcm.1.eq_or_lt with h11 | h11
      · simp [← h11] at h10
      · linarith [mul_pos (sub_pos.2 hs) h11, hcm.2]
    · have h11 : deriv foldProfile y < 0 := deriv_foldProfile_neg (by simp [hy0])
      rw [bumpProfile_eq_one (by simp [hy0]), mul_one] at h10
      have h12 := mul_nonneg (sub_pos.2 hs).le (sub_nonneg.2 ha.2)
      rcases ha.1.eq_or_lt with rfl | h13
      · simp only [sub_zero, zero_mul, add_zero, mul_one] at h10
        linarith
      · linarith [mul_neg_of_pos_of_neg h13 h11]
  · have h5 : ∀ j, 5 * ρ j < |u - b j| := fun j => not_le.1 fun h => hu (hN.mem j u h)
    have h6 : 5 ≤ |y| := hN.le_abs_div (h5 k).le
    have h7 : deriv W u = 0 := by
      have h10 : W =ᶠ[𝓝 u] fun _ => 0 := hN.depth_eq_zero u hu
      rw [h10.deriv_eq, deriv_const]
    have h8 : deriv riseProfile y = 0 := by
      have h10 : riseProfile =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [continuous_abs.continuousAt.eventually
          (lt_mem_nhds (show 4 < |y| by linarith))] with z hz using riseProfile_eq_zero hz.le
      rw [h10.deriv_eq, deriv_const]
    have h9 := hfar (by linarith)
    have h10 : bumpProfile y = 0 := bumpProfile_eq_zero (by linarith)
    simp only [h7, h8, h10, zero_div, add_zero, mul_zero, zero_smul, zero_mul, sub_zero,
      smul_eq_zero] at h4
    obtain rfl : α = 0 := (mul_eq_zero.1 (h4.resolve_right fun h =>
      hL.mfderiv_ne_zero x (by rwa [hself (by linarith)]) (ContinuousLinearMap.ext_ring
        h))).resolve_right h9.ne'
    rw [h10, zero_mul, zero_add, mul_zero, sub_zero, mul_one] at h3
    rw [h3]
    rfl

end FurtherProofs.ContactClass
