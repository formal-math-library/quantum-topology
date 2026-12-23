/-
The side of a band on which a short segment from a crossing lies.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding

/-!
# Segments from a crossing

Let the middle lines of two bands cross.  One sign says on which side of the second band the
first middle line leaves the crossing forwards.  A segment in the coordinates of the first band
from the crossing to a point near its middle line, whose arc of that line does not meet the second
one again, is on that side when it goes forwards and on the other one otherwise: it misses the
thin strip opposite.

## Main results

* `FloerTheory.NegativeDefinite.exists_segment_side`
-/

open Set Function Filter Metric FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- Points near a point of a band have band coordinates near it. -/
theorem eventually_band_coordinates {G : ℝ × ℝ → S} (hG : IsBand G) {q₀ : ℝ × ℝ}
    (hq₀ : |q₀.2| < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (G q₀), ∀ t y, |y| < 1 → x = G (t, y) →
      ∃ k : ℤ, dist ((t + k * (2 * π), y) : ℝ × ℝ) q₀ < ε := by
  obtain ⟨ε', hε', hsub⟩ := Metric.isOpen_iff.1
    (isOpen_univ.prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))) q₀
      (show q₀ ∈ (univ : Set ℝ) ×ˢ Ioo (-1 : ℝ) 1 from ⟨mem_univ _, abs_lt.1 hq₀⟩)
  have hopen : IsOpen (G '' ball q₀ (min ε ε')) :=
    (isBandSystem (n := Unit) (G := fun _ => G) (fun _ => hG)
      fun _ _ _ _ _ _ _ => rfl).isOpen_image () _ isOpen_ball
      ((ball_subset_ball (min_le_right _ _)).trans hsub)
  filter_upwards [hopen.mem_nhds ⟨q₀, mem_ball_self (lt_min hε hε'), rfl⟩] with x hx t y hy e
  obtain ⟨⟨t', y'⟩, hp, rfl⟩ := hx
  have hp' := hsub (ball_subset_ball (min_le_right _ _) hp)
  obtain ⟨e₂, k, hk⟩ := hG.injective (t', y') (t, y) (abs_lt.2 hp'.2) hy e
  simp only at e₂ hk
  obtain rfl := e₂
  refine ⟨k, ?_⟩
  rw [show t + k * (2 * π) = t' by linarith]
  exact lt_of_lt_of_le (mem_ball.1 hp) (min_le_left _ _)

/-- **The side of segments from a crossing.** -/
theorem exists_segment_side {Γ G : ℝ × ℝ → S} (hΓ : IsBand Γ) (hG : IsBand G) {α φ₀ : ℝ}
    (hx : Γ (α, 0) = G (φ₀, 0))
    (htr : (conj (bandDeriv Γ (α, 0) (1, 0)) * bandDeriv G (φ₀, 0) (1, 0)).im ≠ 0) :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ ∀ u, u ≠ α →
      (∀ θ ∈ uIcc α u, θ ≠ α → ∀ t, Γ (θ, 0) ≠ G (t, 0)) →
      ∀ σ : ℤ, (σ = if α < u then κ else -κ) → ∃ η > 0, ∀ᶠ h in 𝓝 (0 : ℝ),
        ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ∀ y ∈ Icc 0 η, (τ ≠ 0 ∨ y ≠ 0) →
          Γ (α + τ * (u - α), τ * h) ≠ G (t, -((σ : ℝ) * y)) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set χ := chartAt ℂ (G (φ₀, 0))
  set A := bandDeriv Γ (α, 0)
  set B := bandDeriv G (φ₀, 0)
  have hB : Injective B := IsBand.bandDeriv_injective hG (by simp)
  set J : ℝ := (conj (B (1, 0)) * B (0, 1)).im with hJ
  set K : ℝ := (conj (B (1, 0)) * A (1, 0)).im with hK
  set K' : ℝ := (conj (B (1, 0)) * A (0, 1)).im with hK'
  have hJ0 : J ≠ 0 := IsBand.im_conj_mul_ne_zero hG (by simp) (by norm_num)
  have hK0 : K ≠ 0 := fun h => htr (by
    have e : conj (A (1, 0)) * B (1, 0) = conj (conj (B (1, 0)) * A (1, 0)) := by
      rw [map_mul, Complex.conj_conj, mul_comm]
    rw [e, Complex.conj_im, ← hK, h, neg_zero])
  refine ⟨if 0 < K * J then 1 else -1, by split_ifs <;> simp, fun u hu hclean σ hσ => ?_⟩
  have hσJ : 0 < (σ : ℝ) * ((u - α) * (K * J)) := by
    rcases lt_or_gt_of_ne hu with hu' | hu'
    all_goals
      have hKJ : K * J ≠ 0 := mul_ne_zero hK0 hJ0
      rw [hσ]
      by_cases hp : 0 < K * J
    · simp only [not_lt.2 hu'.le, ↓reduceIte, hp, Int.cast_neg, Int.cast_one]
      nlinarith
    · have hn := lt_of_le_of_ne (not_lt.1 hp) hKJ
      simp only [not_lt.2 hu'.le, ↓reduceIte, hp, Int.cast_one, neg_neg]
      nlinarith
    · simp only [hu', ↓reduceIte, hp, Int.cast_one]
      nlinarith
    · have hn := lt_of_le_of_ne (not_lt.1 hp) hKJ
      simp only [hu', ↓reduceIte, hp, Int.cast_neg, Int.cast_one]
      nlinarith
  -- the linear bound
  obtain ⟨c, hc, hlow⟩ : ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖B v‖ := by
    obtain ⟨K₁, hK₁, hA⟩ := (B : ℝ × ℝ →ₗ[ℝ] ℂ).exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 hB)
    refine ⟨(K₁ : ℝ)⁻¹, by positivity, fun v => ?_⟩
    have h := hA.le_mul_dist v 0
    rw [dist_zero_right, map_zero, dist_zero_right] at h
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h
  -- sizes
  set L : ℝ := ‖B (1, 0)‖ with hL
  have hlam : ∀ w : ℂ, |(conj (B (1, 0)) * w).im| ≤ L * ‖w‖ := fun w =>
    (Complex.abs_im_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
  set CA : ℝ := ‖A‖ + 1
  obtain ⟨ε, hε, hεc, hεK⟩ : ∃ ε > 0, ε ≤ c / 2 ∧ ε ≤ 1 ∧
      L * (ε * (2 * CA / c + 1)) ≤ |K| / 4 := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ c / 2 ∧ ε ≤ 1 ∧
        L * (ε * (2 * CA / c + 1)) ≤ |K| / 4 := by
      refine eventually_nhdsWithin_of_eventually_nhds ((eventually_le_nhds (by positivity)).and
        ((eventually_le_nhds one_pos).and ?_))
      exact (Continuous.tendsto (by fun_prop) (0 : ℝ)).eventually_le_const (by simp; positivity)
    obtain ⟨ε, h1, h2⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨ε, h1, h2⟩
  obtain ⟨hε1, hεK⟩ := hεK
  -- the derivatives
  have hdΓ : ∀ᶠ p in 𝓝 ((α, 0) : ℝ × ℝ),
      ‖χ (Γ p) - χ (Γ (α, 0)) - A (p - (α, 0))‖ ≤ ε * ‖p - (α, 0)‖ := by
    have h := (hΓ.hasFDerivAt_bandDeriv (α, 0)).isLittleO.def hε
    rw [hx] at h
    simpa [χ, A, hx] using h
  obtain ⟨ε₂, hε₂, hdG⟩ : ∃ ε₂ > 0, ∀ q : ℝ × ℝ, dist q (φ₀, 0) < ε₂ →
      ‖χ (G q) - χ (G (φ₀, 0)) - B (q - (φ₀, 0))‖ ≤ ε * ‖q - (φ₀, 0)‖ :=
    Metric.eventually_nhds_iff.1 ((hG.hasFDerivAt_bandDeriv (φ₀, 0)).isLittleO.def hε) |>
      fun ⟨a, ha, hb⟩ => ⟨a, ha, fun q hq => by simpa [χ, B] using hb hq⟩
  have hnear : ∀ᶠ p in 𝓝 ((α, 0) : ℝ × ℝ), ∀ t y, |y| < 1 → Γ p = G (t, y) →
      ∃ k : ℤ, dist ((t + k * (2 * π), y) : ℝ × ℝ) (φ₀, 0) < ε₂ :=
    (hΓ.contMDiff.continuous.tendsto (α, 0)).eventually
      (hx ▸ eventually_band_coordinates hG (by simp) hε₂)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hdΓ.and hnear)
  obtain ⟨τ₀, hτ₀, hτ₀1, hτ₀δ⟩ : ∃ τ₀ > 0, τ₀ ≤ 1 ∧ τ₀ * |u - α| < δ := by
    refine ⟨min 1 (δ / (2 * (|u - α| + 1))), by positivity, min_le_left _ _, ?_⟩
    calc min 1 (δ / (2 * (|u - α| + 1))) * |u - α| ≤ δ / (2 * (|u - α| + 1)) * |u - α| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg (u - α)]
  -- the far part
  have hfar : ∀ τ ∈ Icc τ₀ 1, ∀ t, Γ (α + τ * (u - α), 0) ≠ G (t, 0) := fun τ hτ t => by
    refine hclean _ ?_ (fun e => ?_) t
    · rw [← segment_eq_uIcc]
      exact ⟨1 - τ, τ, by linarith [hτ.2], hτ₀.le.trans hτ.1, by ring,
        by simp only [smul_eq_mul]; ring⟩
    · have : τ * (u - α) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith [hτ.1]
      · exact hu (sub_eq_zero.1 h)
  have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ q ∈ Icc τ₀ 1 ×ˢ Icc 0 (2 * π),
      Γ (α + q.1 * (u - α), q.1 * p.1) ≠ G (q.2, p.2) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => ?_
    have hc1 : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ =>
        (Γ (α + z.2.1 * (u - α), z.2.1 * z.1.1), G (z.2.2, z.1.2)) :=
      (hΓ.contMDiff.continuous.comp (f := fun z : (ℝ × ℝ) × ℝ × ℝ =>
        (α + z.2.1 * (u - α), z.2.1 * z.1.1)) (by fun_prop)).prodMk
        (hG.contMDiff.continuous.comp (f := fun z : (ℝ × ℝ) × ℝ × ℝ => (z.2.2, z.1.2))
          (by fun_prop))
    have hne : ∀ᶠ z in 𝓝 ((((0 : ℝ), (0 : ℝ)), q) : (ℝ × ℝ) × ℝ × ℝ),
        (Γ (α + z.2.1 * (u - α), z.2.1 * z.1.1), G (z.2.2, z.1.2)) ∈ (diagonal S)ᶜ :=
      hc1.continuousAt.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds
        (by simpa using hfar q.1 hq.1 q.2))
    exact hne.mono fun z hz => hz
  obtain ⟨δ₁, hδ₁, hfar'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (δ₁ / 2) (1 / 2), by positivity, ?_⟩
  obtain ⟨h₀, hh₀, hh₀δ, hh₀δ₁, hh₀K⟩ : ∃ h₀ > 0, h₀ < δ ∧ h₀ < δ₁ ∧
      h₀ * |K'| ≤ |K| / 4 * |u - α| ∧ h₀ ≤ |u - α| := by
    have hKu : (0 : ℝ) < |K| / 4 * |u - α| :=
      mul_pos (by positivity) (abs_pos.2 (sub_ne_zero.2 hu))
    have hev : ∀ᶠ h₀ in 𝓝[>] (0 : ℝ), h₀ < δ ∧ h₀ < δ₁ ∧
        h₀ * |K'| ≤ |K| / 4 * |u - α| ∧ h₀ ≤ |u - α| :=
      eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds hδ).and
        ((eventually_lt_nhds hδ₁).and ((Tendsto.eventually_le_const (by simpa using hKu)
          (Continuous.tendsto (by fun_prop) (0 : ℝ))).and
            (eventually_le_nhds (abs_pos.2 (sub_ne_zero.2 hu))))))
    obtain ⟨h₀, h1, h2⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨h₀, h1, h2⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hh₀] with h hh τ hτ t y hy hne0 e
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
  have hy1 : |-((σ : ℝ) * y)| < 1 := by
    rcases (show σ = 1 ∨ σ = -1 by rw [hσ]; split_ifs <;> simp) with h' | h' <;>
      simp [h', abs_of_nonneg hy.1] <;> linarith [hy.2, min_le_right (δ₁ / 2) (1 / 2 : ℝ)]
  rcases lt_or_ge τ τ₀ with hτn | hτf
  swap
  · obtain ⟨t', ht', het⟩ :=
      (show Periodic (fun v => G (v, -((σ : ℝ) * y))) (2 * π) from
        fun v => hG.periodic v _).exists_mem_Ico₀ Real.two_pi_pos t
    refine hfar' (y := (h, -((σ : ℝ) * y))) ?_ (τ, t') ⟨⟨hτf, hτ.2⟩, Ico_subset_Icc_self ht'⟩
      (e.trans het)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    refine ⟨hh.trans hh₀δ₁, ?_⟩
    rcases (show σ = 1 ∨ σ = -1 by rw [hσ]; split_ifs <;> simp) with h' | h' <;>
      simp [h', abs_of_nonneg hy.1] <;> linarith [hy.2, min_le_left (δ₁ / 2) (1 / 2 : ℝ)]
  rcases hτ.1.eq_or_lt with hτ0 | hτ0
  · subst hτ0
    simp only [zero_mul, add_zero] at e
    have := (hG.injective (φ₀, 0) (t, -((σ : ℝ) * y)) (by simp) hy1 (hx.symm.trans e)).1
    simp only at this
    rcases hne0 with h0 | h0
    · exact h0 rfl
    · rcases (show σ = 1 ∨ σ = -1 by rw [hσ]; split_ifs <;> simp) with h' | h' <;>
        simp [h'] at this <;> exact h0 (by linarith)
  set p : ℝ × ℝ := (α + τ * (u - α), τ * h) with hp
  have hpd : p - (α, 0) = (τ * (u - α), τ * h) := by simp [hp]
  have hnorm : ‖p - (α, 0)‖ ≤ τ * |u - α| := by
    rw [hpd, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos hτ0, max_le_iff]
    exact ⟨le_rfl, mul_le_mul_of_nonneg_left (hh.le.trans hh₀K.2) hτ0.le⟩
  obtain ⟨hA', hq⟩ := hball (y := p) (by
    rw [dist_eq_norm]
    exact hnorm.trans_lt (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hτn.le (abs_nonneg _)) hτ₀δ))
  obtain ⟨k, hk⟩ := hq t _ hy1 e
  set q : ℝ × ℝ := (t + k * (2 * π), -((σ : ℝ) * y)) with hqdef
  have hB' := hdG q hk
  have eG : G q = Γ p := by rw [hqdef, hG.periodic_int]; exact e.symm
  rw [eG, ← hx] at hB'
  set u₁ := χ (Γ p) - χ (Γ (α, 0))
  -- the coordinates are of the size of the parameter
  have hAn : ‖A (p - (α, 0))‖ ≤ ‖A‖ * (τ * |u - α|) :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  have hqn : ‖q - (φ₀, 0)‖ ≤ 2 * CA / c * (τ * |u - α|) := by
    have h1 := hlow (q - (φ₀, 0))
    have h2 : ‖B (q - (φ₀, 0))‖ ≤ ‖u₁‖ + ε * ‖q - (φ₀, 0)‖ := by
      have := norm_sub_le u₁ (u₁ - B (q - (φ₀, 0)))
      rw [sub_sub_cancel] at this
      linarith
    have h3 : ‖u₁‖ ≤ CA * (τ * |u - α|) := by
      have := norm_sub_norm_le u₁ (A (p - (α, 0)))
      have h4 : ε * ‖p - (α, 0)‖ ≤ 1 * (τ * |u - α|) :=
        mul_le_mul hε1 hnorm (norm_nonneg _) zero_le_one
      show _ ≤ (‖A‖ + 1) * _
      linarith
    have h5 := mul_le_mul_of_nonneg_right hεc (norm_nonneg (q - (φ₀, 0)))
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hd : ‖B (q - (φ₀, 0)) - A (p - (α, 0))‖ ≤
      ε * (2 * CA / c + 1) * (τ * |u - α|) := by
    calc ‖B (q - (φ₀, 0)) - A (p - (α, 0))‖
        = ‖(u₁ - A (p - (α, 0))) - (u₁ - B (q - (φ₀, 0)))‖ := by congr 1; abel
      _ ≤ ‖u₁ - A (p - (α, 0))‖ + ‖u₁ - B (q - (φ₀, 0))‖ := norm_sub_le _ _
      _ ≤ ε * (τ * |u - α|) + ε * (2 * CA / c * (τ * |u - α|)) :=
          add_le_add (hA'.trans (mul_le_mul_of_nonneg_left hnorm hε.le))
            (hB'.trans (mul_le_mul_of_nonneg_left hqn hε.le))
      _ = _ := by ring
  have hlin : ∀ (T : ℝ × ℝ →L[ℝ] ℂ) (v : ℝ × ℝ),
      (conj (B (1, 0)) * T v).im = v.1 * (conj (B (1, 0)) * T (1, 0)).im +
        v.2 * (conj (B (1, 0)) * T (0, 1)).im := fun T v => by
    have ev : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp) (by simp)
    conv_lhs => rw [ev, map_add, map_smul, map_smul]
    simp [Complex.real_smul, Complex.mul_im]
    ring
  have hB1 : (conj (B (1, 0)) * B (1, 0)).im = 0 := by
    simp [Complex.mul_im]
    ring
  have hmain := (hlam _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  rw [mul_sub, Complex.sub_im, hlin B, hlin A, hB1, ← hJ, ← hK, ← hK', hpd, hqdef] at hmain
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, mul_zero, zero_add] at hmain
  have hsmall : L * (ε * (2 * CA / c + 1) * (τ * |u - α|)) + |τ * h * K'| <
      τ * (|u - α| * |K|) := by
    have h1 := mul_le_mul_of_nonneg_right hεK (mul_nonneg hτ0.le (abs_nonneg (u - α)))
    have h2 : |τ * h * K'| ≤ τ * (|K| / 4 * |u - α|) := by
      rw [abs_mul, abs_mul, abs_of_pos hτ0, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)).trans hh₀K.1) hτ0.le
    have h3 : 0 < τ * (|u - α| * |K|) :=
      mul_pos hτ0 (mul_pos (abs_pos.2 (sub_ne_zero.2 hu)) (abs_pos.2 hK0))
    linarith
  set z := -((σ : ℝ) * y) * J with hz
  set w := τ * (u - α) * K with hw
  have hzw : |z - w| < |w| := by
    have h4 : |w| = τ * (|u - α| * |K|) := by
      rw [hw, abs_mul, abs_mul, abs_of_pos hτ0, mul_assoc]
    have h5 : |z - w| ≤ |z - (w + τ * h * K')| + |τ * h * K'| := by
      have := abs_add_le (z - (w + τ * h * K')) (τ * h * K')
      rwa [show z - (w + τ * h * K') + τ * h * K' = z - w by ring] at this
    rw [h4]
    calc |z - w| ≤ _ := h5
      _ ≤ L * (ε * (2 * CA / c + 1) * (τ * |u - α|)) + |τ * h * K'| := by
          gcongr
      _ < _ := hsmall
  have hpos : 0 < z * w := by
    rcases lt_trichotomy w 0 with hw0 | hw0 | hw0
    · rw [abs_of_neg hw0] at hzw
      exact mul_pos_of_neg_of_neg (by linarith [le_abs_self (z - w)]) hw0
    · rw [hw0, abs_zero] at hzw
      exact absurd hzw (not_lt.2 (abs_nonneg _))
    · rw [abs_of_pos hw0] at hzw
      exact mul_pos (by linarith [neg_abs_le (z - w)]) hw0
  rw [hz, hw] at hpos
  have : 0 ≤ y * τ * ((σ : ℝ) * ((u - α) * (K * J))) :=
    mul_nonneg (mul_nonneg hy.1 hτ0.le) hσJ.le
  linarith

end FloerTheory.NegativeDefinite
