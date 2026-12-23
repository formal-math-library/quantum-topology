/-
The directions of parameters away from the connections.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Confine

/-!
# Directions without connections

Let the only connection at a parameter be transverse, the derivative of its normal coordinate
sending the direction of the angle to the imaginary axis.  Then a short way from the parameter, in
a direction whose normal derivative has a non-zero real part, there is no connection; so members a
short way off in two directions with real parts of one sign are one step apart.

## Main results

* `HandleCalculus.Cerf.IsOrderedFamily.eventually_no_connection_dir`;
* `HandleCalculus.Cerf.IsOrderedFamily.eventually_isFieldStep_dir`.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {m : ℕ}
  {g : M → ℝ} {a b : ℝ} {W : P → M → EuclideanSpace ℝ (Fin 4)} {ψ : P → ℝ → M → M}
  {c : Fin m → ℂ × ℂ → M}

namespace IsOrderedFamily

variable (F : IsOrderedFamily g a b W ψ c)
include F

/-- A short way off a single connection, in the directions in which the real part of the normal
derivative is not zero, there is none. -/
theorem eventually_no_connection_dir {p₀ : P} {θ₀ : ℝ} {l k : Fin m} {N : P × ℝ → ℂ}
    {D : P × ℝ →L[ℝ] ℂ} (hN : HasFDerivAt N D (p₀, θ₀)) (hN0 : N (p₀, θ₀) = 0)
    (hiff : ∀ᶠ q in 𝓝 (p₀, θ₀), IsConnection (ψ q.1) (c l) (c k) (Circle.exp q.2 : ℂ) → N q = 0)
    (honly : ∀ l' k' e, IsConnection (ψ p₀) (c l') (c k') e →
      l' = l ∧ k' = k ∧ e = (Circle.exp θ₀ : ℂ))
    (hre : (D (0, 1)).re = 0) (hne : D (0, 1) ≠ 0)
    {K : Set P} (hK : IsCompact K) (hK0 : ∀ v ∈ K, (D (v, 0)).re ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v ∈ K, ∀ l' k' e, ¬IsConnection (ψ (p₀ + δ • v)) (c l') (c k') e := by
  rcases K.eq_empty_or_nonempty with rfl | hKn
  · exact Eventually.of_forall fun _ v hv => absurd hv (notMem_empty v)
  obtain ⟨v₁, hv₁, hmin⟩ := hK.exists_isMinOn hKn
    (f := fun v => |(D (v, 0)).re|) (Complex.continuous_re.comp
      (D.continuous.comp (continuous_id.prodMk continuous_const))).abs.continuousOn
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set cm := |(D (v₁, 0)).re|
  have hcm : 0 < cm := abs_pos.2 (hK0 v₁ hv₁)
  set d := ‖D (0, 1)‖
  have hd : 0 < d := norm_pos_iff.2 hne
  set R' := max R 1
  have hR' : ∀ v ∈ K, ‖v‖ ≤ R' := fun v hv => (hR v hv).trans (le_max_left _ _)
  set C := max R' (2 * (‖D‖ + 1) * R' / d)
  have hC : 0 < C := lt_max_of_lt_left (lt_max_of_lt_right one_pos)
  set ε := min (min 1 (d / 2)) (cm / (2 * C))
  have hε : 0 < ε := lt_min (lt_min one_pos (half_pos hd)) (by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hN.isLittleO.def hε).and hiff)
  set U : Set (Fin m × Circle) := {l} ×ˢ (Circle.exp '' ball θ₀ r)
  have hU : IsOpen U :=
    (isOpen_discrete _).prod (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_ball)
  have hmem := F.eventually_connection_mem (u₀ := p₀) (k₀ := k)
    (fun l' k' e he => (honly l' k' e he).2.1) hU fun l' z hz => by
      obtain ⟨rfl, -, e⟩ := honly _ _ _ hz
      exact ⟨rfl, θ₀, mem_ball_self hr, Subtype.ext e.symm⟩
  obtain ⟨s, hs, hsball⟩ := Metric.eventually_nhds_iff_ball.1 hmem
  have hpos : 0 < min r s / R' := div_pos (lt_min hr hs) (lt_max_of_lt_right one_pos)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hpos)]
    with δ hδ0 hδ v hv l' k' e he
  have hδ0 : 0 < δ := hδ0
  have hRp : (0 : ℝ) < R' := lt_max_of_lt_right one_pos
  have hδv : ‖δ • v‖ < min r s := by
    rw [norm_smul, Real.norm_of_nonneg hδ0.le]
    exact (mul_le_mul_of_nonneg_left (hR' v hv) hδ0.le).trans_lt ((lt_div_iff₀ hRp).1 hδ)
  obtain ⟨z, rfl⟩ : ∃ z : Circle, (z : ℂ) = e := ⟨⟨e, mem_sphere_zero_iff_norm.2 he.1⟩, rfl⟩
  obtain ⟨rfl, hl', θ, hθ, rfl⟩ := hsball (p₀ + δ • v)
    (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hδv.trans_le (min_le_right _ _))
    l' k' z he
  obtain rfl : l' = l := hl'
  have hq : ((p₀ + δ • v, θ) : P × ℝ) ∈ ball (p₀, θ₀) r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, add_sub_cancel_left]
    exact ⟨hδv.trans_le (min_le_left _ _), hθ⟩
  obtain ⟨hsmall, hz⟩ := hball _ hq
  rw [hz he, hN0, sub_zero] at hsmall
  simp only [Prod.mk_sub_mk, add_sub_cancel_left, zero_sub, norm_neg] at hsmall
  set σ := θ - θ₀
  have hdec : D (δ • v, σ) = δ • D (v, 0) + σ • D (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  have hv0 : ‖D (v, 0)‖ ≤ ‖D‖ * R' := (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (by simpa [Prod.norm_def] using hR' v hv) (norm_nonneg _))
  have hw : ‖((δ • v, σ) : P × ℝ)‖ = max (δ * ‖v‖) |σ| := by
    rw [Prod.norm_def, norm_smul, Real.norm_of_nonneg hδ0.le, Real.norm_eq_abs]
  rw [hw] at hsmall
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεd : ε ≤ d / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hσ : |σ| ≤ C * δ := by
    rcases le_total |σ| (δ * ‖v‖) with h | h
    · exact h.trans (by nlinarith [hR' v hv, le_max_left R' (2 * (‖D‖ + 1) * R' / d)])
    · rw [max_eq_right h] at hsmall
      have h1 : |σ| * d ≤ ε * |σ| + δ * (‖D‖ * R') := by
        calc |σ| * d = ‖σ • D (0, 1)‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = ‖D (δ • v, σ) - δ • D (v, 0)‖ := by rw [hdec, add_sub_cancel_left]
          _ ≤ ‖D (δ • v, σ)‖ + ‖δ • D (v, 0)‖ := norm_sub_le _ _
          _ ≤ ε * |σ| + δ * (‖D‖ * R') := by
            rw [norm_smul, Real.norm_of_nonneg hδ0.le]
            exact add_le_add hsmall (mul_le_mul_of_nonneg_left hv0 hδ0.le)
      have h2 : 2 * (‖D‖ + 1) * R' / d ≤ C := le_max_right _ _
      rw [div_le_iff₀ hd] at h2
      nlinarith [abs_nonneg σ, mul_pos hδ0 hRp]
  have hre' : |(D (δ • v, σ)).re| = δ * |(D (v, 0)).re| := by
    rw [hdec]
    simp [hre, abs_mul, abs_of_pos hδ0]
  have h1 : δ * cm ≤ ε * max (δ * ‖v‖) |σ| :=
    (mul_le_mul_of_nonneg_left (hmin hv) hδ0.le).trans
      (hre' ▸ (Complex.abs_re_le_norm _).trans hsmall)
  have h2 : max (δ * ‖v‖) |σ| ≤ C * δ := max_le
    (by nlinarith [hR' v hv, le_max_left R' (2 * (‖D‖ + 1) * R' / d)]) hσ
  have h3 : ε * (2 * C) ≤ cm := by
    have := min_le_right (min 1 (d / 2)) (cm / (2 * C))
    rwa [le_div_iff₀ (by positivity)] at this
  nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]

/-- Members a short way off a single connection in two directions with normal derivatives of real
parts of one sign are one step apart. -/
theorem eventually_isFieldStep_dir {p₀ : P} {θ₀ : ℝ} {l k : Fin m} {N : P × ℝ → ℂ}
    {D : P × ℝ →L[ℝ] ℂ} (hN : HasFDerivAt N D (p₀, θ₀)) (hN0 : N (p₀, θ₀) = 0)
    (hiff : ∀ᶠ q in 𝓝 (p₀, θ₀), IsConnection (ψ q.1) (c l) (c k) (Circle.exp q.2 : ℂ) → N q = 0)
    (honly : ∀ l' k' e, IsConnection (ψ p₀) (c l') (c k') e →
      l' = l ∧ k' = k ∧ e = (Circle.exp θ₀ : ℂ))
    (hre : (D (0, 1)).re = 0) (hne : D (0, 1) ≠ 0) {v w : P}
    (hvw : 0 < (D (v, 0)).re * (D (w, 0)).re) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsFieldStep (W (p₀ + δ • v)) (W (p₀ + δ • w)) := by
  set K := (fun s : ℝ => (1 - s) • v + s • w) '' Icc (0 : ℝ) 1
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hK0 : ∀ z ∈ K, (D (z, 0)).re ≠ 0 := by
    rintro _ ⟨s, hs, rfl⟩
    rw [show (((1 - s) • v + s • w, (0 : ℝ)) : P × ℝ) = (1 - s) • (v, 0) + s • (w, 0) by simp,
      map_add, map_smul, map_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul,
      smul_eq_mul]
    intro h0
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hs.1.eq_or_lt with rfl | h3 <;> nlinarith [hs.1, hs.2]
  filter_upwards [F.eventually_no_connection_dir hN hN0 hiff honly hre hne hKc hK0] with δ hδ
  have hσ : ContDiff ℝ ∞ fun s : ℝ => p₀ + δ • ((1 - s) • v + s • w) :=
    contDiff_const.add ((((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).const_smul δ)
  simpa using (F.comp hσ).isFieldStep fun s hs =>
    hδ _ (mem_image_of_mem _ hs)

end IsOrderedFamily

end HandleCalculus.Cerf

end
