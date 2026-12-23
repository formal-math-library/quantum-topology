/-
Generic combinations of peak functions at the boundary of a Stein domain.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Generic
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.NearlyLinear

/-!
# Generic combinations at the boundary

The derivative of a generic combination at a boundary point of a Stein domain.  Where the value is
not small, the derivative is nearly a multiple of the complex linear part of that of `ρ`; where it
is small, the derivative is nearly complex linear on the complex tangent line, and not zero there.

## Main results

* `FurtherProofs.ContactClass.Stein.exists_forall_boundary`: the derivative is onto and takes the
  value of the function at an outward vector; it keeps the orientation of the complex tangent line
  where the function is small, and the function turns along the coorientation where it is not.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass.Stein

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {A : PotentialAtlas ρ c}

/-- A vector with value one under the complex linear part of the derivative of `ρ`. -/
theorem exists_holoDeriv_eq_one {i : Fin A.card} {b : ℂ × ℂ} (hb : b ∈ closedBall 0 4)
    (hc : ρ ((A.chart i).symm b) = c) :
    ∃ n : ℂ × ℂ, holoDeriv (ρ ∘ (A.chart i).symm) b n = 1 ∧ ‖n‖ ≤ 4 * A.bound := by
  have hB := A.one_le_bound
  have hB0 : 0 < A.bound := zero_lt_one.trans_le hB
  have h1 : A.bound⁻¹ / 2 < ‖fderiv ℝ (ρ ∘ (A.chart i).symm) b‖ :=
    (half_lt_self (inv_pos.2 hB0)).trans_le (A.le_norm_fderiv i b hb hc)
  obtain ⟨v, hv, hv'⟩ := ContinuousLinearMap.exists_lt_apply_of_lt_opNorm _ h1
  set w := holoDeriv (ρ ∘ (A.chart i).symm) b v with hw
  have h2 : (4 * A.bound)⁻¹ ≤ ‖w‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [hw, re_holoDeriv, abs_div, abs_two, mul_inv]
    rw [Real.norm_eq_abs] at hv'
    linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 ((by positivity : 0 < (4 * A.bound)⁻¹).trans_le h2)
  refine ⟨w⁻¹ • v, by rw [map_smul, ← hw, smul_eq_mul, inv_mul_cancel₀ hw0], ?_⟩
  rw [norm_smul, norm_inv]
  calc ‖w‖⁻¹ * ‖v‖ ≤ (4 * A.bound)⁻¹⁻¹ * 1 := by gcongr
    _ = _ := by rw [inv_inv, mul_one]

/-- The derivative of a function with a local form, at the centre. -/
theorem fderiv_comp_symm_apply (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) {i : Fin A.card}
    {b : ℂ × ℂ} (hb : b ∈ closedBall 0 4) {R : ℝ} (hR : R ≠ 0) {F : V → ℂ} {G : ℂ × ℂ → ℂ}
    (hF : F ∘ (A.chart i).symm =ᶠ[𝓝 b]
      fun w => peak (R ^ 2) (A.convexPart i) (A.pot i) b w * G w)
    (hG : DifferentiableAt ℝ G b) (v : ℂ × ℂ) : fderiv ℝ (F ∘ (A.chart i).symm) b v =
      peak (R ^ 2) (A.convexPart i) (A.pot i) b b *
        (fderiv ℝ G b v + (R ^ 2 : ℝ) * holoDeriv (ρ ∘ (A.chart i).symm) b v * G b) := by
  have h := jet_eq hR hF hG 0 v
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR
  have hE : (Real.exp (-(R ^ 2 / 2 * ρ ((A.chart i).symm b))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
  rw [jet, fderiv_pot_apply hρ hb, sub_add_cancel, zero_mul, zero_mul, zero_add, zero_add,
    mul_assoc] at h
  have h' := mul_left_cancel₀ hE h
  rw [inv_mul_eq_iff_eq_mul₀ hR'] at h'
  rw [h']
  push_cast
  field_simp

variable (A) in
/-- **A generic function at the boundary.**  Where it is not small, its derivative is nearly a
multiple of that of `ρ`; where it is small, its derivative is nearly complex linear and not zero on
the complex tangent line. -/
theorem exists_forall_boundary (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ}, C ≤ t → ∀ {F : V → ℂ}, IsGeneric A t F → ∀ (i : Fin A.card) {x : V},
      x ∈ (A.chart i).source → ‖A.chart i x‖ ≤ 1 → ρ x = c →
      Function.Surjective (fderiv ℝ (F ∘ (A.chart i).symm) (A.chart i x)) ∧
      (∃ v, fderiv ℝ (F ∘ (A.chart i).symm) (A.chart i x) v = F x ∧
        0 < fderiv ℝ (ρ ∘ (A.chart i).symm) (A.chart i x) v) ∧
      (‖F x‖ < Real.exp (t ^ 80 / 2 * c) * ((t ^ 30)⁻¹ / 2) → ∀ v : ℂ × ℂ, v ≠ 0 →
        fderiv ℝ (ρ ∘ (A.chart i).symm) (A.chart i x) v = 0 →
        fderiv ℝ (ρ ∘ (A.chart i).symm) (A.chart i x) (Complex.I • v) = 0 →
        0 < (conj (fderiv ℝ (F ∘ (A.chart i).symm) (A.chart i x) v) *
          fderiv ℝ (F ∘ (A.chart i).symm) (A.chart i x) (Complex.I • v)).im) ∧
      (Real.exp (t ^ 80 / 2 * c) * ((t ^ 30)⁻¹ / 2) / 2 ≤ ‖F x‖ → ∀ v : ℂ × ℂ, v ≠ 0 →
        fderiv ℝ (ρ ∘ (A.chart i).symm) (A.chart i x) v = 0 →
        ‖v‖ ≤ K * -fderiv ℝ (ρ ∘ (A.chart i).symm) (A.chart i x) (Complex.I • v) →
        0 < (conj (F x) * fderiv ℝ (F ∘ (A.chart i).symm) (A.chart i x) v).im) := by
  have hB := A.one_le_bound
  refine ⟨64 * A.bound + 64 * K + 1, by linarith, ?_⟩
  intro t ht F hF i x hx hx1 hxc
  set b := A.chart i x with hb
  have hbx : (A.chart i).symm b = x := (A.chart i).left_inv hx
  have hb4 : b ∈ closedBall (0 : ℂ × ℂ) 4 := mem_closedBall_zero_iff.2 (hx1.trans (by norm_num))
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hR0 : 0 < t ^ 40 := by positivity
  obtain ⟨g, e, hg, hgM, heM, hFg⟩ := hF.hasGauge i x hx hx1
  have hbU : b ∈ ball b (1 / t ^ 40) := mem_ball_self (by positivity)
  have hbd := hF.boundary i x hx hx1 hxc
  set P := peak ((t ^ 40) ^ 2) (A.convexPart i) (A.pot i) b b with hP
  set W := Real.exp (t ^ 80 / 2 * c) with hW
  have hW0 : 0 < W := Real.exp_pos _
  set L := holoDeriv (ρ ∘ (A.chart i).symm) b with hL
  set D := fderiv ℝ (F ∘ (A.chart i).symm) b with hD
  have hPW : ‖P‖ = W := by
    rw [hP, norm_peak, hW]
    congr 1
    have h3 : 2 * (A.pot i b).re + A.convexPart i b = c := by
      rw [PotentialAtlas.convexPart, hbx, hxc]; exact add_sub_cancel _ _
    rw [h3, remainder, sub_self, sub_self, map_zero, sub_self, sub_zero]
    ring
  have hge : DifferentiableAt ℂ g b := hg.differentiableAt (isOpen_ball.mem_nhds hbU)
  have hee : DifferentiableAt ℝ e b :=
    (heM.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hbU)).differentiableAt (by simp)
  have hFx : F x = P * (g b + e b) := by
    have := hFg b hbU
    rwa [hbx] at this
  have hDv : ∀ v, D v =
      P * (fderiv ℂ g b v + fderiv ℝ e b v) + (t ^ 80 : ℝ) * L v * F x := fun v => by
    have h := fderiv_comp_symm_apply hρ hb4 hR0.ne'
      (eventually_of_mem (isOpen_ball.mem_nhds hbU) hFg) ((hge.restrictScalars ℝ).add hee) v
    rw [hD, h, fderiv_fun_add (hge.restrictScalars ℝ) hee, hge.fderiv_restrictScalars ℝ, hFx]
    simp only [add_apply, ContinuousLinearMap.coe_restrictScalars', ← hP, ← hL]
    push_cast
    ring
  have hsq : √((t ^ 40) ^ 2) = t ^ 40 := Real.sqrt_sq hR0.le
  have hdg : ‖fderiv ℂ g b‖ ≤ t ^ 6 * t ^ 40 := by
    have h := hgM.norm_fderiv_le hbU
    rw [hsq, hge.fderiv_restrictScalars ℝ, ContinuousLinearMap.norm_restrictScalars] at h
    exact h
  have hde : ‖fderiv ℝ e b‖ ≤ (t ^ 800)⁻¹ * t ^ 40 := by
    have h := heM.norm_fderiv_le hbU
    rwa [hsq] at h
  have hε1 : (t ^ 800)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht1)
  have h61 : 1 ≤ t ^ 6 := one_le_pow₀ ht1
  -- the derivative is nearly a multiple of that of `ρ`
  have h1 : ∀ v, ‖D v - (t ^ 80 : ℝ) * L v * F x‖ ≤ W * (2 * t ^ 46) * ‖v‖ := fun v => by
    rw [hDv, add_sub_cancel_right, norm_mul, hPW, mul_assoc]
    gcongr
    calc ‖fderiv ℂ g b v + fderiv ℝ e b v‖
        ≤ t ^ 6 * t ^ 40 * ‖v‖ + (t ^ 800)⁻¹ * t ^ 40 * ‖v‖ :=
          (norm_add_le _ _).trans (add_le_add ((fderiv ℂ g b).le_of_opNorm_le hdg v)
            ((fderiv ℝ e b).le_of_opNorm_le hde v))
      _ ≤ t ^ 6 * t ^ 40 * ‖v‖ + t ^ 6 * t ^ 40 * ‖v‖ := by gcongr; exact hε1.trans h61
      _ = 2 * t ^ 46 * ‖v‖ := by ring
  -- it is nearly complex linear on the complex tangent line
  have h2 : ∀ v, L v = 0 → ∀ μ : ℂ, ‖D (μ • v) - μ * D v‖ ≤
      W * (2 * ((t ^ 800)⁻¹ * t ^ 40)) * (‖μ‖ * ‖v‖) := fun v hv μ => by
    have h3 : D (μ • v) - μ * D v = P * (fderiv ℝ e b (μ • v) - μ * fderiv ℝ e b v) := by
      rw [hDv, hDv, map_smul L, hv, map_smul (fderiv ℂ g b), smul_eq_mul]
      simp only [smul_zero, mul_zero, zero_mul, add_zero]
      ring
    rw [h3, norm_mul, hPW, mul_assoc]
    gcongr
    have h4 := (fderiv ℝ e b).le_of_opNorm_le hde (μ • v)
    have h5 := mul_le_mul_of_nonneg_left ((fderiv ℝ e b).le_of_opNorm_le hde v) (norm_nonneg μ)
    rw [← norm_mul] at h5
    rw [norm_smul] at h4
    refine (norm_sub_le _ _).trans ((add_le_add h4 h5).trans_eq ?_)
    ring
  obtain ⟨n, hn, hnB⟩ := exists_holoDeriv_eq_one (A := A) (i := i) hb4 (by rw [hbx]; exact hxc)
  rw [← hL] at hn
  have hLre : ∀ v, fderiv ℝ (ρ ∘ (A.chart i).symm) b v = 2 * (L v).re := fun v => by
    rw [hL, re_holoDeriv]
    ring
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (t ^ 30)⁻¹ / 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  rw [← hθ] at hbd ⊢
  have h46 : ∀ s, s ≤ t → W * (t ^ 46 * s) ≤ 2 * (t ^ 80 * (W * θ)) := fun s hs => by
    calc W * (t ^ 46 * s) ≤ W * (t ^ 46 * t ^ 4) := by
          gcongr
          exact hs.trans (le_self_pow₀ ht1 (by norm_num))
      _ = 2 * (t ^ 80 * (W * θ)) := by rw [hθ]; field_simp
  -- the first case
  have hlarge : W * θ / 2 ≤ ‖F x‖ → Function.Surjective D ∧ ∃ v, D v = F x ∧ 0 < (L v).re := by
    intro hlow
    refine exists_apply_eq_of_large (S := t ^ 80) (by positivity)
      (norm_pos_iff.1 ((by positivity : 0 < W * θ / 2).trans_le hlow)) hn h1 ?_
    have h3 := h46 (64 * A.bound) (by linarith)
    calc 2 * (W * (2 * t ^ 46) * ‖n‖) ≤ 2 * (W * (2 * t ^ 46) * (4 * A.bound)) := by gcongr
      _ ≤ t ^ 80 * (W * θ / 2) := by linarith
      _ ≤ t ^ 80 * ‖F x‖ := by gcongr
  -- the second case
  have hsmall : ‖F x‖ < W * θ → Function.Surjective D ∧ (∃ v, D v = F x ∧ 0 < (L v).re) ∧
      ∀ μ : ℂ, μ ≠ 0 → 0 < (conj (D (μ • complexTangent A i b)) *
        D (Complex.I • μ • complexTangent A i b)).im := by
    intro hlt
    have hτ := holoDeriv_complexTangent (A := A) (i := i) (b := b)
    have h3 : W * (t ^ 40 * θ) ≤ ‖D (complexTangent A i b)‖ := by
      by_contra! hlt'
      have hexp : Real.exp (-((t ^ 40) ^ 2 / 2 * ρ ((A.chart i).symm b))) = W⁻¹ := by
        rw [hbx, hxc, hW, ← Real.exp_neg]
        ring_nf
      have j1 : ‖jet A (t ^ 40) i b F 1 0‖ = W⁻¹ * ‖F x‖ := by
        rw [jet, hexp, hbx, map_zero, mul_zero, add_zero, one_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_pos.2 hW0).le]
      have j2 : ‖jet A (t ^ 40) i b F 0 (complexTangent A i b)‖ =
          W⁻¹ * ((t ^ 40)⁻¹ * ‖D (complexTangent A i b)‖) := by
        rw [jet, hexp, zero_mul, zero_add, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_pos.2 hW0).le, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hR0.le]
      refine hbd.not_gt ((pi_norm_lt_iff hθ0).2 fun k => ?_)
      fin_cases k
      · exact j1.trans_lt ((inv_mul_lt_iff₀ hW0).2 hlt)
      · refine j2.trans_lt ((inv_mul_lt_iff₀ hW0).2 ((inv_mul_lt_iff₀ hR0).2 ?_))
        rwa [mul_left_comm]
    have h4 : 0 < ‖D (complexTangent A i b)‖ := lt_of_lt_of_le (by positivity) h3
    refine exists_apply_eq_of_small hn hτ (norm_pos_iff.1 h4) fun μ => (h2 _ hτ μ).trans ?_
    have h5 := norm_complexTangent_le (A := A) (i := i) hb4
    have h6 : 16 * A.bound * (t ^ 800)⁻¹ ≤ (t ^ 30)⁻¹ := by
      refine (mul_inv_pow_succ_le ht0 (by linarith) 799).trans ?_
      gcongr
      norm_num
    calc W * (2 * ((t ^ 800)⁻¹ * t ^ 40)) * (‖μ‖ * ‖complexTangent A i b‖)
        ≤ W * (2 * ((t ^ 800)⁻¹ * t ^ 40)) * (‖μ‖ * A.bound) := by gcongr
      _ = ‖μ‖ * (W * (t ^ 40 * (16 * A.bound * (t ^ 800)⁻¹ / 2))) / 4 := by ring
      _ ≤ ‖μ‖ * (W * (t ^ 40 * θ)) / 4 := by rw [hθ]; gcongr
      _ ≤ ‖μ‖ * ‖D (complexTangent A i b)‖ / 4 := by gcongr
  have hboth : Function.Surjective D ∧ ∃ v, D v = F x ∧ 0 < (L v).re := by
    rcases le_or_gt (W * θ / 2) ‖F x‖ with h | h
    · exact hlarge h
    · obtain ⟨h3, h4, -⟩ := hsmall (h.trans_le (half_le_self (mul_pos hW0 hθ0).le))
      exact ⟨h3, h4⟩
  refine ⟨hboth.1, ?_, fun hlt v hv hv1 hv2 => ?_, fun hle v hv hv1 hv2 => ?_⟩
  · obtain ⟨v, hv, hv'⟩ := hboth.2
    exact ⟨v, hv, by rw [hLre]; exact mul_pos zero_lt_two hv'⟩
  · have hLv : L v = 0 := by
      rw [hL, holoDeriv_apply, hv1, hv2]
      simp
    obtain ⟨μ, rfl⟩ : ∃ μ : ℂ, μ • complexTangent A i b = v := by
      have h3 : L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
        have : v = v.1 • ((1, 0) : ℂ × ℂ) + v.2 • ((0, 1) : ℂ × ℂ) := by simp
        conv_lhs => rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [h3] at hLv
      by_cases h0 : L (1, 0) = 0
      · have h0' : L (0, 1) ≠ 0 := fun h0' => by
          have h4 : L n = n.1 * L (1, 0) + n.2 * L (0, 1) := by
            have : n = n.1 • ((1, 0) : ℂ × ℂ) + n.2 • ((0, 1) : ℂ × ℂ) := by simp
            conv_lhs => rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          rw [hn, h0, h0'] at h4
          simp at h4
        have hv2' : v.2 = 0 := by simpa [h0, h0'] using hLv
        refine ⟨-v.1 / L (0, 1), Prod.ext ?_ ?_⟩
        · simp only [complexTangent, ← hL, Prod.smul_fst, smul_eq_mul]
          field_simp
        · simp only [complexTangent, ← hL, Prod.smul_snd, smul_eq_mul, h0, hv2', mul_zero]
      · refine ⟨v.2 / L (1, 0), Prod.ext ?_ ?_⟩
        · simp only [complexTangent, ← hL, Prod.smul_fst, smul_eq_mul]
          field_simp
          linear_combination -hLv
        · simp only [complexTangent, ← hL, Prod.smul_snd, smul_eq_mul]
          field_simp
    exact (hsmall hlt).2.2 μ fun h => hv (by rw [h, zero_smul])
  · obtain ⟨s, hs⟩ : ∃ s, s = -fderiv ℝ (ρ ∘ (A.chart i).symm) b (Complex.I • v) := ⟨_, rfl⟩
    rw [← hs] at hv2
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hs0 : 0 < s := by
      by_contra! h
      exact hv2.not_gt ((mul_nonpos_of_nonneg_of_nonpos hK.le h).trans_lt hv0)
    have hLv : L v = (s / 2 : ℝ) * Complex.I := by
      rw [hL, holoDeriv_apply, hv1, hs]
      push_cast
      ring
    obtain ⟨e', he'⟩ : ∃ e', e' = D v - (t ^ 80 : ℝ) * L v * F x := ⟨_, rfl⟩
    have h3 := h1 v
    rw [← he'] at h3
    have hF0 : 0 < ‖F x‖ := lt_of_lt_of_le (by positivity) hle
    have h4 : (conj (F x) * D v).im = t ^ 80 * (s / 2) * ‖F x‖ ^ 2 + (conj (F x) * e').im := by
      have h7 : conj (F x) * D v =
          ((t ^ 80 * (s / 2) * ‖F x‖ ^ 2 : ℝ) : ℂ) * Complex.I + conj (F x) * e' := by
        have h8 : conj (F x) * F x = ((‖F x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [he', hLv, Complex.ofReal_mul _ (‖F x‖ ^ 2), ← h8]
        push_cast
        ring
      rw [h7, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have h5 := (abs_le.1 (Complex.abs_im_le_norm (conj (F x) * e'))).1
    rw [norm_mul, RCLike.norm_conj] at h5
    have h6 : ‖e'‖ < t ^ 80 * (s / 2) * ‖F x‖ := by
      have h7 := h46 (64 * K) (by linarith)
      have h8 : 0 < t ^ 80 * (W * θ) := by positivity
      calc ‖e'‖ ≤ W * (2 * t ^ 46) * (K * s) := h3.trans (by gcongr)
        _ = W * (t ^ 46 * (64 * K)) * s / 32 := by ring
        _ ≤ 2 * (t ^ 80 * (W * θ)) * s / 32 := by gcongr
        _ < t ^ 80 * (s / 2) * (W * θ / 2) := by nlinarith [mul_pos h8 hs0]
        _ ≤ t ^ 80 * (s / 2) * ‖F x‖ := by gcongr
    rw [h4]
    nlinarith

end FurtherProofs.ContactClass.Stein
