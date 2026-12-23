/-
The size of solutions of a Cauchy-Riemann equation with a large antilinear term.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.MassivePlane

/-!
# The size of solutions of a massive equation

Solutions of `∂ₓ f + i ∂ᵧ f + r b f̄ = g` are at most a constant times the supremum of `g` over `r`,
for large `r`, when `b` changes slowly and is bounded away from zero: near each point `b` is almost
constant, and there the solution with a cut-off is the bounded one.

## Main results

* `FarFloer.Taubes.eq_zero_of_massive`: bounded solutions on the plane are zero.
* `FarFloer.Taubes.exists_norm_le_of_massive_on`: the size at the centre of a disc.
* `FarFloer.Taubes.exists_massive_estimate`: the size on the plane.
-/

open Complex InnerProductSpace Laplacian SeibergWitten.PlaneVortex Set StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace FarFloer.Taubes

/-- Bounded solutions of the massive equation on the plane are zero. -/
theorem eq_zero_of_massive {q : ℂ → ℂ} {m F : ℝ} (hq : ContDiff ℝ ∞ q) (hm : 0 < m)
    (hF : ∀ z, ‖q z‖ ≤ F) (h : ∀ z, fderiv ℝ q z 1 + I * fderiv ℝ q z I + m * conj (q z) = 0)
    (z : ℂ) : q z = 0 := by
  have h1 : wirtingerBar q = fun z => (-(m / 2) : ℂ) * conj (q z) := funext fun z => by
    rw [wirtingerBar]
    linear_combination h z / 2
  have h2 (z : ℂ) : Δ q z = (m ^ 2 : ℝ) * q z := by
    have h3 := hq.differentiable (by simp) z
    have hc : DifferentiableAt ℝ (fun z => conj (q z)) z := conjCLE.differentiableAt.comp z h3
    rw [laplacian_eq_wirtinger (contDiff_infty.1 hq 2).contDiffAt,
      ← LowDimensionalTopology.TwistedHodge.wirtinger_wirtingerBar_comm (contDiff_infty.1 hq 2), h1,
      (wirtinger_const_mul _ hc).1, (wirtinger_conj h3).1, h1]
    simp only [map_mul, map_neg, map_div₀, conj_ofReal, Complex.conj_ofNat, conj_conj, ofReal_pow]
    ring
  have h3 := norm_le_of_laplacian (contDiff_infty.1 hq 2) (pow_pos hm 2) hF
    (fun z => by rw [h2, sub_self, norm_zero]) z
  have h4 : 0 < m ^ 2 := by positivity
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h3 h4)

/-- The size of a solution with compact support. -/
private theorem exists_norm_le_of_massive : ∃ C : ℝ, ∀ (f : ℂ → ℂ) (m B : ℝ), ContDiff ℝ ∞ f →
    HasCompactSupport f → 0 < m →
      (∀ z, ‖fderiv ℝ f z 1 + I * fderiv ℝ f z I + m * conj (f z)‖ ≤ B) →
        ∀ z, m * ‖f z‖ ≤ C * B := by
  obtain ⟨ε, C, hε, h⟩ := exists_massive_solution
  refine ⟨C, fun f m B hf hc hm hB z => ?_⟩
  have hd (v : ℂ) : ContDiff ℝ ∞ fun z => fderiv ℝ f z v :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨k, hk, hk1, hk2⟩ := h m hm (fun _ => 1) contDiff_const
    (by simp only [sub_self]; exact HasCompactSupport.zero) (fun _ => by simpa using hε.le)
    (fun z => fderiv ℝ f z 1 + I * fderiv ℝ f z I + m * conj (f z))
    (((hd 1).add (contDiff_const.mul (hd I))).add
      (contDiff_const.mul (conjCLE.contDiff.comp hf)))
    (.intro hc.isCompact fun z hz => by
      have h1 := notMem_tsupport_iff_eventuallyEq.1 hz
      simp [h1.fderiv_eq, h1.self_of_nhds])
  obtain ⟨F, hF⟩ := hf.continuous.bounded_above_of_compact_support hc
  have h1 (z : ℂ) : k z - f z = 0 := by
    refine eq_zero_of_massive (hk.sub hf) hm (F := C * B / m + F) (fun z => ?_) (fun z => ?_) z
    · exact (norm_sub_le _ _).trans (add_le_add ((le_div_iff₀' hm).2 (hk2 B hB z)) (hF z))
    · rw [fderiv_fun_sub (hk.differentiable (by simp) z) (hf.differentiable (by simp) z), map_sub,
        sub_apply, sub_apply]
      linear_combination hk1 z
  rw [← sub_eq_zero.1 (h1 z)]
  exact hk2 B hB z

/-- Cut-offs about the points of the plane. -/
private theorem exists_cutoff : ∃ M : ℝ, 0 < M ∧ ∀ (z₀ : ℂ) (ρ : ℝ), 0 < ρ → ∃ χ : ℂ → ℝ,
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Metric.ball z₀ ρ ∧ χ z₀ = 1 ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ ∀ z, ‖fderiv ℝ χ z‖ ≤ M / ρ := by
  let φ : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨M, hM⟩ := (φ.contDiff.continuous_fderiv (n := ∞)
    (by simp)).bounded_above_of_compact_support (φ.hasCompactSupport.fderiv ℝ)
  refine ⟨|M| + 1, by positivity, fun z₀ ρ hρ => ?_⟩
  have hs : tsupport (fun z => φ (ρ⁻¹ • (z - z₀))) ⊆ Metric.closedBall z₀ (ρ / 2) := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    have h1 : ρ⁻¹ • (z - z₀) ∈ Metric.ball (0 : ℂ) (1 / 2) := φ.support_eq ▸ hz
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
      inv_mul_lt_iff₀ hρ] at h1
    rw [mem_closedBall_iff_norm]
    linarith
  refine ⟨fun z => φ (ρ⁻¹ • (z - z₀)),
    φ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹),
    (isCompact_closedBall z₀ (ρ / 2)).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (Metric.closedBall_subset_ball (half_lt_self hρ)), ?_, fun z => ⟨φ.nonneg, φ.le_one⟩,
    fun z => ?_⟩
  · exact φ.one_of_mem_closedBall (by simp [φ.rIn_pos.le])
  · have h1 : fderiv ℝ (fun z => φ (ρ⁻¹ • (z - z₀))) z = ρ⁻¹ • fderiv ℝ φ (ρ⁻¹ • (z - z₀)) :=
      (fderiv_comp_sub (f := fun z => φ (ρ⁻¹ • z)) z₀).trans (fderiv_comp_smul ρ⁻¹)
    rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [hM (ρ⁻¹ • (z - z₀)), le_abs_self M])
      (inv_pos.2 hρ).le

/-- The size of a solution at the centre of a disc. -/
theorem exists_norm_le_of_massive_on : ∃ C : ℝ, 0 < C ∧ ∀ (b f : ℂ → ℂ) (z₀ : ℂ) (r ρ L F B : ℝ),
    0 < r → 0 < ρ → b z₀ ≠ 0 → ContDiffOn ℝ ∞ f (Metric.ball z₀ ρ) →
      (∀ z ∈ Metric.ball z₀ ρ, ‖b z - b z₀‖ ≤ L) → (∀ z ∈ Metric.ball z₀ ρ, ‖f z‖ ≤ F) →
        (∀ z ∈ Metric.ball z₀ ρ, ‖fderiv ℝ f z 1 + I * fderiv ℝ f z I + r * b z * conj (f z)‖ ≤ B) →
          r * ‖b z₀‖ * ‖f z₀‖ ≤ C * (B + (1 / ρ + r * L) * F) := by
  obtain ⟨M, hM, hχ⟩ := exists_cutoff
  obtain ⟨C, hC⟩ := exists_norm_le_of_massive
  refine ⟨max C 1 * max (2 * M) 1, by positivity, fun b f z₀ r ρ L F B hr hρ hb hf hL hF hB => ?_⟩
  obtain ⟨χ, hχ1, hχ2, hχ3, hχ4, hχ5, hχ6⟩ := hχ z₀ ρ hρ
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (conj (b z₀) / ‖b z₀‖) two_pos
  have hb' : ‖b z₀‖ ≠ 0 := norm_ne_zero_iff.2 hb
  have hc1 : ‖c‖ = 1 := by
    have h1 := congrArg norm hc
    rw [norm_pow, norm_div, norm_conj, norm_real, norm_norm, div_self hb'] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 h1
  have hcb : c * b z₀ = conj c * ‖b z₀‖ := by
    have h1 : conj c * c = 1 := by rw [conj_mul', hc1]; simp
    have h2 : conj (b z₀) * b z₀ = ‖b z₀‖ ^ 2 := conj_mul' _
    have h3 : (‖b z₀‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hb'
    rw [eq_div_iff h3] at hc
    refine mul_right_cancel₀ h3 ?_
    linear_combination -(c * b z₀ * ‖b z₀‖) * h1 + conj c * h2 + conj c * b z₀ * hc
  have hz₀ : z₀ ∈ Metric.ball z₀ ρ := Metric.mem_ball_self hρ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z₀ hz₀)
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF z₀ hz₀)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL z₀ hz₀)
  have hs : tsupport (fun z => c * χ z * f z) ⊆ tsupport χ :=
    closure_mono fun z hz h => hz (by simp [h])
  have hfd {z : ℂ} (hz : z ∈ Metric.ball z₀ ρ) : ContDiffAt ℝ ∞ f z :=
    hf.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have hχ' : ContDiff ℝ ∞ fun z => (χ z : ℂ) := ofRealCLM.contDiff.comp hχ1
  have h1 := hC (fun z => c * χ z * f z) (r * ‖b z₀‖) (B + (2 * M / ρ + r * L) * F)
    (contMDiff_iff_contDiff.1 <| contMDiff_of_tsupport fun z hz => ContDiffAt.contMDiffAt <|
      (contDiff_const.mul hχ').contDiffAt.mul (hfd (hχ3 (hs hz))))
    (hχ2.mono' (subset_closure.trans hs)) (by positivity) (fun z => ?_) z₀
  · rw [hχ4, ofReal_one, mul_one, norm_mul, hc1, one_mul] at h1
    refine h1.trans (mul_le_mul (le_max_left C 1) ?_ (by positivity) (by positivity) |>.trans_eq
      (mul_assoc _ _ _).symm)
    have h2 : 2 * M / ρ * F ≤ max (2 * M) 1 * (1 / ρ * F) := by
      rw [div_eq_mul_one_div, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h3 : B + r * L * F ≤ max (2 * M) 1 * (B + r * L * F) :=
      le_mul_of_one_le_left (by positivity) (le_max_right _ _)
    linarith
  · by_cases hz : z ∈ tsupport χ
    · have hz' := hχ3 hz
      have h2 (v : ℂ) : fderiv ℝ (fun z => c * χ z * f z) z v =
          c * (χ z * fderiv ℝ f z v + fderiv ℝ χ z v * f z) := by
        have h3 := ((ofRealCLM.hasFDerivAt.comp z (hχ1.differentiable (by simp)
          z).hasFDerivAt).const_mul c).mul ((hfd hz').differentiableAt (by simp)).hasFDerivAt
        rw [HasFDerivAt.fderiv (f := fun z => c * χ z * f z) h3]
        simp
        ring
      have h3 : fderiv ℝ (fun z => c * χ z * f z) z 1 + I * fderiv ℝ (fun z => c * χ z * f z) z I +
          (r * ‖b z₀‖ : ℝ) * conj (c * χ z * f z) =
            c * (χ z * (fderiv ℝ f z 1 + I * fderiv ℝ f z I + r * b z * conj (f z)) +
              (fderiv ℝ χ z 1 + I * fderiv ℝ χ z I) * f z -
                r * (b z - b z₀) * (χ z * conj (f z))) := by
        rw [h2, h2, map_mul, map_mul, conj_ofReal]
        push_cast
        linear_combination -(r * χ z * conj (f z)) * hcb
      rw [h3, norm_mul, hc1, one_mul]
      have h4 : ‖(χ z : ℂ)‖ ≤ 1 := by
        rw [norm_real, Real.norm_of_nonneg (hχ5 z).1]
        exact (hχ5 z).2
      have h5 (v : ℂ) (hv : ‖v‖ = 1) : ‖((fderiv ℝ χ z v : ℝ) : ℂ)‖ ≤ M / ρ := by
        simpa [hv] using (fderiv ℝ χ z).le_of_opNorm_le (hχ6 z) v
      have h6 : ‖(fderiv ℝ χ z 1 : ℂ) + I * fderiv ℝ χ z I‖ ≤ 2 * M / ρ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_I, one_mul, mul_div_assoc, two_mul]
        exact add_le_add (h5 1 norm_one) (h5 I norm_I)
      refine (norm_sub_le _ _).trans ?_
      rw [show B + (2 * M / ρ + r * L) * F = B + 2 * M / ρ * F + r * L * F by ring]
      refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans (hB z hz')
      · rw [norm_mul]
        exact mul_le_mul h6 (hF z hz') (norm_nonneg _) (by positivity)
      · rw [norm_mul, norm_mul, norm_mul, norm_conj, norm_real, Real.norm_of_nonneg hr.le]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hL z hz') hr.le)
          ((mul_le_of_le_one_left (norm_nonneg _) h4).trans (hF z hz')) (by positivity)
            (by positivity)
    · have h2 := notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hs h)
      simp [h2.fderiv_eq, h2.self_of_nhds]
      positivity

/-- **The size of bounded solutions** for a coefficient that changes slowly. -/
theorem exists_massive_estimate (L : ℝ) : ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
    ∀ b f : ℂ → ℂ, ContDiff ℝ ∞ b →
      (∀ z, 1 / 2 ≤ ‖b z‖ ∧ ‖b z‖ ≤ 2 ∧ ‖fderiv ℝ b z‖ ≤ L) → ContDiff ℝ ∞ f →
      (∃ B : ℝ, ∀ z, ‖f z‖ ≤ B) → ∀ B : ℝ,
        (∀ z, ‖fderiv ℝ f z 1 + I * fderiv ℝ f z I + r * b z * conj (f z)‖ ≤ B) →
          ∀ z, r * ‖f z‖ ≤ C * B := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_of_massive_on
  set ρ := (8 * C * (|L| + 1))⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨4 * C, 8 * C / ρ, by positivity, fun r hr b f hb hb' hf ⟨F, hF⟩ B hB => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hbdd : BddAbove (range fun z => ‖f z‖) := ⟨F, forall_mem_range.2 hF⟩
  set S := ⨆ z, ‖f z‖ with hS
  have hS1 (z : ℂ) : ‖f z‖ ≤ S := le_ciSup hbdd z
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS1 0)
  have h1 (z₀ : ℂ) : r / 2 * ‖f z₀‖ ≤ C * B + r / 4 * S := by
    have h2 := h b f z₀ r ρ (8 * C)⁻¹ S B hr0 hρ0 (norm_pos_iff.1 (by linarith [(hb' z₀).1]))
      hf.contDiffOn (fun z hz => ?_) (fun z _ => hS1 z) fun z _ => hB z
    · have h3 : C * (1 / ρ) ≤ r / 8 := by
        rw [div_le_iff₀ hρ0] at hr
        rw [mul_one_div, div_le_iff₀ hρ0]
        linarith
      have h4 : r / 2 * ‖f z₀‖ ≤ r * ‖b z₀‖ * ‖f z₀‖ :=
        mul_le_mul_of_nonneg_right (by nlinarith [(hb' z₀).1]) (norm_nonneg _)
      have h5 : C * (r * (8 * C)⁻¹) = r / 8 := by field_simp
      calc r / 2 * ‖f z₀‖ ≤ C * B + (C * (1 / ρ) + C * (r * (8 * C)⁻¹)) * S := by linarith
        _ ≤ C * B + (r / 8 + r / 8) * S := by rw [h5]; gcongr
        _ = _ := by ring
    · have h3 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun w _ => hb.differentiable (by simp) w) (fun w _ => (hb' w).2.2) (mem_univ z₀)
        (mem_univ z)
      refine h3.trans ((mul_le_mul ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))
        (mem_ball_iff_norm.1 hz).le (norm_nonneg _) (by positivity)).trans_eq ?_)
      rw [hρ]
      field_simp
  intro z
  have h2 : r / 2 * S ≤ C * B + r / 4 * S := by
    rw [hS, Real.mul_iSup_of_nonneg (by positivity)]
    exact ciSup_le h1
  have h3 := mul_le_mul_of_nonneg_left (hS1 z) hr0.le
  linarith

end FarFloer.Taubes
