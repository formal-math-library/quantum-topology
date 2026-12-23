/-
The volume of small balls of a space of orbits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OrbitChart

/-!
# Small balls of a space of orbits

The volume of a small ball of a space of orbits of dimension `k` is at most a multiple of the `k`-th
power of its radius.  The factor depends on `k` only.

## Main definition

* `FurtherProofs.InstantonKnot.ballFactor k`: the factor.

## Main result

* `FurtherProofs.InstantonKnot.IsOrbitChart.exists_forall_measure_ball_le`
-/

open MeasureTheory Set Filter Asymptotics Topology Metric
open scoped NNReal ENNReal
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The factor in the bound of the volumes of small balls. -/
def ballFactor (k : ℕ) : ℝ≥0∞ := 2 * 4 ^ k * volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)

theorem ballFactor_lt_top (k : ℕ) : ballFactor k < ⊤ :=
  ENNReal.mul_lt_top (by simp [ENNReal.mul_lt_top]) measure_ball_lt_top

variable {k : ℕ} {G S : Type*} [Group G] [MulAction G S] [PseudoEMetricSpace S]
  [IsIsometricSMul G S] {ω : S → S → EuclideanSpace ℝ (Fin k)} {V : Set (EuclideanSpace ℝ (Fin k))}
  {γ : EuclideanSpace ℝ (Fin k) → S}

omit [IsIsometricSMul G S] in
/-- Solutions near `γ s` have parameters near `s`, measured by the derivative at `s`. -/
private theorem IsOrbitChart.exists_forall_norm_le (h : IsOrbitChart G edist ω V γ)
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V)
    (hfirst : ∀ c : ℝ≥0, 0 < c → ∀ᶠ p in 𝓝 (γ s, γ s), (∃ g : G, g • p.1 = p.2) →
      ENNReal.ofReal ‖ω (γ s) p.1 - ω (γ s) p.2‖ ≤ c * (edist p.1 (γ s) + edist p.2 (γ s)))
    (hle : ∀ᶠ y in 𝓝 (γ s), ENNReal.ofReal ‖ω (γ s) y‖ ≤ edist y (γ s))
    {L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hL : HasFDerivAt (fun u => ω (γ s) (γ u)) (L : _ →L[ℝ] EuclideanSpace ℝ (Fin k)) s)
    {N : Set (EuclideanSpace ℝ (Fin k))} (hN : N ∈ 𝓝 s) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ d : ℝ≥0, d ≤ δ → ∀ y, edist y (γ s) < d →
      ∃ t ∈ N, ‖L (t - s)‖ ≤ 4 * d ∧ ∃ g : G, g • γ t = y := by
  obtain ⟨C, hC⟩ := h.speed s hs
  have hω : ω (γ s) (γ s) = 0 := by
    have h1 := hle.self_of_nhds
    rwa [edist_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, norm_le_zero_iff] at h1
  set ℓ : ℝ≥0 := ‖(L.symm : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))‖₊ + 1 with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hLs (v : EuclideanSpace ℝ (Fin k)) : ‖v‖ ≤ ℓ * ‖L v‖ := by
    have h1 := (L.symm : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).le_opNorm (L v)
    rw [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hℓ, NNReal.coe_add, coe_nnnorm]
    exact le_add_of_nonneg_right zero_le_one
  set c : ℝ≥0 := min 1 (1 / (4 * (C + 1) * ℓ)) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast min_le_left _ _
  have hcC : (c : ℝ) * C * ℓ ≤ 1 / 4 := by
    have h1 : c * (4 * (C + 1) * ℓ) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    have h2 : (c : ℝ) * (4 * (C + 1) * ℓ) ≤ 1 := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ c * ℓ := by positivity
    nlinarith
  have hder := (hasFDerivAt_iff_isLittleO.1 hL).def (show (0 : ℝ) < 1 / (4 * ℓ) by positivity)
  have hf := hfirst c hc0
  rw [nhds_prod_eq] at hf
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 hf
  have hN' := inter_mem hN (((h.continuousOn.continuousAt (h.isOpen.mem_nhds hs)).eventually hp).and
    (hC.and hder))
  obtain ⟨δ, hδ, hball⟩ := EMetric.mem_nhds_iff.1 ((h.absorbing s hs _ hN').and (hq.and hle))
  obtain ⟨r, hr, hrδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
  refine ⟨r, ENNReal.coe_pos.1 hr, fun d hd y hy => ?_⟩
  obtain ⟨⟨t, ⟨htN, htp, htC, ht⟩, g, hg⟩, hyq, hy1⟩ :=
    hball (hy.trans ((ENNReal.coe_le_coe.2 hd).trans_lt hrδ))
  refine ⟨t, htN, ?_, g, hg⟩
  have h1 : ‖ω (γ s) (γ t) - ω (γ s) y‖ ≤ c * (C * ‖t - s‖ + d) := by
    have h2 := (hpq htp hyq ⟨g, hg⟩).trans (mul_le_mul_right (add_le_add htC hy.le) _)
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2.trans_eq ?_)
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_mul c.coe_nonneg,
      ENNReal.ofReal_add (by positivity) d.coe_nonneg, ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  have h2 : ‖ω (γ s) y‖ ≤ d :=
    (ENNReal.ofReal_le_ofReal_iff d.2).1 ((hy1.trans hy.le).trans_eq ENNReal.ofReal_coe_nnreal.symm)
  rw [hω, sub_zero] at ht
  have h3 := hLs (t - s)
  have h4 : ‖L (t - s)‖ ≤ ‖ω (γ s) y‖ + ‖ω (γ s) (γ t) - ω (γ s) y‖ +
      ‖ω (γ s) (γ t) - L (t - s)‖ := by
    have h5 : L (t - s) = ω (γ s) y + (ω (γ s) (γ t) - ω (γ s) y) -
        (ω (γ s) (γ t) - L (t - s)) := by abel
    conv_lhs => rw [h5]
    exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have h6 : 1 / (4 * (ℓ : ℝ)) * ‖t - s‖ ≤ 1 / 4 * ‖L (t - s)‖ := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have h7 : (c : ℝ) * (C * ‖t - s‖) ≤ 1 / 4 * ‖L (t - s)‖ := by
    calc (c : ℝ) * (C * ‖t - s‖) ≤ c * (C * (ℓ * ‖L (t - s)‖)) := by gcongr
      _ = c * C * ℓ * ‖L (t - s)‖ := by ring
      _ ≤ _ := by gcongr
  have h8 : (c : ℝ) * d ≤ d := mul_le_of_le_one_left d.2 hc1
  have h9 : ‖ω (γ s) (γ t) - L (t - s)‖ ≤ 1 / (4 * (ℓ : ℝ)) * ‖t - s‖ := ht
  linarith

/-- **The volume of small balls** of a space of orbits. -/
theorem IsOrbitChart.exists_forall_measure_ball_le (h : IsOrbitChart G edist ω V γ)
    {μ : Measure (OrbitSpace G S)}
    (hμ : IsDensityChart μ volume V (fun s => OrbitSpace.mk (γ s)) (orbitDensity ω γ))
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V)
    (hfirst : ∀ c : ℝ≥0, 0 < c → ∀ᶠ p in 𝓝 (γ s, γ s), (∃ g : G, g • p.1 = p.2) →
      ENNReal.ofReal ‖ω (γ s) p.1 - ω (γ s) p.2‖ ≤ c * (edist p.1 (γ s) + edist p.2 (γ s)))
    (hle : ∀ᶠ y in 𝓝 (γ s), ENNReal.ofReal ‖ω (γ s) y‖ ≤ edist y (γ s)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ d : ℝ≥0, d ≤ δ →
      μ {q | edist q (OrbitSpace.mk (γ s)) < d} ≤ ballFactor k * d ^ k := by
  obtain ⟨L, hL⟩ := h.velocity s hs
  have hg : orbitDensity ω γ s = |(L : _ →L[ℝ] EuclideanSpace ℝ (Fin k)).det| := by
    rw [orbitDensity, hL.fderiv]
  have hg0 : 0 < orbitDensity ω γ s := by
    rw [hg]
    exact abs_pos.2 L.toLinearEquiv.isUnit_det'.ne_zero
  have hnear : ∀ᶠ t in 𝓝 s, orbitDensity ω γ t ≤ 2 * orbitDensity ω γ s :=
    ((h.continuousOn_density.continuousAt (h.isOpen.mem_nhds hs)).eventually_lt_const
      (by linarith)).mono fun t ht => ht.le
  obtain ⟨U, hU, hUo, hsU⟩ := _root_.mem_nhds_iff.1 (inter_mem hnear (h.isOpen.mem_nhds hs))
  obtain ⟨δ, hδ, hδU⟩ := h.exists_forall_norm_le hs hfirst hle hL (hUo.mem_nhds hsU)
  refine ⟨δ, hδ, fun d hd => ?_⟩
  let A : Set (EuclideanSpace ℝ (Fin k)) := U ∩ {t | ‖L (t - s)‖ ≤ 4 * d}
  have hA : MeasurableSet A := hUo.measurableSet.inter (isClosed_le (by fun_prop)
    continuous_const).measurableSet
  have hsub : {q : OrbitSpace G S | edist q (OrbitSpace.mk (γ s)) < d} ⊆
      (fun t => OrbitSpace.mk (γ t)) '' A := by
    intro q hq
    obtain ⟨y, rfl⟩ := q.exists_mk_eq
    obtain ⟨g, hg⟩ := OrbitSpace.edist_mk_lt_iff.1 hq
    obtain ⟨t, ht, ht', g', hg'⟩ := hδU d hd _ hg
    refine ⟨t, ⟨ht, ht'⟩, OrbitSpace.mk_eq_iff.2 ⟨g⁻¹ * g', ?_⟩⟩
    rw [mul_smul, hg', inv_smul_smul]
  refine (measure_mono hsub).trans ?_
  rw [hμ.measure_image hA fun t ht => (hU ht.1).2]
  set D : ℝ≥0∞ := ENNReal.ofReal |(L : _ →L[ℝ] EuclideanSpace ℝ (Fin k)).det| with hD
  have hvol : D * volume A ≤ (4 * d) ^ k * volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
    have h1 : A ⊆ (fun t => t + -s) ⁻¹' (L ⁻¹' closedBall 0 (4 * d)) := fun t ht => by
      simpa [sub_eq_add_neg] using ht.2
    refine (mul_le_mul_right (measure_mono h1) D).trans_eq ?_
    rw [measure_preimage_add_right, Measure.addHaar_preimage_continuousLinearEquiv,
      Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin, ← mul_assoc]
    have h2 : |(L : _ →L[ℝ] EuclideanSpace ℝ (Fin k)).det| *
        |LinearMap.det (L.symm : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))| = 1 := by
      rw [← abs_mul, ← abs_one]
      exact congrArg abs L.toLinearEquiv.det_mul_det_symm
    rw [hD, ← ENNReal.ofReal_mul (abs_nonneg _), h2, ENNReal.ofReal_one, one_mul,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity)]
    simp
  calc ∫⁻ t in A, ENNReal.ofReal (orbitDensity ω γ t)
      ≤ ∫⁻ _ in A, 2 * D := by
        refine setLIntegral_mono measurable_const fun t ht => ?_
        refine (ENNReal.ofReal_le_ofReal (hU ht.1).1).trans_eq ?_
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, hg]
    _ = 2 * (D * volume A) := by rw [setLIntegral_const, mul_assoc]
    _ ≤ 2 * ((4 * d) ^ k * volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)) := by gcongr
    _ = ballFactor k * d ^ k := by rw [ballFactor, mul_pow]; ring

end FurtherProofs.InstantonKnot
