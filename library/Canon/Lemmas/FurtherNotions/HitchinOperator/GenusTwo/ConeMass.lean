/-
The total mass of the density of homogeneous coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameLinear
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.RicciUnique
import Canon.Lemmas.FurtherNotions.HitchinOperator.ChartVolume
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeAffine

/-!
# The total mass of the density of homogeneous coordinates

The homogeneous coordinates give the moduli space for `(2, 2, 0)` a second volume.  In an affine
chart this is the Lebesgue measure times a power of the norm of one coordinate, so its total mass is
finite and locally bounded in the point of Teichmüller space.

## Main result

* `FurtherNotions.HitchinOperator.exists_lintegral_exp_coneDensity_le`
-/

open FurtherTheory.Faithful MeasureTheory QuantumRep.SUn Set Topology
open scoped ENNReal Manifold NNReal

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {N : ℕ} {Q : QuantumModuli 2 2 0} {C : TeichmullerCoordinates 2 N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}

/-- Homogeneous coordinates are locally bounded in the point of Teichmüller space. -/
theorem exists_eventually_norm_le (hZ : IsMovingFrame Q C V Z) {y₀ : EuclideanSpace ℝ (Fin N)}
    (hy₀ : y₀ ∈ V) : ∃ R, ∀ᶠ y in 𝓝 y₀, ∀ p, ‖Z y p‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_range (hZ.continuous_frame y₀ hy₀)).isBounded.exists_norm_le
  refine ⟨R + 1, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ p ∈ (univ : Set Q.Total), ‖Z y p‖ < R + 1 :=
    isCompact_univ.eventually_forall_of_forall_eventually fun p _ =>
      ((hZ.continuousOn_frame.continuousAt ((hZ.isOpen.prod isOpen_univ).mem_nhds
        ⟨hy₀, mem_univ p⟩)).norm).eventually_lt continuousAt_const
          ((hR _ ⟨p, rfl⟩).trans_lt (lt_add_one R))
  exact h1.mono fun y hy p => (hy p (mem_univ p)).le

/-- The density of homogeneous coordinates, times the volume form, in an affine chart. -/
theorem exp_coneDensity_mul_norm_det_le (hF : IsHitchinFrame Q C V Z q)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ V) {R : ℝ} (hR : ∀ p, ‖Z y p‖ ≤ R) {j : Fin 4}
    {c : OpenPartialHomeomorph (irreducibleModuli 2 2 0) (Fin 3 → ℂ)}
    (hc : IsAffineChart Q (C.lift y) (C.isTeichmullerPoint_lift y) (Z y) j c) {z : Fin 3 → ℂ}
    (hz : z ∈ c.target) : letI := Q.charted
    Real.exp (coneDensity Z y (c.symm z)) *
        ‖(kahlerMatrix (𝓡 (moduliDim 2 2)) Q.form c.symm z).det‖ ≤
      (2 * R) ^ 8 * (1 + ‖z‖) ^ (-8 : ℝ) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨p, hpz⟩ := surjective_projIrr Q (c.symm z)
  have hp : Z y p.1 j ≠ 0 := (hc.mem_source_iff p).1 (hpz ▸ c.map_target hz)
  have hcp : c (Q.projIrr p) = z := by rw [hpz, c.right_inv hz]
  have h1 := coneDensity_affineChart hF hy hc hp
  rw [hcp, hpz] at h1
  have hD := Complex.pos_iff.1 ((isKahlerForm_form Q (C.isTeichmullerPoint_lift y)).posDef
    (hc.isHolomorphicChart.isHolomorphicParam hz)).det_pos
  set D := (kahlerMatrix (𝓡 (moduliDim 2 2)) Q.form c.symm z).det
  have hD' : ‖D‖ = D.re := by
    rw [← Complex.re_eq_norm.2 (Complex.nonneg_iff.2 ⟨hD.1.le, hD.2⟩)]
  have h0 : 0 < ‖Z y p.1 j‖ := norm_pos_iff.2 hp
  have h2 : Real.exp (coneDensity Z y (c.symm z)) * ‖D‖ = ‖Z y p.1 j‖ ^ 8 := by
    rw [h1, hD', Real.exp_sub, Real.exp_log hD.1, div_mul_cancel₀ _ hD.1.ne', mul_comm (4 : ℝ),
      Real.exp_mul, Real.exp_log (by positivity)]
    norm_num [← pow_mul]
  have h3 : ‖z‖ ≤ R / ‖Z y p.1 j‖ :=
    (pi_norm_le_iff_of_nonneg (div_nonneg ((norm_nonneg _).trans (hR p.1)) h0.le)).2 fun i => by
      rw [← hcp, hc.apply_projIrr, norm_div]
      gcongr
      exact (norm_le_pi_norm _ _).trans (hR _)
  have h4 : ‖Z y p.1 j‖ ≤ 2 * R * (1 + ‖z‖)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [(le_div_iff₀ h0).1 h3, (norm_le_pi_norm (Z y p.1) j).trans (hR p.1)]
  rw [h2, Real.rpow_neg (by positivity), Real.rpow_ofNat, ← inv_pow, ← mul_pow]
  exact pow_le_pow_left₀ h0.le h4 8

/-- **The total mass** of the density of homogeneous coordinates is locally bounded. -/
theorem exists_lintegral_exp_coneDensity_le (hF : IsHitchinFrame Q C V Z q)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ V) :
    letI := Q.charted
    letI := Q.isManifold
    letI : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
    haveI : BorelSpace (irreducibleModuli 2 2 0) := ⟨rfl⟩
    ∀ vol : Manifold.LiouvilleMeasure (𝓡 (moduliDim 2 2)) fun m =>
        (2 * Real.pi) • Q.symplecticForm m,
      ∃ K : ℝ≥0, ∀ᶠ y in 𝓝 y₀,
        ∫⁻ m, ENNReal.ofReal (Real.exp (coneDensity Z y m)) ∂vol.μ ≤ K := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
  have : BorelSpace (irreducibleModuli 2 2 0) := ⟨rfl⟩
  have := HitchinFormula.secondCountableTopology_moduli (g := 2) (n := 2) (d := 0)
  have := nonempty_irrTotal Q
  intro vol
  obtain ⟨R, hR⟩ := exists_eventually_norm_le hF.toIsMovingFrame hy₀
  obtain ⟨a, ha, hvol⟩ := exists_forall_lintegral_holomorphicChart (r := 3) (Ω₀ := Q.form) rfl
    (fun _ _ _ => rfl) vol
  set K : ℝ≥0∞ := ∑ _j : Fin 4, ENNReal.ofReal (a * (2 * R) ^ 8) *
    ∫⁻ z : Fin 3 → ℂ, ENNReal.ofReal ((1 + ‖z‖) ^ (-8 : ℝ)) with hK
  have hK' : K ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (finite_integral_one_add_norm (by simp [finrank_real_of_complex]; norm_num)).ne
  refine ⟨K.toNNReal, ?_⟩
  filter_upwards [hR, hF.isOpen.mem_nhds hy₀] with y hyR hy
  rw [ENNReal.coe_toNNReal hK']
  obtain ⟨F, hFZ⟩ := hF.toIsMovingFrame.exists_projectiveFrame rfl hy
    ((hasProjectiveFrames_genusTwo Q).nonempty _ _).some
  choose c hc using fun j => exists_isAffineChart F j
  rw [hFZ] at hc
  have hcov : ⋃ j, (c j).source = univ := eq_univ_of_forall fun m => by
    obtain ⟨p, rfl⟩ := surjective_projIrr Q m
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (hF.ne_zero y hy p.1)
    exact mem_iUnion.2 ⟨j, ((hc j).mem_source_iff p).2 hj⟩
  have hf : Measurable fun m => ENNReal.ofReal (Real.exp (coneDensity Z y m)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (isSmoothFunction_coneDensity hF hy rfl).continuous.measurable)
  rw [← setLIntegral_univ, ← hcov]
  refine (lintegral_iUnion_le _ _).trans ?_
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [hvol _ (isKahlerForm_form Q (C.isTeichmullerPoint_lift y)) _ (hc j).isHolomorphicChart _ hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono_ae' (c j).open_target.measurableSet (.of_forall fun z hz => ?_)).trans
    (setLIntegral_le_lintegral _ _)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity), mul_left_comm,
    mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (exp_coneDensity_mul_norm_det_le hF hy hyR (hc j) hz) ha.le)

end FurtherNotions.HitchinOperator

end
