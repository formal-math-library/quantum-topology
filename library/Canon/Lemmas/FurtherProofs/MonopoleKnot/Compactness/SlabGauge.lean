/-
The Coulomb gauge of a monopole trajectory of bounded energy.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.CoulombForm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SliceGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SobolevProduct

/-!
# The Coulomb gauge of a trajectory

In Coulomb gauge over a slab the connection of a trajectory of bounded energy is bounded in `L²_1`,
hence in `L⁴`.  So the derivatives of the spinor differ from its covariant derivatives by functions
which are bounded in `L²`.

## Main results

* `FurtherProofs.MonopoleKnot.exists_coulomb_of_integral_le`: paths of bounded energy.
* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_coulomb`: trajectories.
-/

open scoped ContDiff Quaternion NNReal
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **The Coulomb gauge of a path of bounded energy.** -/
theorem exists_coulomb_of_integral_le [T2Space Y] (R : ℝ) {a a' b' b : ℝ} (ha : a < a')
    (hab : a' ≤ b') (hb : b' < b) : ∃ C : ℝ≥0, ∀ (z : ℝ → MonopoleFloer.Field Y) (g : Y → ℂ),
      IsSmoothFamily z → g ∈ gaugeGroup Y →
      ∫ t in a..b, (sliceEnergy he u (z t) + fieldNorm e 0 (timeDeriv 1 z t) ^ 2 +
        fieldNorm e 0 (gaugeField he u g (z t)) ^ 2) ≤ R →
      ∃ θ : ℝ → Y → ℝ,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
        (∀ x, x.1 ∈ Icc a' b' → slabDivergence he (phaseTime θ) (turnPath he u θ g z) x = 0) ∧
        sobolevSize (cylinderFrame e) (Icc a' b' ×ˢ univ) 1
          (slabField (phaseTime θ) (turnPath he u θ g z)) ≤ C := by
  have hdir := contMDiff_direction he u hu hu0
  have hce := isLocalFrameOn_cylinderFrame he
  have hKc : IsCompact (Icc a' b' ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨C₁, hC₁⟩ := exists_coulombForm he hdir R ha hab hb
  obtain ⟨K, hK0, hK⟩ := exists_norm_frameDeriv_le_spinorDeriv he hdir hu0
  obtain ⟨C₂, hC₂⟩ := exists_sobolevSize_slabField_le he hKc 1
  obtain ⟨C₃, hC₃⟩ := exists_eLpNorm_four_le ℝ (by simp) hce hKc
    ((isCompact_Icc (a := a) (b := b)).prod isCompact_univ) (K' := Icc a b ×ˢ (univ : Set Y)) (by
      rw [interior_prod_eq, interior_Icc, interior_univ]
      exact prod_mono (Icc_subset_Ioo ha hb) subset_rfl)
  set q₁ : ℝ≥0 := (R ^ ((2 : ℕ) : ℝ)⁻¹).toNNReal
  set q₂ : ℝ≥0 := (((1 + K) ^ 2 * R) ^ ((2 : ℕ) : ℝ)⁻¹).toNNReal
  set q₄ : ℝ≥0 := (R ^ ((4 : ℕ) : ℝ)⁻¹).toNNReal
  refine ⟨C₂ * (C₁ + (q₁ + 4 * (q₂ + C₃ * C₁ * q₄))), fun z g hz hg hR => ?_⟩
  set w := fun t => gaugeField he u g (z t) with hw
  have hws : IsSmoothFamily w :=
    isSmoothFamily_gaugeField he hu hu0 hz (contMDiff_family_of_point hg.1) fun _ => hg.2
  set D := fun p : ℝ × Y => sliceDensity he u (z p.1) p.2 + (‖(timeDeriv 1 z p.1).2 p.2‖ ^ 2 +
    ∑ i, (timeDeriv 1 z p.1).1 p.2 i ^ 2) + (‖(w p.1).2 p.2‖ ^ 2 + ∑ i, (w p.1).1 p.2 i ^ 2) with hD
  have hc : ∀ {v : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily v → Continuous fun p : ℝ × Y =>
      ‖(v p.1).2 p.2‖ ^ 2 + ∑ i, (v p.1).1 p.2 i ^ 2 := fun hv => (hv.2.continuous.norm.pow 2).add
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv.1.continuous).pow 2)
  have h1 := continuous_sliceDensity he hdir hz
  have h2 := hc (isSmoothFamily_timeDeriv hz 1)
  have h3 := hc hws
  have hDc : Continuous D := (h1.add h2).add h3
  have hDR : ∫ t in a..b, ∫ y, D (t, y) ∂frameVolume e ≤ R := by
    have hi : ∀ {F : ℝ × Y → ℝ}, Continuous F → ∀ t,
        Integrable (fun y => F (t, y)) (frameVolume e) := fun hF t =>
      integrable_frameVolume he (hF.comp (f := fun y : Y => (t, y)) (by fun_prop))
    have h4 : ∀ t, ∫ y, D (t, y) ∂frameVolume e = sliceEnergy he u (z t) +
        fieldNorm e 0 (timeDeriv 1 z t) ^ 2 + fieldNorm e 0 (w t) ^ 2 := fun t => by
      rw [fieldNorm_zero_sq, fieldNorm_zero_sq, sliceEnergy]
      exact (integral_add (hi (h1.add h2) t) (hi h3 t)).trans
        (congrArg (· + _) (integral_add (hi h1 t) (hi h2 t)))
    simpa only [h4] using hR
  obtain ⟨θ, B, U, hθ, hB, hU, hU', hBU, hdiv, hsize⟩ := hC₁ w D hws hDc (fun p => by
    have h4 : ∑ k, starCurvature he u (w p.1).1 p.2 k ^ 2 ≤ sliceDensity he u (z p.1) p.2 := by
      rw [← sliceDensity_gaugeField he hu hu0 hg (isSmoothField_slice hz p.1)]
      exact le_add_of_nonneg_left (by positivity)
    have h5 := sq_nonneg ‖(w p.1).2 p.2‖
    have h6 := sq_nonneg ‖(timeDeriv 1 z p.1).2 p.2‖
    rw [timeDeriv_gaugeField he g hz]
    simp only [hD, turnField]
    linarith) hDR
  set Θ : ℝ → Y → ℝ := fun t y => θ (t, y)
  have hW := isSmoothFamily_turnPath he hu hu0 (θ := Θ) hθ hg hz
  have hc := contMDiff_phaseTime he (θ := Θ) hθ
  have hBc : ∀ i p, p.1 ∈ U → (slabField (phaseTime Θ) (turnPath he u Θ g z) p).fst i = B i p :=
    fun i p hp => by
      rw [hBU i p hp]
      refine Fin.cases ?_ (fun k => ?_) i
      · rw [PropertyP.frameDeriv_cylinderFrame_zero (hθ.mdifferentiableAt (by simp))]
        exact (zero_sub _).symm
      · rw [PropertyP.frameDeriv_cylinderFrame_succ (hθ.mdifferentiableAt (by simp))]
        show (turnPath he u Θ g z p.1).1 p.2 k = (w p.1).1 p.2 k - _
        rw [turnPath_eq_orbitPath he hu0 hθ hg]
        simp only [orbitPath, hw, Θ]
        ring
  refine ⟨Θ, hθ, fun x hx => ?_, ?_⟩
  · rw [← hdiv x hx]
    refine Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) ?_
      (congrArg (_ * ·) (hBc i x (hU' hx)))
    exact congrArg (fun L : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) x →L[ℝ] ℝ => L (cylinderFrame e i x))
      (Filter.eventuallyEq_of_mem ((hU.prod isOpen_univ).mem_nhds ⟨hU' hx, mem_univ _⟩)
        fun p hp => hBc i p hp.1).mfderiv_eq
  set Φ : ℝ × Y → ℍ[ℝ] := fun p => (turnPath he u Θ g z p.1).2 p.2
  have hμ : (frameVolume (cylinderFrame e)).restrict (Icc a' b' ×ˢ univ) ≤
      (frameVolume (cylinderFrame e)).restrict (Icc a b ×ˢ univ) :=
    Measure.restrict_mono (prod_mono (Icc_subset_Icc ha.le hb.le) subset_rfl) le_rfl
  have hab' : a ≤ b := by linarith
  have hn := fun y => direction_sq_add_sq_add_sq he u (hu0 y)
  have hgt := phaseTurn_mem_gaugeGroup (θ := Θ) hθ hg
  have hΦ : ∀ p : ℝ × Y, ‖Φ p‖ = ‖(z p.1).2 p.2‖ := fun p =>
    norm_spinorSMul (hn p.2) ((hgt p.1).2 p.2) _
  have hD2 : ∀ p, sliceDensity he u (z p.1) p.2 ≤ D p ∧ ‖(timeDeriv 1 z p.1).2 p.2‖ ^ 2 ≤ D p ∧
      ‖Φ p‖ ^ 2 ≤ D p := fun p => by
    have h4 := sliceDensity_nonneg he u (z p.1) p.2
    have h5 : ‖(w p.1).2 p.2‖ = ‖Φ p‖ := (norm_spinorSMul (hn p.2) (hg.2 p.2) _).trans (hΦ p).symm
    have h6 : 0 ≤ ∑ i, (timeDeriv 1 z p.1).1 p.2 i ^ 2 := by positivity
    have h7 : 0 ≤ ∑ i, (w p.1).1 p.2 i ^ 2 := by positivity
    have h8 := sq_nonneg ‖(timeDeriv 1 z p.1).2 p.2‖
    have h9 := sq_nonneg ‖Φ p‖
    simp only [hD, h5]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hΦ2 : eLpNorm Φ 2 ((frameVolume (cylinderFrame e)).restrict (Icc a' b' ×ˢ univ)) ≤ q₁ :=
    (eLpNorm_mono_measure _ hμ).trans (eLpNorm_slab_le he hW.2.continuous hDc two_ne_zero hab'
      (fun p _ => (hD2 p).2.2) hDR)
  have hΦ4 : eLpNorm Φ 4 ((frameVolume (cylinderFrame e)).restrict (Icc a' b' ×ˢ univ)) ≤ q₄ :=
    (eLpNorm_mono_measure _ hμ).trans (eLpNorm_slab_le he hW.2.continuous hDc four_ne_zero hab'
      (fun p _ => le_trans (by
        rw [hΦ]
        exact (le_add_of_nonneg_left (by positivity)).trans
          (le_add_of_nonneg_right (by positivity))) (hD2 p).1) hDR)
  have hB1 : ∀ i, sobolevSize (cylinderFrame e) univ 1 (B i) ≤ C₁ := fun i =>
    (Finset.single_le_sum (f := fun i => sobolevSize (cylinderFrame e) univ 1 (B i))
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans hsize
  have hd : ∀ i, eLpNorm (frameDeriv (cylinderFrame e) i Φ) 2
      ((frameVolume (cylinderFrame e)).restrict (Icc a' b' ×ˢ univ)) ≤ q₂ + C₃ * C₁ * q₄ := by
    intro i
    have h4 : ∀ p : ℝ × Y, p.1 ∈ Icc a' b' → ‖frameDeriv (cylinderFrame e) i Φ p‖ ≤
        (1 + K) * √(D p) + ‖B i p • Φ p‖ := fun p hp => by
      have h5 : ‖Φ p‖ ≤ √(D p) := Real.le_sqrt_of_sq_le (hD2 p).2.2
      have h6 : K * ‖Φ p‖ ≤ K * √(D p) := mul_le_mul_of_nonneg_left h5 hK0
      rw [← hBc i p (hU' hp), norm_smul, Real.norm_eq_abs]
      refine Fin.cases ?_ (fun k => ?_) i
      · rw [PropertyP.frameDeriv_cylinderFrame_zero (hW.2.mdifferentiableAt (by simp))]
        have h7 := congrFun (congrArg Prod.snd
          (gaugeVelocity_turnPath he hu0 (θ := Θ) hθ hg hz p.1)) p.2
        have h8 : ‖(turnField he u (phaseTurn Θ g p.1) (timeDeriv 1 z p.1)).2 p.2‖ ≤ √(D p) :=
          (norm_spinorSMul (hn p.2) ((hgt p.1).2 p.2) _).trans_le
            (Real.le_sqrt_of_sq_le (hD2 p).2.1)
        have h9 : ‖(orbitDirection he u (turnPath he u Θ g z p.1)
            fun y => phaseTime Θ p.1 y / 2).2 p.2‖ = |phaseTime Θ p.1 p.2| / 2 * ‖Φ p‖ := by
          simp only [orbitDirection]
          rw [norm_smul, norm_spinorSMul (hn p.2) Complex.norm_I, Real.norm_eq_abs, abs_div,
            abs_two]
        have h10 : deriv (fun s => Φ (s, p.2)) p.1 =
            (turnField he u (phaseTurn Θ g p.1) (timeDeriv 1 z p.1)).2 p.2 -
              (orbitDirection he u (turnPath he u Θ g z p.1)
                fun y => phaseTime Θ p.1 y / 2).2 p.2 := by
          rw [← h7]
          exact (hasDerivAt_timeDeriv hW p.1 p.2).2.deriv.trans (add_sub_cancel_right _ _).symm
        have h11 : 0 ≤ |phaseTime Θ p.1 p.2| * ‖Φ p‖ := by positivity
        rw [h10]
        refine (norm_sub_le _ _).trans ?_
        rw [h9]
        show _ ≤ _ + |phaseTime Θ p.1 p.2| * ‖Φ p‖
        linarith [mul_nonneg hK0 (norm_nonneg (Φ p))]
      · rw [PropertyP.frameDeriv_cylinderFrame_succ (hW.2.mdifferentiableAt (by simp))]
        refine (hK (turnPath he u Θ g z p.1) p.2 k).trans ?_
        have h7 : ‖spinorDeriv he u p.2 ((turnPath he u Θ g z p.1).1 p.2)
            ((turnPath he u Θ g z p.1).2 p.2)
              (fun j => frameDeriv e j (turnPath he u Θ g z p.1).2 p.2) k‖ ≤ √(D p) := by
          refine Real.le_sqrt_of_sq_le (le_trans ?_ (hD2 p).1)
          rw [← sliceDensity_gaugeField he hu hu0 (hgt p.1) (isSmoothField_slice hz p.1)]
          refine (Finset.single_le_sum (f := fun k => ‖spinorDeriv he u p.2
            ((turnPath he u Θ g z p.1).1 p.2) ((turnPath he u Θ g z p.1).2 p.2)
              (fun j => frameDeriv e j (turnPath he u Θ g z p.1).2 p.2) k‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans ?_
          exact (le_add_of_nonneg_right (by positivity)).trans
            (le_add_of_nonneg_right (by positivity))
        have h8 : 0 ≤ |(turnPath he u Θ g z p.1).1 p.2 k| * ‖Φ p‖ := by positivity
        show _ ≤ _ + |(turnPath he u Θ g z p.1).1 p.2 k| * ‖Φ p‖
        linarith
    refine (eLpNorm_mono_ae_real ((ae_restrict_iff' hKc.measurableSet).2 (ae_of_all _ fun p hp =>
      h4 p hp.1))).trans ?_
    have h5 : Continuous fun p => (1 + K) * √(D p) := continuous_const.mul hDc.sqrt
    refine (eLpNorm_add_le h5.aestronglyMeasurable
      ((hB i).continuous.smul hW.2.continuous).norm.aestronglyMeasurable one_le_two).trans
        (add_le_add ((eLpNorm_mono_measure _ hμ).trans (eLpNorm_slab_le he h5
          (continuous_const.mul hDc) two_ne_zero hab' (D := fun p => (1 + K) ^ 2 * D p)
            (fun p _ => ?_) ?_)) ?_)
    · rw [norm_mul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt ((sq_nonneg _).trans (hD2 p).2.2), Real.norm_eq_abs, sq_abs]
    · simp only [integral_const_mul, intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hDR (sq_nonneg _)
    · rw [eLpNorm_norm]
      refine (SobolevEmbedding.eLpNorm_bilin_coeff_le (B := fun _ => ContinuousLinearMap.lsmul ℝ ℝ)
        (fun _ => ContinuousLinearMap.opNorm_lsmul_le) (hB i).continuous.aestronglyMeasurable
          hW.2.continuous.aestronglyMeasurable).trans ?_
      rw [Real.toNNReal_one, ENNReal.coe_one, one_mul]
      exact mul_le_mul' ((hC₃ _ (hB i)).trans (mul_le_mul_right
        ((sobolevSize_mono (subset_univ _)).trans (hB1 i)) _)) hΦ4
  refine (hC₂ _ _ hc hW).trans ?_
  rw [ENNReal.coe_mul]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.coe_add]
  refine add_le_add ((Finset.sum_le_sum fun i _ => ?_).trans hsize) ?_
  · rw [sobolevSize_congr_of_subset hKc.measurableSet (hU.prod isOpen_univ)
      (prod_mono hU' subset_rfl) (fun p hp => hBc i p hp.1) 1]
    exact sobolevSize_mono (subset_univ _)
  · refine (add_le_add hΦ2 (Finset.sum_le_sum fun i _ => hd i)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring


variable {m : ℕ∞} {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hp : IsTameFamily he u m p)

include hp in
/-- **The Coulomb gauge of a trajectory.** -/
theorem IsTameFamily.exists_coulomb [T2Space Y] (E : ℝ) {a a' b' b : ℝ} (ha : a < a')
    (hab : a' ≤ b') (hb : b' < b) : ∃ C : ℝ≥0, ∀ n z, IsFlowOn he u (p n) (Icc a b) z →
      ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E →
      ∃ g ∈ gaugeGroup Y, ∃ θ : ℝ → Y → ℝ,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
        (∀ x, x.1 ∈ Icc a' b' → slabDivergence he (phaseTime θ) (turnPath he u θ g z) x = 0) ∧
        sobolevSize (cylinderFrame e) (Icc a' b' ×ˢ univ) 1
          (slabField (phaseTime θ) (turnPath he u θ g z)) ≤ C := by
  have hab' : a < b := by linarith
  obtain ⟨B, hB⟩ := hp.linear_bound
  obtain ⟨C₀, hC0, hC₀⟩ := exists_sliceEnergy_le_of_linear he u hu hu0 B
  obtain ⟨C₁, hC₁⟩ := hp.exists_fieldNorm_gaugeField_le he hu hu0 E hab'
  obtain ⟨C, hC⟩ := exists_coulomb_of_integral_le he hu hu0
    ((C₀ + 1) * E + (b - a) * (C₀ + C₁ ^ 2)) ha hab hb
  refine ⟨C, fun n z hz hE => ?_⟩
  obtain ⟨g, hg, hgC⟩ := hC₁ n z hz hE
  refine ⟨g, hg, hC z g hz.1 hg ?_⟩
  have hf : Continuous fun t => fieldNorm e 0 (timeDeriv 1 z t) ^ 2 :=
    continuous_fieldNorm_sq he (isSmoothFamily_timeDeriv hz.1 1) 0
  calc ∫ t in a..b, (sliceEnergy he u (z t) + fieldNorm e 0 (timeDeriv 1 z t) ^ 2 +
        fieldNorm e 0 (gaugeField he u g (z t)) ^ 2)
      ≤ ∫ t in a..b, ((C₀ + 1) * fieldNorm e 0 (timeDeriv 1 z t) ^ 2 + (C₀ + C₁ ^ 2)) := by
        refine intervalIntegral.integral_mono_on hab'.le ((((continuous_integral_frameVolume he
          (continuous_sliceDensity he (contMDiff_direction he u hu hu0) hz.1)).add hf).add
            (continuous_fieldNorm_sq he (isSmoothFamily_gaugeField he hu hu0 hz.1
              (contMDiff_family_of_point hg.1) fun _ => hg.2) 0)).intervalIntegrable _ _)
                (((continuous_const.mul hf).add continuous_const).intervalIntegrable _ _)
                  fun t ht => ?_
        have hx := isSmoothField_slice hz.1 t
        have h1 := hC₀ _ _ hx (isSmoothField_slice (hp.smooth n z hz.1) t) (hB n t _ hx)
        have h2 : fieldNorm e 0 (gradient he u (fun _ => p n t (z t)) (z t)) =
            fieldNorm e 0 (timeDeriv 1 z t) := by
          rw [hz.2 t ht, show gradient he u (p n t) (z t) = gradient he u (fun _ => p n t (z t))
            (z t) from rfl]
          simp [fieldNorm, derivNormSq]
        have h3 : fieldNorm e 0 (gaugeField he u g (z t)) ^ 2 ≤ C₁ ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (hgC t ht) 2
        rw [h2] at h1
        linarith
    _ = (C₀ + 1) * (∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2) +
          (b - a) * (C₀ + C₁ ^ 2) := by
        rw [intervalIntegral.integral_add ((hf.intervalIntegrable _ _).const_mul _)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hE (add_nonneg hC0 zero_le_one)) le_rfl

end FurtherProofs.MonopoleKnot
