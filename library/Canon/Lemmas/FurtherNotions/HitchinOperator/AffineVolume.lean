/-
Integrals over the moduli space for `(2, 2, 0)` in an affine chart.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.RicciUnique
import Canon.Lemmas.FurtherNotions.HitchinOperator.AffinePotential
import Canon.Lemmas.FurtherNotions.HitchinOperator.ChartVolume
import Canon.Lemmas.FurtherNotions.MongeAmpere.Polynomial

/-!
# Integrals in an affine chart

An affine chart of the moduli space for `(2, 2, 0)` contains almost every point, and its values fill
the complement of a hypersurface.  So integrals over the moduli space are integrals over the
complement of a hypersurface of affine space.  In particular the volume is finite.

## Main results

* `FurtherNotions.HitchinOperator.IsAffineChart.exists_mem_target`
* `FurtherNotions.HitchinOperator.IsAffineChart.integrable`
* `FurtherNotions.HitchinOperator.isFiniteMeasure_liouville`
* `FurtherNotions.HitchinOperator.IsAffineChart.integrable_logDensity`
-/

open FurtherTheory.Faithful FlatConnection MeasureTheory QuantumRep.SUn Set FurtherNotions.MongeAmpere
open scoped ComplexOrder Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {Q : QuantumModuli 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} (F : ProjectiveFrame Q h hh 4) {j : Fin 4}
  {c : OpenPartialHomeomorph (irreducibleModuli 2 2 0) (Fin 3 → ℂ)}

/-- **The values of an affine chart** contain the complement of a hypersurface. -/
theorem IsAffineChart.exists_mem_target (hc : IsAffineChart Q h hh F.toFun j c) :
    ∃ P : MvPolynomial (Fin 3) ℂ, P ≠ 0 ∧ ∀ w, MvPolynomial.eval w P ≠ 0 → w ∈ c.target := by
  have := nonempty_irrTotal Q
  obtain ⟨l, D, hD, hDl, hD0⟩ := F.exists_equation
  have he : ∀ w, MvPolynomial.eval w (MvPolynomial.aeval (j.insertNth 1 MvPolynomial.X) D) =
      MvPolynomial.eval (j.insertNth 1 w) D := fun w => by
    have h1 : (fun a => MvPolynomial.eval w
        ((j.insertNth 1 MvPolynomial.X : Fin 4 → MvPolynomial (Fin 3) ℂ) a)) =
          j.insertNth 1 w := funext fun a => by
      obtain rfl | ⟨a, rfl⟩ := j.eq_self_or_eq_succAbove a <;> simp
    rw [← h1]
    simpa only [MvPolynomial.aeval_eq_eval] using
      MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval w) D
  refine ⟨MvPolynomial.aeval (j.insertNth 1 MvPolynomial.X) D, fun h0 => ?_, fun w hw => ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z, MvPolynomial.eval z (D * MvPolynomial.X j) ≠ 0 := by
      by_contra! h1
      exact mul_ne_zero hD (MvPolynomial.X_ne_zero j) (MvPolynomial.funext fun z => by
        rw [h1, map_zero])
    rw [map_mul, MvPolynomial.eval_X] at hz
    have h1 : z = z j • (j.insertNth 1 fun i => z (j.succAbove i) / z j : Fin 4 → ℂ) :=
      funext fun a => by
        have := right_ne_zero_of_mul hz
        obtain rfl | ⟨a, rfl⟩ := j.eq_self_or_eq_succAbove a
        · simp
        · simp [mul_div_cancel₀ _ this]
    refine left_ne_zero_of_mul hz ?_
    rw [h1, eval_smul_of_isHomogeneous hDl, ← he, h0, map_zero, mul_zero]
  · rw [he] at hw
    obtain ⟨a, p, hp⟩ := F.exists_eq_smul rfl (j.insertNth 1 w)
    obtain ⟨ha, hi, -⟩ := hD0 a p (hp ▸ hw)
    have h1 : ∀ i, (j.insertNth 1 w : Fin 4 → ℂ) i = a * F.toFun p i := fun i => congrFun hp i
    have h2 : a * F.toFun p j = 1 := by rw [← h1, Fin.insertNth_apply_same]
    have h3 : F.toFun p j ≠ 0 := right_ne_zero_of_mul (h2.symm ▸ one_ne_zero)
    have h4 : c (Q.projIrr ⟨p, hi⟩) = w := funext fun i => by
      rw [hc.apply_projIrr, div_eq_iff h3]
      have h5 := h1 (j.succAbove i)
      rw [Fin.insertNth_apply_succAbove] at h5
      rw [h5, mul_right_comm, h2, one_mul]
    rw [← h4]
    exact c.map_source ((hc.mem_source_iff _).2 h3)

section Measure

variable [MeasurableSpace (irreducibleModuli 2 2 0)] [BorelSpace (irreducibleModuli 2 2 0)]

/-- **An affine chart contains almost every point.** -/
theorem IsAffineChart.ae_mem_source (hc : IsAffineChart Q h hh F.toFun j c) :
    letI := Q.charted
    letI := Q.isManifold
    ∀ vol : Manifold.LiouvilleMeasure (𝓡 (moduliDim 2 2))
        fun m => (2 * Real.pi) • Q.symplecticForm m, ∀ᵐ x ∂vol.μ, x ∈ c.source := by
  let := Q.charted
  have := Q.isManifold
  have := HitchinFormula.secondCountableTopology_moduli (g := 2) (n := 2) (d := 0)
  intro vol
  obtain ⟨a, -, hvol⟩ := exists_lintegral_holomorphicChart (r := 3) rfl
    (isKahlerForm_form Q hh) (fun _ _ _ => rfl) vol
  choose e he using exists_isAffineChart F
  have hs : MeasurableSet c.sourceᶜ := c.open_source.measurableSet.compl
  have key : ∀ i, vol.μ (c.sourceᶜ ∩ (e i).source) = 0 := fun i => by
    have h1 : ∀ᵐ z, z ∈ (e i).target → (e i).symm z ∈ c.source := by
      have h2 : ∀ z ∈ (e i).target, ∃ p : IrrTotal Q, Q.projIrr p = (e i).symm z ∧
          F.toFun p.1 i ≠ 0 ∧ ∀ k, z k = F.toFun p.1 (i.succAbove k) / F.toFun p.1 i := by
        intro z hz
        obtain ⟨p, hp⟩ := surjective_projIrr Q ((e i).symm z)
        refine ⟨p, hp, ((he i).mem_source_iff p).1 (hp ▸ (e i).map_target hz), fun k => ?_⟩
        rw [← (he i).apply_projIrr, hp, (e i).right_inv hz]
      obtain rfl | hij := eq_or_ne i j
      · refine .of_forall fun z hz => ?_
        obtain ⟨p, hp, h0, -⟩ := h2 z hz
        rw [← hp]
        exact (hc.mem_source_iff p).2 h0
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
        refine ae_iff.2 (measure_mono_null (fun z hz => ?_)
          (volume_eval_eq_zero (MvPolynomial.X_ne_zero (R := ℂ) k)))
        obtain ⟨hz, hz'⟩ := Classical.not_imp.1 hz
        obtain ⟨p, hp, h0, h1⟩ := h2 z hz
        rw [← hp, hc.mem_source_iff, not_not] at hz'
        rw [mem_ofPred_eq, MvPolynomial.eval_X, h1, hz', zero_div]
    have h3 := hvol (e i) (he i).isHolomorphicChart (c.sourceᶜ.indicator 1)
      (measurable_one.indicator hs)
    rw [lintegral_indicator_one hs, Measure.restrict_apply hs] at h3
    rw [h3, ← lintegral_zero (μ := volume.restrict (e i).target)]
    refine setLIntegral_congr_fun_ae (e i).open_target.measurableSet (h1.mono fun z hz hzt => ?_)
    rw [indicator_of_notMem (not_not.2 (hz hzt)), zero_mul]
  refine ae_iff.2 (measure_mono_null (fun x hx => ?_) (measure_iUnion_null key))
  obtain ⟨p, rfl⟩ := surjective_projIrr Q x
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (F.ne_zero p.1)
  exact mem_iUnion.2 ⟨i, hx, ((he i).mem_source_iff p).2 hi⟩

/-- **Integrals in an affine chart.** -/
theorem IsAffineChart.integrable (hc : IsAffineChart Q h hh F.toFun j c)
    {P : MvPolynomial (Fin 3) ℂ} (hP : P ≠ 0) (hPc : ∀ w, MvPolynomial.eval w P ≠ 0 → w ∈ c.target)
    {u : irreducibleModuli 2 2 0 → ℝ} (hu : Measurable u) :
    letI := Q.charted
    letI := Q.isManifold
    IntegrableOn (fun w => u (c.symm w) *
        (kahlerMatrix (𝓡 (moduliDim 2 2)) Q.form c.symm w).det.re) {w | MvPolynomial.eval w P ≠ 0} →
      ∀ vol : Manifold.LiouvilleMeasure (𝓡 (moduliDim 2 2))
        fun m => (2 * Real.pi) • Q.symplecticForm m, Integrable u vol.μ := by
  let := Q.charted
  have := Q.isManifold
  have := HitchinFormula.secondCountableTopology_moduli (g := 2) (n := 2) (d := 0)
  intro hi vol
  obtain ⟨a, ha, hvol⟩ := exists_lintegral_holomorphicChart (r := 3) rfl
    (isKahlerForm_form Q hh) (fun _ _ _ => rfl) vol
  obtain ⟨φ, -, hφ, -⟩ := hc.exists_potential F j
  refine ⟨hu.aestronglyMeasurable, ?_⟩
  have h1 := hvol c hc.isHolomorphicChart (fun x => ‖u x‖ₑ) hu.enorm
  have h2 : {w | MvPolynomial.eval w P ≠ 0} =ᵐ[volume] c.target := by
    refine (LE.le.eventuallyLE hPc).antisymm (ae_le_set.2 (measure_mono_null (fun w hw => ?_)
      (volume_eval_eq_zero hP)))
    exact not_not.1 hw.2
  rw [Measure.restrict_eq_self_of_ae_mem (hc.ae_mem_source F vol), ← setLIntegral_congr h2,
    setLIntegral_congr_fun (isOpen_ne_fun (MvPolynomial.continuous_eval P)
      continuous_const).measurableSet fun w hw => ?_] at h1
  · rw [hasFiniteIntegral_iff_enorm, h1, lintegral_const_mul' (ENNReal.ofReal a) _
      ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi.2
  · obtain ⟨-, h3, h4⟩ := hφ w (hPc w hw)
    rw [h3] at h4
    have h5 := Complex.pos_iff.1 h4.det_pos
    have h6 : ‖(kahlerMatrix (𝓡 (moduliDim 2 2)) Q.form c.symm w).det‖ =
        ‖(kahlerMatrix (𝓡 (moduliDim 2 2)) Q.form c.symm w).det.re‖ := by
      rw [← Complex.norm_real]
      exact congrArg _ (Complex.ext rfl h5.2.symm)
    rw [enorm_mul, ENNReal.ofReal_mul ha.le]
    exact (mul_left_comm _ _ _).trans (congrArg _ (congrArg _
      ((congrArg ENNReal.ofReal h6).trans (ofReal_norm _))))

include F in
/-- **The volume of the moduli space is finite.** -/
theorem isFiniteMeasure_liouville :
    letI := Q.charted
    letI := Q.isManifold
    ∀ vol : Manifold.LiouvilleMeasure (𝓡 (moduliDim 2 2))
      fun m => (2 * Real.pi) • Q.symplecticForm m, IsFiniteMeasure vol.μ := by
  let := Q.charted
  have := Q.isManifold
  intro vol
  obtain ⟨c, hc⟩ := exists_isAffineChart F 0
  obtain ⟨P, hP, hPc⟩ := hc.exists_mem_target F
  obtain ⟨φ, -, hφ, B, hB⟩ := hc.exists_potential F 0
  have h1 := (integrableOn_mul_det hP (fun z hz => (hφ z (hPc z hz)).1)
    (fun z hz => (hφ z (hPc z hz)).2.2.posSemidef) fun z hz => hB z (hPc z hz)).1
  have h2 := hc.integrable F hP hPc (u := 1) measurable_one (h1.congr_fun (fun w hw => by
    simp only [(hφ w (hPc w hw)).2.1, Pi.one_apply, one_mul]) (isOpen_ne_fun
      (MvPolynomial.continuous_eval P) continuous_const).measurableSet) vol
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h2

/-- **The logarithm of the density of the volume form is integrable**, if the density has at most a
pole along a hypersurface. -/
theorem IsAffineChart.integrable_logDensity (hc : IsAffineChart Q h hh F.toFun j c)
    {P : MvPolynomial (Fin 3) ℂ} (hP : P ≠ 0) {B : ℝ} {u : irreducibleModuli 2 2 0 → ℝ}
    (hu : Measurable u) :
    letI := Q.charted
    letI := Q.isManifold
    (∀ w ∈ c.target, ‖MvPolynomial.eval w P‖ *
        (kahlerMatrix (𝓡 (moduliDim 2 2)) Q.form c.symm w).det.re ≤ B) →
      (∀ p : IrrTotal Q, F.toFun p.1 j ≠ 0 → u (Q.projIrr p) =
        4 * Real.log (‖F.toFun p.1 j‖ ^ 2) - Real.log
          (kahlerMatrix (𝓡 (moduliDim 2 2)) Q.form c.symm (c (Q.projIrr p))).det.re) →
      ∀ vol : Manifold.LiouvilleMeasure (𝓡 (moduliDim 2 2))
        fun m => (2 * Real.pi) • Q.symplecticForm m, Integrable u vol.μ := by
  let := Q.charted
  have := Q.isManifold
  intro hPB hup
  obtain ⟨D, hD, hDc⟩ := hc.exists_mem_target F
  obtain ⟨φ, hφF, hφ, A, hA⟩ := hc.exists_potential F j
  obtain ⟨M, hM, hDM⟩ := exists_norm_sq_eval_le D
  have hc' : ∀ w, MvPolynomial.eval w (P * D) ≠ 0 → w ∈ c.target := fun w hw =>
    hDc w (right_ne_zero_of_mul (map_mul (MvPolynomial.eval w) P D ▸ hw))
  have h1 := integrableOn_logDensity_mul_det (mul_ne_zero hP hD) (fun w hw => (hφ w (hc' w hw)).1)
    (fun w hw => (hφ w (hc' w hw)).2.2.posSemidef) (fun w hw => hA w (hc' w hw))
    (C := |B| * M) (k := D.totalDegree) fun w => by
      have h0 := pow_pos (normSqOne_pos w) D.totalDegree
      have hM0 := one_pos.trans_le hM
      by_cases hw : MvPolynomial.eval w (P * D) = 0
      · rw [hw, norm_zero, zero_mul]
        positivity
      have h2 := hPB w (hc' w hw)
      rw [← (hφ w (hc' w hw)).2.1] at h2
      have h3 : ‖MvPolynomial.eval w D‖ ≤ M * normSqOne w ^ D.totalDegree :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ((hDM w).trans (le_self_pow₀
          (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ (one_le_normSqOne w))) two_ne_zero))
      rw [map_mul, norm_mul, mul_right_comm, mul_assoc |B|]
      exact mul_le_mul (h2.trans (le_abs_self B)) h3 (norm_nonneg _) (abs_nonneg _)
  refine hc.integrable F (mul_ne_zero hP hD) hc' hu (h1.neg.congr_fun (fun w hw => ?_)
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const).measurableSet)
  obtain ⟨p, hp⟩ := surjective_projIrr Q (c.symm w)
  have hw' := hc' w hw
  have h2 : F.toFun p.1 j ≠ 0 := (hc.mem_source_iff p).1 (by
    rw [hp]
    exact c.map_target hw')
  have h3 := hup p h2
  have h4 := hφF p h2
  rw [hp, c.right_inv hw'] at h3 h4
  simp only [Pi.neg_apply, h3, (hφ w hw').2.1, h4]
  ring

end Measure

end FurtherNotions.HitchinOperator
