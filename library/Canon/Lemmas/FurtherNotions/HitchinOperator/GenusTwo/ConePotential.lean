/-
The Ricci potentials of the moduli space of genus two by its homogeneous coordinates.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.AbelianIntegral
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.Constant
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeBound
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeGram
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeRicci
import Canon.Lemmas.FurtherNotions.HitchinOperator.RicciPotential

/-!
# The Ricci potentials of the moduli space of genus two

Twice a Ricci potential of the moduli space for `(2, 2, 0)` and the density of homogeneous
coordinates have one Levi form.  Their difference is bounded below by an integrable function near
the reducible classes that are not central, so it is constant.

## Main result

* `FurtherNotions.HitchinOperator.exists_two_mul_eq_coneDensity_add`
-/

open FurtherTheory.Faithful FlatConnection MeasureTheory FurtherNotions.HitchinFormula QuantumRep.SUn
open Metric
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {N : ℕ} {Q : QuantumModuli 2 2 0} {C : TeichmullerCoordinates 2 N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}
  (hF : IsHitchinFrame Q C V Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ V)
include hF hy

/-- The difference of an integrable function and the density is bounded below by an integrable
function near the reducible classes that are not central. -/
theorem isAbelianIntegrable_min_sub_coneDensity :
    letI := Q.charted
    letI := Q.isManifold
    letI : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
    haveI : BorelSpace (irreducibleModuli 2 2 0) := ⟨rfl⟩
    ∀ (vol : Manifold.LiouvilleMeasure (𝓡 (moduliDim 2 2)) fun m =>
        (2 * Real.pi) • Q.symplecticForm m)
      {F : irreducibleModuli 2 2 0 → ℝ}, Continuous F → Integrable F vol.μ →
      IsAbelianIntegrable fun m =>
        min (Function.extend Subtype.val (fun m => F m - coneDensity Z y m) 0 m) 0 := by
  let := Q.charted
  have := Q.isManifold
  let : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
  have : BorelSpace (irreducibleModuli 2 2 0) := ⟨rfl⟩
  intro vol F hFc hi c s ε hε x₀ r G hr hcs hs hG
  let : MeasurableSpace (SpecialUnitaryModuli 2 2 0) := borel _
  have : BorelSpace (SpecialUnitaryModuli 2 2 0) := ⟨rfl⟩
  obtain ⟨N, hN, hNF⟩ := isAbelianIntegrable_of_integrable Q vol hFc hi c s ε hε x₀ r G hr hcs hs hG
  let b : Module.Basis (Fin 2 ⊕ Fin (moduliDim 2 2)) ℝ (Fin 4 → ℂ) :=
    (Module.finBasisOfFinrankEq ℝ (Fin 4 → ℂ) (n := 2 + moduliDim 2 2) (by
      simp [moduliDim, Module.finrank_pi_fintype])).reindex finSumFinEquiv.symm
  obtain ⟨A, -, hA⟩ := exists_exp_coneDensity_mul hF hy rfl b
  obtain ⟨K, hK⟩ := exists_forall_le_of_exp_mul_sqrt_le hr hG hcs hs (hF.continuous_frame y hy)
    (hF.mem_verlindeFibre y hy) (hF.ne_zero y hy) b hA
  obtain ⟨t, ht, htB⟩ := eventually_nhds_iff_ball.1
    (hK.and (Filter.Eventually.and hN (ball_mem_nhds 0 hr)))
  have : (volume : Measure Tip.AbelianCoord).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hGm : AEMeasurable (fun y => (Quotient.mk'' (G y) : SpecialUnitaryModuli 2 2 0))
      (volume.restrict (ball (0 : Tip.AbelianCoord) t)) := ContinuousOn.aemeasurable
    (fun y hy => (continuousAt_mk_abelianRep hG (htB y hy).2.2).continuousWithinAt)
      measurableSet_ball
  have hval : MeasurableEmbedding
      (Subtype.val : irreducibleModuli 2 2 0 → SpecialUnitaryModuli 2 2 0) :=
    isOpen_irreducibleModuli.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hφ : Continuous (coneDensity Z y) := (isSmoothFunction_coneDensity hF hy rfl).continuous
  refine ⟨ball 0 t, ball_mem_nhds 0 ht, Integrable.mono'
    (((hNF.mono_set fun y hy => (htB y hy).2.1).norm).add
      (integrableOn_const (C := |K|) measure_ball_lt_top.ne)) ?_ ?_⟩
  · exact (((hval.measurable_extend (hFc.sub hφ).measurable measurable_const).min measurable_const
      ).comp_aemeasurable hGm).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
    by_cases h0 : ∃ m : irreducibleModuli 2 2 0, m.1 = Quotient.mk'' (G y)
    · obtain ⟨m, hm⟩ := h0
      have h1 := (htB y hy).1 m hm
      simp only [← hm, Subtype.val_injective.extend_apply, Real.norm_eq_abs, Pi.add_apply]
      rw [abs_of_nonpos (min_le_right _ _), neg_le, le_min_iff]
      constructor <;> linarith [neg_abs_le (F m), le_abs_self K, abs_nonneg K, abs_nonneg (F m)]
    · simp only [Function.extend_apply' _ _ _ h0, Pi.zero_apply, min_self, norm_zero]
      exact add_nonneg (norm_nonneg _) (abs_nonneg K)

/-- **The Ricci potentials** of the moduli space for `(2, 2, 0)` are halves of the densities of
homogeneous coordinates, up to constants. -/
theorem exists_two_mul_eq_coneDensity_add
    {F : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → irreducibleModuli 2 2 0 → ℝ}
    (hR : Q.AreRicciPotentials F) : ∃ a, ∀ m, 2 * F (C.lift y) m = coneDensity Z y m + a := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
  have : BorelSpace (irreducibleModuli 2 2 0) := ⟨rfl⟩
  have hh := C.isTeichmullerPoint_lift y
  obtain ⟨K, vol, ric, hK, hi, hR⟩ := hR _ hh
  have hφ : ContMDiff (𝓡 (moduliDim 2 2)) 𝓘(ℝ) ∞ (coneDensity Z y) :=
    isSmoothFunction_coneDensity hF hy rfl
  have h2F : ContMDiff (𝓡 (moduliDim 2 2)) 𝓘(ℝ) ∞ fun m => 2 * F (C.lift y) m :=
    contMDiff_const.mul hR.contMDiff
  obtain ⟨a, ha⟩ := HitchinFormula.exists_forall_eq_of_levi_eq_zero Q hh (h2F.sub hφ) (fun m => by
    obtain ⟨c, hm, hc⟩ := exists_moduliChart (Q := Q) (r := 3) rfl hh m
    refine ⟨3, c, hm, hc, ?_⟩
    have hz := c.map_source hm
    have hkf := isKahlerForm_form Q hh
    have h1 := levi_logDensity_of_isRicciPotential (K := K) (c := c) (Ω₀ := Q.form)
      (by rw [hK]; exact hc) (by rw [hK]; exact hkf) (fun _ _ _ => rfl) hz hR
    have h2 := levi_logDensity_coneDensity hF hy rfl (hc.isHolomorphicParam hz)
    have h3 : ContDiffAt ℝ ∞ (fun y' => 2 * F (C.lift y) (c.symm y') - coneDensity Z y (c.symm y'))
        (c m) := (((h2F.sub hφ) (c.symm (c m))).comp (c m)
      (hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds hz))).contDiffAt
    have h4 : logDensity (𝓡 (moduliDim 2 2)) Q.form (fun m => 2 * F (C.lift y) m) c.symm =
        fun y' => logDensity (𝓡 (moduliDim 2 2)) Q.form (coneDensity Z y) c.symm y' +
          (2 * F (C.lift y) (c.symm y') - coneDensity Z y (c.symm y')) := funext fun y' => by
      simp only [logDensity]
      ring
    have h5 : (-2 * ricciConstant 2 0 : ℂ) = -(4 : ℕ) := by norm_num [ricciConstant]
    rw [h4, levi_add (hkf.contDiffAt_logDensity hφ (hc.isHolomorphicParam hz)) h3, h2, h5] at h1
    exact add_eq_left.1 h1)
    (isAbelianIntegrable_min_sub_coneDensity hF hy vol h2F.continuous (hi.const_mul 2))
  exact ⟨a, fun m => by rw [← ha m]; exact (add_sub_cancel _ _).symm⟩

end FurtherNotions.HitchinOperator
