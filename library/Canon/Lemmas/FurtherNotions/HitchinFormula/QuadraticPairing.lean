/-
The quadratic differentials of a closed surface represent the velocities of complex structures.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Trivialisation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Average
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Integral
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Stokes
import Canon.Lemmas.FurtherNotions.HitchinFormula.EichlerField

/-!
# The pairing with quadratic differentials

The quadratic differentials of a closed surface form a space of finite dimension, because the
cocycle of the Eichler integral determines them.  So every pairing with them is that with a multiple
`2y² q` of a quadratic differential `q`.

## Main results

* `FurtherNotions.HitchinFormula.integral_dzbar_mul_eq_zero`: Stokes' theorem for vector fields.
* `FurtherNotions.HitchinFormula.finiteDimensional_quadraticDifferentials`
* `FurtherNotions.HitchinFormula.exists_quadraticDifferential`: the pairings.
-/

open Complex MeasureTheory Filter
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- A quadratic differential is continuous. -/
theorem continuousOn_quadraticDifferential (q : quadraticDifferentials ι) :
    ContinuousOn q.1 upperHalfPlaneSet :=
  q.2.1.continuousOn

/-- **Stokes' theorem for vector fields**: the derivative `∂̄` of an invariant vector field is
orthogonal to the quadratic differentials. -/
theorem integral_dzbar_mul_eq_zero (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) {W : ℂ → ℂ}
    (hW : ContDiffOn ℝ 1 W upperHalfPlaneSet) (hWγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      W (moebius (ι γ) z) = deriv (moebius (ι γ)) z * W z) (q : quadraticDifferentials ι) :
    ∫ z, χ z • (q.1 z * dzbar W z) = 0 := by
  have hU := isOpen_upperHalfPlaneSet
  have hq : ContDiffOn ℝ 1 q.1 upperHalfPlaneSet := (q.2.1.contDiffOn hU).restrict_scalars ℝ
  rw [← hχ.integral_dzbar_eq_zero h (hq.mul hW) fun γ z hz => ?_]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ upperHalfPlaneSet
    · exact congrArg (χ z • ·) (dzbar_mul (q.2.1.differentiableAt (hU.mem_nhds hz))
        ((hW.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz))).symm
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
  · have h0 := automorphyFactor_ne_zero (ι γ) hz
    rw [q.2.2.1 γ z hz, hWγ γ z hz, deriv_moebius_eq _ hz]
    field_simp

/-- A quadratic differential of norm zero is zero. -/
theorem eq_zero_of_integral_eq_zero (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    {q : quadraticDifferentials ι}
    (h0 : (∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj (q.1 z))).re ≤ 0) : q = 0 := by
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  swap
  · exact q.2.2.2 z hz
  by_contra hqz
  obtain ⟨γ, hγ⟩ : ∃ γ, χ (moebius (ι γ) z) ≠ 0 := by
    by_contra! hn
    have := hχ.finsum_smul h hz (1 : ℂ)
    simp [hn] at this
  have hc : ContinuousOn (fun z => 2 * z.im ^ 2 * ‖q.1 z‖ ^ 2) upperHalfPlaneSet :=
    (continuous_const.mul (continuous_im.pow 2)).continuousOn.mul
      ((continuousOn_quadraticDifferential q).norm.pow 2)
  have h1 : 0 < ∫ z, χ z • (2 * z.im ^ 2 * ‖q.1 z‖ ^ 2) := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := moebius (ι γ) z)
      (ContinuousOn.continuous_of_tsupport_subset (hχ.contDiff.continuous.continuousOn.smul hc)
        isOpen_upperHalfPlaneSet ((tsupport_smul_subset_left _ _).trans hχ.tsupport_subset))
      hχ.hasCompactSupport.smul_right (fun w => ?_) ?_
    · have := hχ.nonneg w
      positivity
    · have h2 := moebius_mem (ι γ) hz
      have h3 : (moebius (ι γ) z).im ≠ 0 := ne_of_gt h2
      have h4 : q.1 (moebius (ι γ) z) ≠ 0 := by
        rw [q.2.2.1 γ z hz]
        exact mul_ne_zero (pow_ne_zero 4 (automorphyFactor_ne_zero _ hz)) hqz
      simp [hγ, h3, h4]
  refine h0.not_gt (h1.trans_eq ?_)
  rw [← ofReal_re (∫ z, χ z • (2 * z.im ^ 2 * ‖q.1 z‖ ^ 2)), ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  beta_reduce
  rw [mul_assoc (2 * (w.im : ℂ) ^ 2), mul_conj, normSq_eq_norm_sq]
  simp

variable {g : ℕ}

/-- The values of the cocycle of the Eichler integral at the generators. -/
def eichlerPeriods (ι : RelatorGroup g →* SL(2, ℝ)) :
    quadraticDifferentials ι →ₗ[ℝ] (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) where
  toFun q x := eichlerCocycle q (PresentedGroup.of x)
  map_add' p q := funext fun x => by
    rw [eichlerCocycle, eichlerIntegral_add p q (moebius_mem _ (by simp [upperHalfPlaneSet]))]
    ext i j
    simp [eichlerCocycle]
  map_smul' a q := funext fun x => by
    rw [← Complex.coe_smul, eichlerCocycle,
      eichlerIntegral_smul q _ (moebius_mem _ (by simp [upperHalfPlaneSet]))]
    ext i j
    simp [eichlerCocycle]

variable {ι : RelatorGroup g →* SL(2, ℝ)}

/-- A quadratic differential is determined by its cocycle. -/
theorem injective_eichlerPeriods (h : IsProperCocompact ι) :
    Function.Injective (eichlerPeriods ι) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  obtain ⟨χ, hχ⟩ := exists_isCutoff h
  have h1 : ∀ γ, eichlerCocycle q γ = 0 := fun γ => by
    let H : Subgroup (RelatorGroup g) :=
      { carrier := {γ | eichlerCocycle q γ = 0}
        one_mem' := eichlerCocycle_one q
        mul_mem' := fun {γ δ} (hγ : eichlerCocycle q γ = 0) (hδ : eichlerCocycle q δ = 0) => by
          change eichlerCocycle q (γ * δ) = 0
          rw [eichlerCocycle_mul, hγ, hδ, mul_zero, zero_mul, add_zero]
        inv_mem' := fun {γ} (hγ : eichlerCocycle q γ = 0) => by
          have h2 := eichlerCocycle_mul q γ⁻¹ γ
          rw [inv_mul_cancel, eichlerCocycle_one, hγ, mul_zero, zero_mul, add_zero] at h2
          exact h2.symm }
    exact PresentedGroup.generated_by _ H (fun x => congrFun hq x) γ
  refine eq_zero_of_integral_eq_zero h hχ (le_of_eq ?_)
  have h2 := integral_dzbar_mul_eq_zero h hχ
    ((contDiffOn_eichlerField q).of_le (by norm_num)) (fun γ z hz => by
      rw [eichlerField_moebius q γ hz, h1 γ, map_zero, zero_mul, Matrix.trace_zero, add_zero]) q
  rw [← zero_re, ← h2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  · beta_reduce
    rw [dzbar_eichlerField q hz]
    ring_nf
  · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]

/-- **The quadratic differentials of a closed surface form a space of finite dimension.** -/
theorem finiteDimensional_quadraticDifferentials (h : IsProperCocompact ι) :
    FiniteDimensional ℝ (quadraticDifferentials ι) :=
  FiniteDimensional.of_injective (eichlerPeriods ι) (injective_eichlerPeriods h)

/-- **The pairings with quadratic differentials**: every function pairs with them as a multiple
`2y² q` of one of them. -/
theorem exists_quadraticDifferential (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) {μ : ℂ → ℂ}
    (hμ : ContinuousOn μ upperHalfPlaneSet) : ∃ q : quadraticDifferentials ι,
      ∀ p : quadraticDifferentials ι, ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj (p.1 z)) =
        ∫ z, χ z • (μ z * conj (p.1 z)) := by
  have := finiteDimensional_quadraticDifferentials h
  let L (μ : ℂ → ℂ) (p : quadraticDifferentials ι) : ℂ := ∫ z, χ z • (μ z * conj (p.1 z))
  have hadd : ∀ {μ}, ContinuousOn μ upperHalfPlaneSet → ∀ p p', L μ (p + p') = L μ p + L μ p' :=
    fun {μ} hμ p p' => by
      have hi : ∀ p : quadraticDifferentials ι, Integrable fun z => χ z • (μ z * conj (p.1 z)) :=
        fun p => integrable_cutoff hχ (hμ.mul
          (continuous_conj.comp_continuousOn (continuousOn_quadraticDifferential p)))
      refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans
        (integral_add (hi p) (hi p'))
      simp [mul_add]
  have hsmul : ∀ μ (a : ℂ) p, L μ (a • p) = conj a * L μ p := fun μ a p => by
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (integral_const_mul _ _)
    simp
    ring
  let M (q : quadraticDifferentials ι) (z : ℂ) : ℂ := 2 * (z.im : ℂ) ^ 2 * q.1 z
  have hM : ∀ q, ContinuousOn (M q) upperHalfPlaneSet := fun q =>
    (by fun_prop : Continuous fun z : ℂ => 2 * (z.im : ℂ) ^ 2).continuousOn.mul
      (continuousOn_quadraticDifferential q)
  have hsymm : ∀ p q, (L (M q) p).re = (L (M p) q).re := fun p q => by
    rw [← conj_re]
    congr 1
    refine integral_conj.symm.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    simp [M, Complex.conj_ofNat]
    ring_nf
    simp
  let φ (μ : ℂ → ℂ) (hμ : ContinuousOn μ upperHalfPlaneSet) :
      Module.Dual ℝ (quadraticDifferentials ι) :=
    { toFun := fun p => (L μ p).re
      map_add' := fun p p' => by rw [hadd hμ, add_re]
      map_smul' := fun a p => by
        rw [← Complex.coe_smul, hsmul, conj_ofReal, re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
  let T : quadraticDifferentials ι →ₗ[ℝ] Module.Dual ℝ (quadraticDifferentials ι) :=
    { toFun := fun q => φ (M q) (hM q)
      map_add' := fun q q' => LinearMap.ext fun p => by
        change (L (M (q + q')) p).re = (L (M q) p).re + (L (M q') p).re
        rw [hsymm, hsymm p q, hsymm p q']
        exact (φ (M p) (hM p)).map_add q q'
      map_smul' := fun a q => LinearMap.ext fun p => by
        change (L (M (a • q)) p).re = a * (L (M q) p).re
        rw [hsymm, hsymm p q]
        exact (φ (M p) (hM p)).map_smul a q }
  have hT : Function.Injective T := (injective_iff_map_eq_zero _).2 fun q hq =>
    eq_zero_of_integral_eq_zero h hχ (LinearMap.congr_fun hq q).le
  obtain ⟨q, hq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hT (φ μ hμ)
  have h1 : ∀ p, (L (M q) p).re = (L μ p).re := fun p => LinearMap.congr_fun hq p
  have h2 : ∀ p, (L (M q) p).im = (L μ p).im := fun p => by
    have h3 := h1 (I • p)
    rw [hsmul, hsmul] at h3
    simpa using h3
  exact ⟨q, fun p => Complex.ext (h1 p) (h2 p)⟩

end FurtherNotions.HitchinFormula
