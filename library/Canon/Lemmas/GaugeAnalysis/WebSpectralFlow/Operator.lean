/-
The linearised operator along the path, on periodic quadruples of triples, and its coefficients.
-/
import Canon.Lemmas.GaugeAnalysis.WebSpectralFlow.Modes
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.CylinderOperator

/-!
# The operator along the path, mode by mode

On quadruples of triples of periodic functions the operator `flowOp` is the operator of the
cylinder plus `slope * tanh t` times the bracket part.  On each Fourier mode it is the operator
`u ↦ u' + A u + smallTerm u` with `A` the symbol of the mode.

## Main definitions

* `GaugeAnalysis.WebSpectralFlow.bracketLin`, `GaugeAnalysis.WebSpectralFlow.flowOp`,
  `GaugeAnalysis.WebSpectralFlow.coeffVec`, `GaugeAnalysis.WebSpectralFlow.gradient`.

## Main results

* `GaugeAnalysis.WebSpectralFlow.flowOp_clm_comp`: the operator commutes with linear maps.
* `GaugeAnalysis.WebSpectralFlow.coeffVec_flowOp`: its coefficients.
-/

open MeasureTheory EllipticTorus
open scoped ContDiff
open GaugeAnalysis.WebIndexValue

noncomputable section

namespace GaugeAnalysis.WebSpectralFlow

/-- The bracket part as a linear map. -/
def bracketLin (R : Type*) [CommRing R] : (Fin 4 → Fin 3 → R) →ₗ[R] Fin 4 → Fin 3 → R where
  toFun := bracketMap
  map_add' := bracketMap_add
  map_smul' := bracketMap_smul

/-- The unit quadruple in one place. -/
def unitQuad (R : Type*) [CommRing R] (j : Fin 4 × Fin 3) : Fin 4 → Fin 3 → R :=
  Pi.single j.1 (Pi.single j.2 1)

/-- A quadruple is the combination of the units with its entries. -/
theorem eq_sum_unitQuad {R : Type*} [CommRing R] (v : Fin 4 → Fin 3 → R) :
    v = ∑ j : Fin 4 × Fin 3, v j.1 j.2 • unitQuad R j := by
  funext k l
  simp [unitQuad, Fintype.sum_prod_type, Finset.sum_apply, Pi.single_apply, ite_apply]

/-- An entry of a linear image is a combination of the entries. -/
theorem map_apply_eq_sum {R : Type*} [CommRing R]
    (T : (Fin 4 → Fin 3 → R) →ₗ[R] Fin 4 → Fin 3 → R) (v : Fin 4 → Fin 3 → R) (k : Fin 4)
    (l : Fin 3) : T v k l = ∑ j : Fin 4 × Fin 3, v j.1 j.2 * T (unitQuad R j) k l := by
  conv_lhs => rw [eq_sum_unitQuad v]
  simp [Finset.sum_apply]

variable {δ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bracket part with values in a normed space. -/
def bracketPart (F : Fin 4 → Fin 3 → SpaceTime → E) (k : Fin 4) (l : Fin 3) (p : SpaceTime) : E :=
  ∑ j : Fin 4 × Fin 3, bracketMap (unitQuad ℝ j) k l • F j.1 j.2 p

/-- The operator of the cylinder with values in a normed space. -/
def cylinderPart (F : Fin 4 → Fin 3 → SpaceTime → E) : Fin 4 → Fin 3 → SpaceTime → E :=
  Fin.cons (fun l p => dirDeriv (axis none) (F 0 l) p +
      ∑ μ : Fin 3, dirDeriv (axis (some μ)) (F μ.succ l) p)
    fun μ l p => dirDeriv (axis none) (F μ.succ l) p - dirDeriv (axis (some μ)) (F 0 l) p +
      (dirDeriv (axis (some (μ + 1))) (F (μ + 2).succ l) p -
        dirDeriv (axis (some (μ + 2))) (F (μ + 1).succ l) p)

/-- The linearised operator along the path, on quadruples of triples of functions. -/
def flowOp (F : Fin 4 → Fin 3 → SpaceTime → E) (k : Fin 4) (l : Fin 3) (p : SpaceTime) : E :=
  cylinderPart F k l p + (slope * Real.tanh p.1) • bracketPart F k l p

/-- For real functions it is the operator of the cylinder plus the multiple of the bracket of the
values. -/
theorem flowOp_apply_real (F : Fin 4 → Fin 3 → SpaceTime → ℝ) (k : Fin 4) (l : Fin 3)
    (p : SpaceTime) : flowOp F k l p = cylinderOp (fun j => F j l) k p +
      slope * Real.tanh p.1 * bracketMap (fun a b => F a b p) k l := by
  have e : bracketPart F k l p = bracketMap (fun a b => F a b p) k l := by
    rw [show bracketMap (fun a b => F a b p) = bracketLin ℝ fun a b => F a b p from rfl,
      map_apply_eq_sum]
    simp [bracketPart, bracketLin, mul_comm]
  rw [flowOp, e, smul_eq_mul]
  refine congrArg (· + _) ?_
  refine Fin.cases ?_ (fun μ => ?_) k <;> rfl

/-- The operator commutes with linear maps. -/
theorem flowOp_clm_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →L[ℝ] E')
    {F : Fin 4 → Fin 3 → SpaceTime → E} (hF : ∀ k l, ContDiff ℝ ∞ (F k l)) (k : Fin 4)
    (l : Fin 3) (p : SpaceTime) :
    flowOp (fun a b q => L (F a b q)) k l p = L (flowOp F k l p) := by
  have e : ∀ a b v, dirDeriv v (fun q => L (F a b q)) p = L (dirDeriv v (F a b) p) :=
    fun a b v => by
    simp [dirDeriv, fderiv_fun_comp p L.differentiableAt ((hF a b).differentiable (by simp) p)]
  refine Fin.cases ?_ (fun μ => ?_) k <;> simp [flowOp, cylinderPart, bracketPart, e]

/-- The operator keeps decay and periodicity. -/
theorem flowOp_spec {F : Fin 4 → Fin 3 → SpaceTime → E} (hF : ∀ k l, ContDiff ℝ ∞ (F k l))
    (hp : ∀ k l, IsSlicePeriodic (F k l)) (k : Fin 4) (l : Fin 3) :
    ContDiff ℝ ∞ (flowOp F k l) ∧ IsSlicePeriodic (flowOp F k l) := by
  have hd : ∀ a b v, ContDiff ℝ ∞ (dirDeriv v (F a b)) := fun a b v =>
    ((hF a b).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hs : ContDiff ℝ ∞ fun p : SpaceTime => slope * Real.tanh p.1 :=
    contDiff_const.mul (isPath_tanh.smooth.comp contDiff_fst)
  have hb : ContDiff ℝ ∞ fun p => bracketPart F k l p :=
    ContDiff.sum fun j _ => (hF j.1 j.2).const_smul _
  have hpd : ∀ a b v t x (n : Fin 3 → ℤ),
      dirDeriv v (F a b) (t, x + fun i => (n i : ℝ)) = dirDeriv v (F a b) (t, x) :=
    fun a b v t x n => (hp a b).dirDeriv v t x n
  have hpv : ∀ a b t x (n : Fin 3 → ℤ), F a b (t, x + fun i => (n i : ℝ)) = F a b (t, x) :=
    fun a b t x n => hp a b t x n
  refine ⟨ContDiff.add ?_ (hs.smul hb), fun t x n => ?_⟩
  · refine Fin.cases ?_ (fun μ => ?_) k <;> simp only [cylinderPart, Fin.cons_zero, Fin.cons_succ]
    · exact (hd _ _ _).add (ContDiff.sum fun μ _ => hd _ _ _)
    · exact ((hd _ _ _).sub (hd _ _ _)).add ((hd _ _ _).sub (hd _ _ _))
  · refine Fin.cases ?_ (fun μ => ?_) k <;>
      simp [flowOp, cylinderPart, bracketPart, hpd, hpv]

/-- The gradient on a mode. -/
def gradient (n : Fin 3 → ℤ) (μ : Fin 3) : ℂ := 2 * Real.pi * Complex.I * (n μ : ℂ)

/-- The square of the symbol of a mode. -/
theorem symbolCLM_sq (n : Fin 3 → ℤ) (v : Mode) :
    symbolCLM (gradient n) (symbolCLM (gradient n) v) = modeLength n ^ 2 • v := by
  simp only [symbolCLM_apply, symbolMap_symbolMap]
  rw [show (-∑ μ, gradient n μ ^ 2) = ((modeLength n ^ 2 : ℝ) : ℂ) by
    rw [Complex.ofReal_pow]
    simp only [gradient]
    rw [sum_factor_sq, neg_neg]]
  exact algebraMap_smul ℂ (modeLength n ^ 2) v

/-- The symbol of a mode is bounded by its length. -/
theorem norm_symbolCLM_le (n : Fin 3 → ℤ) (v : Mode) :
    ‖symbolCLM (gradient n) v‖ ≤ 3 * modeLength n * ‖v‖ := by
  refine norm_symbolMap_le (fun μ => ?_) v
  simp only [gradient, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast, modeLength]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ μ))

/-- The length of a mode is bounded by its weight. -/
theorem modeLength_le (n : Fin 3 → ℤ) : modeLength n ≤ 2 * Real.pi * weight n := by
  refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt
    (Finset.sum_le_sum fun i _ => (sq_abs (n i : ℝ)).ge)).trans ?_) (by positivity)
  refine (Real.sqrt_le_iff).2 ⟨(weight_pos n).le,
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _).trans ?_⟩
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg _) (by simp [weight]) 2

/-- The coefficients of a quadruple of triples at a time. -/
def coeffVec (F : Fin 4 → Fin 3 → SpaceTime → ℂ) (n : Fin 3 → ℤ) (t : ℝ) : Mode :=
  fun k l => sliceCoeff (F k l) n t

variable {F : Fin 4 → Fin 3 → SpaceTime → ℂ}

/-- The coefficients of decaying quadruples are differentiable in the time. -/
theorem hasDerivAt_coeffVec (hδ : 0 ≤ δ) (hF : ∀ k l, IsDecaying δ (F k l)) (n : Fin 3 → ℤ)
    (t : ℝ) :
    HasDerivAt (coeffVec F n) (coeffVec (fun k l => dirDeriv (1, 0) (F k l)) n t) t :=
  hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun l => hasDerivAt_sliceCoeff hδ (hF k l) n t

/-- The coefficient of a sum. -/
theorem sliceCoeff_add {f g : SpaceTime → ℂ} {n : Fin 3 → ℤ} {t : ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    sliceCoeff (fun p => f p + g p) n t = sliceCoeff f n t + sliceCoeff g n t :=
  congrFun (coeff_add (integrableOn_unitCube (hf.comp (Continuous.prodMk_right t)))
    (integrableOn_unitCube (hg.comp (Continuous.prodMk_right t)))) n

/-- The coefficient of a difference. -/
theorem sliceCoeff_sub {f g : SpaceTime → ℂ} {n : Fin 3 → ℤ} {t : ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    sliceCoeff (fun p => f p - g p) n t = sliceCoeff f n t - sliceCoeff g n t :=
  congrFun (coeff_sub (integrableOn_unitCube (hf.comp (Continuous.prodMk_right t)))
    (integrableOn_unitCube (hg.comp (Continuous.prodMk_right t)))) n

/-- The coefficient of a combination with real weights depending on the time. -/
theorem sliceCoeff_sum_smul {β : Type*} [Fintype β] (c : β → ℝ → ℝ) {f : β → SpaceTime → ℂ}
    (hf : ∀ j, Continuous (f j)) (n : Fin 3 → ℤ) (t : ℝ) :
    sliceCoeff (fun p => ∑ j, c j p.1 • f j p) n t = ∑ j, c j t • sliceCoeff (f j) n t := by
  simp only [sliceCoeff, coeff, Finset.smul_sum]
  refine (integral_finsetSum _ fun j _ => integrableOn_unitCube
    (((contDiff_character (-n) (k := 0)).continuous.smul
      (((hf j).comp (Continuous.prodMk_right t)).const_smul (c j t))))).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_smul]
  simp only [smul_comm (c j t)]
  rfl

/-- **The coefficients of the operator.** -/
theorem coeffVec_flowOp (hδ : 0 ≤ δ) (hF : ∀ k l, IsDecaying δ (F k l) ∧ IsSlicePeriodic (F k l))
    (n : Fin 3 → ℤ) (t : ℝ) :
    coeffVec (flowOp F) n t = deriv (coeffVec F n) t + symbolCLM (gradient n) (coeffVec F n t) +
      smallTerm (coeffVec F n) t := by
  rw [(hasDerivAt_coeffVec hδ (fun k l => (hF k l).1) n t).deriv]
  have hc : ∀ a b v, Continuous (dirDeriv v (F a b)) := fun a b v =>
    ((hF a b).1.dirDeriv v).1.continuous
  have hv : ∀ a b (μ : Fin 3), sliceCoeff (dirDeriv ((0 : ℝ), Pi.single μ (1 : ℝ)) (F a b)) n t =
      gradient n μ * sliceCoeff (F a b) n t := fun a b μ => by
    rw [sliceCoeff_dirDeriv_snd (hF a b).1 (hF a b).2]
    simp [gradient, Pi.single_apply, apply_ite Complex.ofReal]
  funext k l
  have hB : sliceCoeff (fun p => (slope * Real.tanh p.1) • bracketPart F k l p) n t =
      smallTerm (coeffVec F n) t k l := by
    simp only [bracketPart, Finset.smul_sum, smul_smul]
    rw [sliceCoeff_sum_smul (fun j s => slope * Real.tanh s * bracketMap (unitQuad ℝ j) k l)
      (f := fun j => F j.1 j.2) (fun j => (hF j.1 j.2).1.1.continuous)]
    show _ = (slope * Real.tanh t) • bracketMap (coeffVec F n t) k l
    rw [show bracketMap (coeffVec F n t) = bracketLin ℂ (coeffVec F n t) from rfl, map_apply_eq_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : bracketMap (unitQuad ℂ j) k l = ((bracketMap (unitQuad ℝ j) k l : ℝ) : ℂ) := by
      rw [show unitQuad ℂ j = fun a b => ((unitQuad ℝ j a b : ℝ) : ℂ) by
        funext a b; simp [unitQuad, Pi.single_apply, ite_apply, apply_ite Complex.ofReal],
        bracketMap_ofReal]
    show _ = (slope * Real.tanh t) • (sliceCoeff (F j.1 j.2) n t * bracketMap (unitQuad ℂ j) k l)
    rw [e, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hBc : Continuous fun p => (slope * Real.tanh p.1) • bracketPart F k l p :=
    (continuous_const.mul (isPath_tanh.smooth.continuous.comp continuous_fst)).smul
      (continuous_finsetSum _ fun j _ => (hF j.1 j.2).1.1.continuous.const_smul _)
  show sliceCoeff (fun p => cylinderPart F k l p + (slope * Real.tanh p.1) • bracketPart F k l p)
    n t = sliceCoeff (dirDeriv (1, 0) (F k l)) n t + symbolMap (gradient n) (coeffVec F n t) k l +
      smallTerm (coeffVec F n) t k l
  rw [sliceCoeff_add (by
    refine Fin.cases ?_ (fun μ => ?_) k <;>
      simp only [cylinderPart, Fin.cons_zero, Fin.cons_succ] <;> fun_prop) hBc, hB]
  refine congrArg (· + _) ?_
  refine Fin.cases ?_ (fun μ => ?_) k
  · simp only [cylinderPart, symbolMap, Fin.cons_zero, Fin.sum_univ_three]
    rw [sliceCoeff_add (hc _ _ _) (by fun_prop), sliceCoeff_add (by fun_prop) (hc _ _ _),
      sliceCoeff_add (hc _ _ _) (hc _ _ _)]
    simp [hv, coeffVec, axis]
  · simp only [cylinderPart, symbolMap, Fin.cons_succ]
    rw [sliceCoeff_add (by fun_prop) (by fun_prop), sliceCoeff_sub (hc _ _ _) (hc _ _ _),
      sliceCoeff_sub (hc _ _ _) (hc _ _ _)]
    simp [hv, coeffVec, axis]
    ring

end GaugeAnalysis.WebSpectralFlow

end
