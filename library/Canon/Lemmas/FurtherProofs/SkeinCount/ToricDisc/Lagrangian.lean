/-
The toric brane of ℂ³ is a Lagrangian.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Model
import Canon.Lemmas.SkeinCount.FlatModel

/-!
# The toric brane is a Lagrangian

## Main definitions and results

* `SkeinCount.ToricDisc.symplectic`: the standard symplectic form of `ℂ³`.
* `SkeinCount.ToricDisc.isTamed_acs_zero`: it tames the standard complex structure.
* `SkeinCount.ToricDisc.isLagrangianEmbedding_brane`: the toric brane is a Lagrangian.
-/

open Module SkeinsOnBranes
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SkeinCount.ToricDisc

/-- The standard form of `ℂ³`. -/
def form : (ℂ × ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  Flat.form.compContinuousLinearMap (.pi ![.fst ℝ ℂ (ℂ × ℂ),
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ)),
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))])

/-- The standard form in coordinates. -/
theorem form_apply (v w : ℂ × ℂ × ℂ) : form ![v, w] =
    (conj v.1 * w.1).im + (conj v.2.1 * w.2.1).im + (conj v.2.2 * w.2.2).im := by
  have h : form ![v, w] = Flat.form ![![v.1, v.2.1, v.2.2], ![w.1, w.2.1, w.2.2]] :=
    congrArg Flat.form (funext fun i => by fin_cases i <;> funext k <;> fin_cases k <;> rfl)
  rw [h, Flat.form_apply, Fin.sum_univ_three]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  simp
  ring

/-- The standard form on a vector and its multiple by `i`. -/
theorem form_I_mul (v : ℂ × ℂ × ℂ) : form ![v, Complex.I • v] =
    ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 := by
  have h : ∀ z : ℂ, (conj z * (Complex.I * z)).im = ‖z‖ ^ 2 := fun z => by
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.I_mul_im, Complex.ofReal_re]
  rw [form_apply, ← h, ← h, ← h]
  rfl

/-- The standard form is positive on complex lines. -/
theorem form_I_mul_pos {v : ℂ × ℂ × ℂ} (hv : v ≠ 0) : 0 < form ![v, Complex.I • v] := by
  rw [form_I_mul]
  by_contra! h
  have h1 := sq_nonneg ‖v.1‖
  have h2 := sq_nonneg ‖v.2.1‖
  have h3 := sq_nonneg ‖v.2.2‖
  have h4 : ∀ z : ℂ, ‖z‖ ^ 2 = 0 → z = 0 := fun z hz =>
    norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hz)
  exact hv (Prod.ext (h4 _ (by linarith)) (Prod.ext (h4 _ (by linarith)) (h4 _ (by linarith))))

/-- A constant two-form is constant in the charts of a vector space. -/
theorem localTwoForm_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E [⋀^Fin 2]→L[ℝ] ℝ) (x : E) :
    Manifold.localTwoForm 𝓘(ℝ, E) E (fun _ => φ) x = fun _ => φ := by
  funext y
  ext v
  simp [Manifold.localTwoForm, chartAt_self_eq]
  rfl

/-- The standard symplectic form of `ℂ³`. -/
def symplectic : SymplecticForm 𝓘(ℝ, ℂ × ℂ × ℂ) (ℂ × ℂ × ℂ) where
  toFun _ := form
  contDiffWithinAt x := by
    rw [localTwoForm_const]
    exact contDiffWithinAt_const
  closed x := by
    rw [localTwoForm_const]
    simp only [extDerivWithin, fderivWithin_const_apply]
    rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  nondegenerate _ _ h := by_contra fun hv => (form_I_mul_pos hv).ne' (h _)

/-- The structure depends smoothly on the point. -/
theorem contDiff_structureMap (c : ℝ) : ContDiff ℝ ∞ (structureMap c) := by
  have h : ∀ b : ℂ, structureMap c b = structureMap c 0 + (ContinuousLinearMap.inr ℝ ℂ (ℂ × ℂ)).comp
      ((ContinuousLinearMap.inl ℝ ℂ ℂ).comp ((mulL (-2 * c * Complex.I * b)).comp
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (.fst ℝ ℂ (ℂ × ℂ))))) := fun b => by
    ext <;> simp [structureMap_apply]
  refine funext h ▸ ?_
  exact contDiff_const.add (contDiff_const.clm_comp (contDiff_const.clm_comp
    (((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp (contDiff_const.mul contDiff_id)).clm_comp
      contDiff_const)))

/-- The structure with the parameter `c` is an almost complex structure. -/
theorem isAlmostComplexStructure_acs (c : ℝ) : IsAlmostComplexStructure (acs c) where
  comp_self x := by
    ext1 v
    exact structureMap_structureMap c x.2.2 v
  contMDiff x₀ := (contMDiffAt_endSection_model_iff _ x₀).2
    ((contDiff_structureMap c).comp contDiff_snd.snd).contDiffAt

/-- It tames the standard complex structure. -/
theorem isTamed_acs_zero : symplectic.IsTamed (acs 0) :=
  ⟨isAlmostComplexStructure_acs 0, fun x v hv => by
    have h : ∀ v, structureMap 0 x.2.2 v = Complex.I • v := fun v => by
      rw [structureMap_apply]
      simp
      rfl
    refine (form_I_mul_pos hv).trans_eq (congrArg form (funext fun i => ?_))
    fin_cases i
    exacts [rfl, (h v).symm]⟩

/-- The point of three-space of a point of the brane. -/
def unbrane (b : ℂ × ℂ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp b.2.1.im * (b.1 / √(1 + ‖b.2.1‖ ^ 2)).re,
    Real.exp b.2.1.im * (b.1 / √(1 + ‖b.2.1‖ ^ 2)).im, b.2.1.re]

/-- The point of three-space depends continuously on the point of the brane. -/
theorem continuous_unbrane : Continuous unbrane := by
  have h : Continuous fun b : ℂ × ℂ × ℂ => b.1 / (√(1 + ‖b.2.1‖ ^ 2) : ℂ) :=
    continuous_fst.div (by fun_prop) fun b => Complex.ofReal_ne_zero.2 (by positivity)
  have h1 : Continuous fun b : ℂ × ℂ × ℂ => Real.exp b.2.1.im := by fun_prop
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
  fin_cases k
  exacts [h1.mul (Complex.continuous_re.comp h), h1.mul (Complex.continuous_im.comp h),
    Complex.continuous_re.comp continuous_snd.fst]

/-- A point of three-space can be read off from its point of the brane. -/
theorem unbrane_braneFormula {x : EuclideanSpace ℝ (Fin 3)} (hx : horizontal x ≠ 0) :
    unbrane (braneFormula x) = x := by
  have h0 : 0 < ‖horizontal x‖ := norm_pos_iff.2 hx
  have h1 : ((√(1 + ‖level x‖ ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h2 : Real.exp (level x).im = ‖horizontal x‖ := by
    simp [level, Real.exp_log h0]
  have h3 : (‖horizontal x‖ : ℂ) * (horizontal x / ‖horizontal x‖) = horizontal x :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')
  rw [unbrane, braneFormula]
  simp only
  rw [mul_div_cancel_right₀ _ h1, h2, ← Complex.re_ofReal_mul, ← Complex.im_ofReal_mul, h3,
    horizontal_apply]
  ext k
  fin_cases k <;> simp [level]

/-- The identity behind the vanishing of the standard form on the brane. -/
theorem isotropy {z w : ℂ} (hz : conj z * z = 1) {ρ : ℝ} (hρ : ρ ≠ 0) (s t : ℝ) (a b : ℂ) :
    (conj (z * (s * Complex.I * ρ + (conj w * a).re / ρ)) *
        (z * (t * Complex.I * ρ + (conj w * b).re / ρ))).im + (conj a * b).im +
      (conj (conj (z * (s * Complex.I * w + a))) * conj (z * (t * Complex.I * w + b))).im = 0 := by
  have h1 : ∀ A B, conj (z * A) * (z * B) = conj A * B := fun A B => by
    rw [map_mul]
    linear_combination conj A * B * hz
  have h2 : ∀ A B, conj (conj (z * A)) * conj (z * B) = A * conj B := fun A B => by
    rw [map_mul, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj]
    linear_combination A * conj B * hz
  rw [h1, h2]
  simp [-Complex.ofReal_div]
  field_simp
  ring

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}

/-- The toric brane is a Lagrangian. -/
theorem isLagrangianEmbedding_brane (hU : IsTube U) :
    symplectic.IsLagrangianEmbedding (𝓡 3) (brane U) := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ (brane U) := fun x =>
    (contDiffAt_braneFormula (hU.horizontal_ne_zero x x.2)).contMDiffAt.comp x
      contMDiff_subtype_val.contMDiffAt
  have hq : ∀ (x : U) (v : EuclideanSpace ℝ (Fin 3)),
      horizontal v = horizontal v / horizontal x.1 * horizontal x.1 := fun x v =>
    (div_mul_cancel₀ _ (hU.horizontal_ne_zero x x.2)).symm
  refine ⟨⟨.of_comp hs.continuous continuous_unbrane ?_, hs, fun x => ?_⟩, ?_, fun x v u => ?_⟩
  · have h : unbrane ∘ brane U = Subtype.val := funext fun x =>
      unbrane_braneFormula (hU.horizontal_ne_zero x x.2)
    exact h ▸ Topology.IsEmbedding.subtypeVal
  · refine (injective_iff_map_eq_zero (braneDeriv x)).2 fun v hv => ?_
    have h0 := hU.horizontal_ne_zero x x.2
    rw [braneDeriv_eq h0, fderiv_braneFormula h0 (hq x v)] at hv
    have h1 : v 2 + (horizontal v / horizontal x.1).re * Complex.I = 0 :=
      congrArg (fun b => b.2.1) hv
    have h2 : v 2 = 0 := by simpa using congrArg Complex.re h1
    have h3 : (horizontal v / horizontal x.1).re = 0 := by simpa using congrArg Complex.im h1
    have h4 := congrArg Prod.fst hv
    simp only [h1, mul_zero, Complex.zero_re, Complex.ofReal_zero, zero_div, add_zero] at h4
    have h5 : (horizontal v / horizontal x.1).im = 0 := by
      have h6 : ((√(1 + ‖level x.1‖ ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
      have h7 : (‖horizontal x.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
      simpa [h0, h6, h7] using h4
    have h8 : horizontal v = 0 := by
      rw [hq x v, Complex.ext (z := horizontal v / horizontal x.1) (w := 0) h3 h5, zero_mul]
    rw [horizontal_apply] at h8
    ext k
    fin_cases k
    exacts [congrArg Complex.re h8, congrArg Complex.im h8, h2]
  · simp [finrank_prod, Complex.finrank_real_complex]
  · show form ![braneDeriv x v, braneDeriv x u] = 0
    have h0 := hU.horizontal_ne_zero x x.2
    rw [braneDeriv_eq h0, fderiv_braneFormula h0 (hq x v), fderiv_braneFormula h0 (hq x u),
      form_apply]
    refine isotropy ?_ (by positivity) _ _ _ _
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_div, Complex.norm_real,
      norm_norm, div_self (norm_ne_zero_iff.2 h0), one_pow, Complex.ofReal_one]

end SkeinCount.ToricDisc
