import Canon.Lemmas.Hyperbolic.FrameFlow.Density
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Bumps of polynomially bounded Sobolev size on `SL(2, ℂ)`

A smooth function of the matrix entries restricts to a smooth function on the group and its Lie
derivatives are again of that form. Scaling one cut-off gives bumps of mass one supported within
`w` of the identity whose derivatives up to order two, also of their two-sided translates by a
compact set, are bounded by a power of `1 / w`.

## Main results

* `Hyperbolic.FrameFlow.derivFun_comp_val`: Lie derivatives of restricted functions.
* `Hyperbolic.FrameFlow.exists_pow_le_measure_nearOne`: small balls have polynomially large Haar
  measure.
* `Hyperbolic.FrameFlow.exists_sobolev_bump`: the bumps.
-/

noncomputable section

open MeasureTheory Matrix Complex Filter Set
open scoped Matrix.Norms.Elementwise Topology ContDiff

namespace Hyperbolic.FrameFlow

/-- The ambient space of the group: complex `2 × 2` matrices. -/
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- The adjugate of a two-by-two matrix is affine in it. -/
lemma adjugate_eq_trace_sub (A : Mat) : A.adjugate = A.trace • (1 : Mat) - A := by
  rw [adjugate_fin_two, trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The adjugate of a two-by-two matrix has the same elementwise norm. -/
lemma norm_adjugate_le (A : Mat) : ‖A.adjugate‖ ≤ ‖A‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).2 fun i j => ?_
  rw [adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simpa using norm_entry_le_entrywise_sup_norm A

/-- The infinitesimal left action of a matrix, through its traceless part. -/
def infAct (X₀ : Mat) : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ ((X₀.trace / 2) • (1 : Mat) - X₀))

/-- The value of the infinitesimal action. -/
lemma infAct_apply (X₀ A : Mat) : infAct X₀ A = ((X₀.trace / 2) • (1 : Mat) - X₀) * A := rfl

/-- The derivative of a function of the entries in the direction of the infinitesimal action. -/
def entryDeriv (X₀ : Mat) (f : Mat → ℝ) (A : Mat) : ℝ := fderiv ℝ f A (infAct X₀ A)

/-- Derivatives of smooth functions of the entries are smooth. -/
lemma contDiff_entryDeriv (X₀ : Mat) {f : Mat → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (entryDeriv X₀ f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply (infAct X₀).contDiff

/-- The inverse of the scaled matrix as a function of the entries. -/
lemma coe_nrm_inv {A : Mat} (hA : A.det ≠ 0) :
    (((nrm A)⁻¹ : G) : Mat) = scaleFactor A • (A.trace • (1 : Mat) - A) := by
  rw [SpecialLinearGroup.coe_inv, coe_nrm hA, adjugate_eq_trace_sub, trace_smul, smul_sub,
    smul_smul, smul_eq_mul]

/-- A smooth function of the entries is a smooth function on the group. -/
theorem comp_val_mem_smoothFunctions {f : Mat → ℝ} (hf : ContDiff ℝ ∞ f) :
    (fun g : G => f g.1) ∈ smoothFunctions G := fun q => by
  have hR : ContDiff ℝ ∞ fun A : Mat => A * (q : Mat) :=
    (LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ (q : Mat))).contDiff
  exact ((hf.comp hR).comp_contDiffOn contDiffOn_coe_nrm_inv).congr fun A _ => by
    simp [orbitFun]

/-- The velocity at the identity of the inverse of the scaled matrix. -/
lemma hasDerivAt_coe_nrm_inv (X₀ : Mat) :
    HasDerivAt (fun s : ℝ => (((nrm (1 + s • X₀))⁻¹ : G) : Mat))
      ((X₀.trace / 2) • (1 : Mat) - X₀) 0 := by
  have hA : HasDerivAt (fun s : ℝ => 1 + s • X₀) X₀ 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).smul_const X₀).const_add 1).congr_deriv (one_smul ℝ X₀)
  have h : ∀ i j, HasDerivAt (fun s : ℝ => (1 + s • X₀) i j) (X₀ i j) 0 := fun i j =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hA i) j
  have hdet : HasDerivAt (fun s : ℝ => (1 + s • X₀).det) X₀.trace 0 := by
    have := ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
    simp only [det_fin_two, trace_fin_two]
    simpa [one_apply] using! this
  have htr : HasDerivAt (fun s : ℝ => (1 + s • X₀).trace) X₀.trace 0 := by
    simp only [trace_fin_two]
    exact (h 0 0).add (h 1 1)
  have hs : HasDerivAt (fun s : ℝ => scaleFactor (1 + s • X₀)) (-X₀.trace / 2) 0 := by
    have := ((hdet.clog_real (by simp)).neg.div_const 2).cexp
    simpa [scaleFactor] using this
  have hprod := hs.smul ((htr.smul_const (1 : Mat)).sub hA)
  have hev : (fun s : ℝ => (((nrm (1 + s • X₀))⁻¹ : G) : Mat)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => scaleFactor (1 + s • X₀) • ((1 + s • X₀).trace • (1 : Mat) - (1 + s • X₀)) := by
    filter_upwards [hdet.continuousAt.eventually_ne
      (show (1 + (0 : ℝ) • X₀).det ≠ 0 by simp)] with s hs using coe_nrm_inv hs
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [zero_smul, add_zero, scaleFactor, det_one, Complex.log_one, neg_zero, zero_div,
    Complex.exp_zero, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The Lie derivative of a function of the entries. -/
theorem derivFun_comp_val (X₀ : Mat) {f : Mat → ℝ} (hf : ContDiff ℝ ∞ f) :
    derivFun X₀ (fun g : G => f g.1) = fun g => entryDeriv X₀ f g.1 := by
  funext q
  have h := hasFDerivAt_orbitFun (comp_val_mem_smoothFunctions hf) q one_mem_posDet
  have hline : HasDerivAt (fun s : ℝ => (1 : Mat) + s • X₀) X₀ 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).smul_const X₀).const_add 1).congr_deriv (one_smul ℝ X₀)
  have h1 := h.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  let R : Mat →L[ℝ] Mat := LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ (q : Mat))
  have h2 : HasDerivAt (fun s : ℝ => f (R (((nrm (1 + s • X₀))⁻¹ : G) : Mat)))
      (fderiv ℝ f q.1 (R ((X₀.trace / 2) • (1 : Mat) - X₀))) 0 := by
    refine ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq
      (0 : ℝ) (R.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_coe_nrm_inv X₀)) ?_
    simp [R]
  exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [orbitFun, R]))

/-- The elements within `r` of the identity in the elementwise norm. -/
def nearOne (r : ℝ) : Set G := {g | ‖g.1 - 1‖ ≤ r}

/-- The neighbourhoods `nearOne` are compact. -/
lemma isCompact_nearOne (r : ℝ) : IsCompact (nearOne r) := by
  haveI : ProperSpace Mat := inferInstanceAs (ProperSpace (Fin 2 → Fin 2 → ℂ))
  have h := (SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isCompact_preimage
    (isCompact_closedBall (1 : Mat) r)
  simp only [Set.preimage, Metric.mem_closedBall, dist_eq_norm] at h
  exact h

/-- `nearOne r` is a neighbourhood of the identity for positive `r`. -/
lemma nearOne_mem_nhds {r : ℝ} (hr : 0 < r) : nearOne r ∈ 𝓝 (1 : G) := by
  refine mem_of_superset ((isOpen_lt (f := fun g : G => ‖g.1 - 1‖) (g := fun _ => r)
    (continuous_norm.comp (continuous_subtype_val.sub continuous_const))
    continuous_const).mem_nhds (show ‖((1 : G) : Mat) - 1‖ < r by simpa using hr))
    fun g hg => le_of_lt (a := ‖g.1 - 1‖) hg

section Measure

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- Small balls around the identity have polynomially large measure. -/
theorem exists_pow_le_measure_nearOne :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → c * r ^ 8 ≤ (μ (nearOne r)).toReal := by
  haveI := locallyCompactSpace_G
  set V := nearOne (1 / 2)
  have hV : μ V ≠ ⊤ := (isCompact_nearOne _).measure_lt_top.ne
  have hV0 : 0 < μ V :=
    Measure.measure_pos_of_mem_nhds μ (nearOne_mem_nhds (by norm_num))
  refine ⟨(μ V).toReal / 35 ^ 8, div_pos (ENNReal.toReal_pos hV0.ne' hV) (by positivity),
    fun r hr hr1 => ?_⟩
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, 6 / r ≤ n ∧ (n : ℝ) ≤ 7 / r :=
    ⟨⌈6 / r⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by
      rw [div_add_one hr.ne']; gcongr; linarith)⟩
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  let key : G → Fin 2 × Fin 2 × Bool → ℤ := fun g p =>
    ⌊(n : ℝ) * (if p.2.2 then (g.1 p.1 p.2.1).re else (g.1 p.1 p.2.1).im)⌋
  let box : Finset (Fin 2 × Fin 2 × Bool → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(2 * n : ℤ)) (2 * n)
  have hnorm : ∀ g ∈ V, ‖g.1‖ ≤ 3 / 2 := fun g hg => by
    have h1 : ‖(1 : Mat)‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).2 fun i j => by
      fin_cases i <;> fin_cases j <;> simp
    have := norm_le_norm_add_norm_sub' g.1 1
    have hg' : ‖g.1 - 1‖ ≤ 1 / 2 := hg
    linarith
  have hcov : V ⊆ ⋃ k ∈ box, V ∩ key ⁻¹' {k} := fun g hg => by
    refine Set.mem_biUnion (Fintype.mem_piFinset.2 fun p => ?_) ⟨hg, rfl⟩
    have hx : |if p.2.2 then (g.1 p.1 p.2.1).re else (g.1 p.1 p.2.1).im| ≤ 2 := by
      have := (norm_entry_le_entrywise_sup_norm g.1 (i := p.1) (j := p.2.1)).trans (hnorm g hg)
      split
      · exact (abs_re_le_norm _).trans (by linarith)
      · exact (abs_im_le_norm _).trans (by linarith)
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    rw [Finset.mem_Icc]
    constructor
    · refine Int.le_floor.2 ?_
      push_cast
      nlinarith
    · have h := Int.floor_le ((n : ℝ) *
        if p.2.2 then (g.1 p.1 p.2.1).re else (g.1 p.1 p.2.1).im)
      have h' : (key g p : ℝ) ≤ ((2 * n : ℤ) : ℝ) := h.trans (by push_cast; nlinarith)
      exact_mod_cast h'
  have hpiece : ∀ k ∈ box, μ (V ∩ key ⁻¹' {k}) ≤ μ (nearOne r) := fun k _ => by
    rcases eq_empty_or_nonempty (V ∩ key ⁻¹' {k}) with h0 | ⟨g₀, hg₀, hk₀⟩
    · simp [h0]
    calc μ (V ∩ key ⁻¹' {k}) ≤ μ ((g₀⁻¹ * ·) ⁻¹' nearOne r) := measure_mono ?_
      _ = μ (nearOne r) := measure_preimage_mul μ _ _
    rintro g ⟨-, hk⟩
    have hd : ‖g.1 - g₀.1‖ ≤ r / 3 := (Matrix.norm_le_iff (by positivity)).2 fun i j => by
      have hb : ∀ b, key g (i, j, b) = key g₀ (i, j, b) := fun b => by
        rw [show key g = k from hk, show key g₀ = k from hk₀]
      have hclose : ∀ x y : ℝ, ⌊(n : ℝ) * x⌋ = ⌊(n : ℝ) * y⌋ → |x - y| ≤ r / 6 := fun x y e => by
        have h := (Int.abs_sub_lt_one_of_floor_eq_floor e).le
        rw [← mul_sub, abs_mul, abs_of_pos hn0] at h
        have h6 : 6 ≤ n * r := by rwa [div_le_iff₀ hr] at hn
        nlinarith [abs_nonneg (x - y)]
      have hre := hclose _ _ (hb true)
      have him := hclose _ _ (hb false)
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Matrix.sub_apply, sub_re, sub_im]
      simp at hre him
      linarith
    show ‖(g₀⁻¹ * g).1 - 1‖ ≤ r
    have e : (g₀⁻¹ * g).1 - 1 = g₀.1.adjugate * (g.1 - g₀.1) := by
      rw [mul_sub, adjugate_mul, g₀.2, one_smul, SpecialLinearGroup.coe_mul,
        SpecialLinearGroup.coe_inv]
    rw [e]
    refine (norm_mul_le_two_mul _ _).trans ?_
    calc 2 * ‖g₀.1.adjugate‖ * ‖g.1 - g₀.1‖ ≤ 2 * (3 / 2) * (r / 3) := by
          gcongr
          exact (norm_adjugate_le _).trans (hnorm g₀ hg₀)
      _ = r := by ring
  have hsum : μ V ≤ box.card • μ (nearOne r) :=
    ((measure_mono hcov).trans (measure_biUnion_finset_le _ _)).trans
      (Finset.sum_le_card_nsmul _ _ _ hpiece)
  have hW : μ (nearOne r) ≠ ⊤ := (isCompact_nearOne _).measure_lt_top.ne
  have hreal : (μ V).toReal ≤ box.card * (μ (nearOne r)).toReal := by
    have := ENNReal.toReal_mono (by simp [nsmul_eq_mul, ENNReal.mul_ne_top, hW]) hsum
    simpa [nsmul_eq_mul] using this
  have hcard : (box.card : ℝ) ≤ (35 / r) ^ 8 := by
    have h : box.card = (4 * n + 1) ^ 8 := by
      simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      congr 1
      omega
    rw [h]
    push_cast
    gcongr
    have h7 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hn0.ne')
    have : 5 * (n : ℝ) ≤ 35 / r := by
      rw [le_div_iff₀ hr]
      rw [le_div_iff₀ hr] at hn'
      linarith
    linarith
  have hfin := hreal.trans (mul_le_mul_of_nonneg_right hcard ENNReal.toReal_nonneg)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hfin
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end Measure

/-- The sum of the squared moduli of the entries of a matrix. -/
def matSq (A : Mat) : ℝ := ∑ i, ∑ j, ((A i j).re ^ 2 + (A i j).im ^ 2)

/-- A cut-off near the zero matrix. -/
def cutOff (A : Mat) : ℝ := Real.smoothTransition (2 - 4 * matSq A)

/-- The cut-off is smooth. -/
lemma contDiff_cutOff : ContDiff ℝ ∞ cutOff := by
  refine Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)))
  exact ((reCLM.contDiff.comp (contDiff_apply_apply ℝ ℂ i j)).pow 2).add
    ((imCLM.contDiff.comp (contDiff_apply_apply ℝ ℂ i j)).pow 2)

/-- The cut-off vanishes outside the unit ball. -/
lemma cutOff_eq_zero {A : Mat} (h : 1 < ‖A‖) : cutOff A = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
  by_contra hh
  refine h.not_ge ((Matrix.norm_le_iff zero_le_one).2 fun i j => ?_)
  rw [Complex.norm_def]
  refine Real.sqrt_le_one.2 ?_
  have h1 : (A i j).re ^ 2 + (A i j).im ^ 2 ≤ matSq A :=
    le_trans (Finset.single_le_sum (f := fun l => (A i l).re ^ 2 + (A i l).im ^ 2)
      (fun l _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun m => ∑ l, ((A m l).re ^ 2 + (A m l).im ^ 2))
        (fun m _ => Finset.sum_nonneg fun l _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ i))
  rw [normSq_apply]
  linarith [not_le.1 hh]

/-- The cut-off is one near the zero matrix. -/
lemma cutOff_eq_one {A : Mat} (h : ‖A‖ ≤ 1 / 4) : cutOff A = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : ∀ i j, (A i j).re ^ 2 + (A i j).im ^ 2 ≤ 1 / 16 := fun i j => by
    have := (norm_entry_le_entrywise_sup_norm A (i := i) (j := j)).trans h
    rw [Complex.norm_def, Real.sqrt_le_left (by norm_num), normSq_apply] at this
    linarith
  simp only [matSq, Fin.sum_univ_two]
  linarith [h1 0 0, h1 0 1, h1 1 0, h1 1 1]

/-- The affine map `A ↦ s (a A b - 1)`. -/
def scaleMap (s : ℝ) (a b A : Mat) : Mat := s • (a * A * b - 1)

/-- The first two derivatives of the cut-off, evaluated on bounded vectors, are bounded. -/
lemma exists_cutOff_deriv_bound (L : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ A v : Mat, ‖v‖ ≤ L → |fderiv ℝ cutOff A v| ≤ B ∧
      ∀ q : Mat × Mat, ‖q‖ ≤ L →
        |fderiv ℝ (fun p : Mat × Mat => fderiv ℝ cutOff p.1 p.2) (A, v) q| ≤ B := by
  haveI : ProperSpace Mat := inferInstanceAs (ProperSpace (Fin 2 → Fin 2 → ℂ))
  set Ψ : Mat × Mat → ℝ := fun p => fderiv ℝ cutOff p.1 p.2 with hΨdef
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_cutOff.contDiff_fderiv_apply (by simp)
  have hz1 : ∀ A : Mat, 1 < ‖A‖ → ∀ v, fderiv ℝ cutOff A v = 0 := fun A hA v => by
    have he : cutOff =ᶠ[𝓝 A] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hA] with B hB
      exact cutOff_eq_zero hB
    rw [he.fderiv_eq]
    simp
  have hc2 : Continuous fun x : (Mat × Mat) × (Mat × Mat) => fderiv ℝ Ψ x.1 x.2 :=
    hΨ.continuous_fderiv_apply (by simp)
  have hball : IsCompact (Metric.closedBall (0 : Mat) (max 1 L) ×ˢ
      Metric.closedBall (0 : Mat) (max 1 L)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B₁, hB₁⟩ := hball.exists_bound_of_continuousOn hΨ.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := (hball.prod hball).exists_bound_of_continuousOn hc2.continuousOn
  refine ⟨max 0 (max B₁ B₂), le_max_left _ _, fun A v hv => ?_⟩
  rcases lt_or_ge 1 ‖A‖ with hA | hA
  · refine ⟨by simp [hz1 A hA v], fun q _ => ?_⟩
    have he : Ψ =ᶠ[𝓝 (A, v)] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_fst.norm)).mem_nhds
        (show 1 < ‖((A, v) : Mat × Mat).1‖ from hA)] with p hp
      exact hz1 p.1 hp p.2
    rw [he.fderiv_eq]
    simp
  · have hAv : (A, v) ∈ Metric.closedBall (0 : Mat) (max 1 L) ×ˢ
        Metric.closedBall (0 : Mat) (max 1 L) :=
      ⟨mem_closedBall_zero_iff.2 (hA.trans (le_max_left _ _)),
        mem_closedBall_zero_iff.2 (hv.trans (le_max_right _ _))⟩
    refine ⟨(hB₁ _ hAv).trans ((le_max_left _ _).trans (le_max_right _ _)), fun q hq => ?_⟩
    exact (hB₂ ((A, v), q) ⟨hAv,
      mem_closedBall_zero_iff.2 ((norm_fst_le q).trans (hq.trans (le_max_right _ _))),
      mem_closedBall_zero_iff.2 ((norm_snd_le q).trans (hq.trans (le_max_right _ _)))⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- Two derivatives of a scaled translated cut-off are bounded by the square of the scale. -/
lemma exists_entryDeriv_bound (R : ℝ) (X₀ Y₀ : Mat) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → ∀ a b A : Mat, ‖a‖ ≤ R → ‖b‖ ≤ R → ‖A‖ ≤ R →
      |entryDeriv X₀ (fun B => cutOff (scaleMap s a b B)) A| ≤ C * s ^ 2 ∧
      |entryDeriv Y₀ (entryDeriv X₀ fun B => cutOff (scaleMap s a b B)) A| ≤ C * s ^ 2 := by
  set x₀ := 2 * ‖(X₀.trace / 2) • (1 : Mat) - X₀‖
  set y₀ := 2 * ‖(Y₀.trace / 2) • (1 : Mat) - Y₀‖
  set L := 4 * R ^ 2 * ((1 + x₀) * (1 + y₀) * |R|)
  obtain ⟨B, hB0, hB⟩ := exists_cutOff_deriv_bound L
  refine ⟨B, hB0, fun s hs a b A ha hb hA => ?_⟩
  have hs0 : (0 : ℝ) < s := zero_lt_one.trans_le hs
  have hR : 0 ≤ R := (norm_nonneg _).trans hA
  have hss : s ≤ s ^ 2 := by nlinarith
  have hu : ∀ Z x : Mat, ‖infAct Z x‖ ≤ 2 * ‖(Z.trace / 2) • (1 : Mat) - Z‖ * ‖x‖ := fun Z x =>
    norm_mul_le_two_mul _ _
  let M : Mat →L[ℝ] Mat := LinearMap.toContinuousLinearMap
    ((LinearMap.mulRight ℝ b).comp (LinearMap.mulLeft ℝ a))
  have hM : ∀ v, M v = a * v * b := fun v => rfl
  have hMn : ∀ v r, ‖v‖ ≤ r → ‖M v‖ ≤ 4 * R ^ 2 * r := fun v r hv => by
    have hr : 0 ≤ r := (norm_nonneg _).trans hv
    calc ‖a * v * b‖ ≤ 2 * (2 * ‖a‖ * ‖v‖) * ‖b‖ := (norm_mul_le_two_mul _ _).trans
          (by gcongr; exact norm_mul_le_two_mul _ _)
      _ ≤ 2 * (2 * R * r) * R := by gcongr
      _ = 4 * R ^ 2 * r := by ring
  set T := scaleMap s a b
  have hT : ∀ x, HasFDerivAt T (s • M) x := fun x => by
    have h := ((M.hasFDerivAt (x := x)).sub_const (1 : Mat)).const_smul s
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [T, scaleMap, hM])
  have hf : ∀ x, HasFDerivAt (fun B => cutOff (T B))
      ((fderiv ℝ cutOff (T x)).comp (s • M)) x := fun x =>
    ((contDiff_cutOff.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x (hT x)
  set Ψ : Mat × Mat → ℝ := fun p => fderiv ℝ cutOff p.1 p.2
  have hfirst : entryDeriv X₀ (fun B => cutOff (T B)) =
      fun x => s * Ψ (T x, M (infAct X₀ x)) := funext fun x => by
    rw [entryDeriv, (hf x).fderiv]
    show fderiv ℝ cutOff (T x) (s • M (infAct X₀ x)) = _
    rw [map_smul]; rfl
  have hx0 : 0 ≤ x₀ := by positivity
  have hy0 : 0 ≤ y₀ := by positivity
  have hR' : |R| = R := abs_of_nonneg hR
  have hXA : ‖M (infAct X₀ A)‖ ≤ L := by
    refine (hMn _ _ ((hu X₀ A).trans (mul_le_mul_of_nonneg_left hA (by positivity)))).trans ?_
    show 4 * R ^ 2 * (x₀ * R) ≤ L
    simp only [L, hR']
    gcongr
    nlinarith [mul_nonneg hx0 hy0]
  have hYA : ‖M (infAct Y₀ A)‖ ≤ L := by
    refine (hMn _ _ ((hu Y₀ A).trans (mul_le_mul_of_nonneg_left hA (by positivity)))).trans ?_
    show 4 * R ^ 2 * (y₀ * R) ≤ L
    simp only [L, hR']
    gcongr
    nlinarith [mul_nonneg hx0 hy0]
  have hXYA : ‖M (infAct X₀ (infAct Y₀ A))‖ ≤ L := by
    refine (hMn _ _ ((hu X₀ _).trans (mul_le_mul_of_nonneg_left
      ((hu Y₀ A).trans (mul_le_mul_of_nonneg_left hA (by positivity))) (by positivity)))).trans ?_
    show 4 * R ^ 2 * (x₀ * (y₀ * R)) ≤ L
    simp only [L, hR', ← mul_assoc]
    gcongr <;> linarith
  constructor
  · rw [hfirst, abs_mul, abs_of_pos hs0]
    calc s * |Ψ (T A, M (infAct X₀ A))| ≤ s * B :=
          mul_le_mul_of_nonneg_left (hB _ _ hXA).1 hs0.le
      _ ≤ B * s ^ 2 := by nlinarith
  · have hΨ : ContDiff ℝ ∞ Ψ := contDiff_cutOff.contDiff_fderiv_apply (by simp)
    have hin : HasFDerivAt (fun x => (T x, M (infAct X₀ x))) ((s • M).prod (M.comp (infAct X₀))) A :=
      (hT A).prodMk (M.comp (infAct X₀)).hasFDerivAt
    have hd := ((hΨ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp A hin).const_mul s
    rw [hfirst, entryDeriv]
    rw [show fderiv ℝ (fun x => s * Ψ (T x, M (infAct X₀ x))) A = _ from hd.fderiv]
    set q : Mat × Mat := (M (infAct Y₀ A), s⁻¹ • M (infAct X₀ (infAct Y₀ A)))
    show |s * fderiv ℝ Ψ (T A, M (infAct X₀ A))
      (s • M (infAct Y₀ A), M (infAct X₀ (infAct Y₀ A)))| ≤ _
    rw [show (s • M (infAct Y₀ A), M (infAct X₀ (infAct Y₀ A))) = s • q by
      simp [q, Prod.smul_mk, smul_smul, hs0.ne'], map_smul, smul_eq_mul, ← mul_assoc, abs_mul,
      abs_of_pos (mul_pos hs0 hs0), ← sq, mul_comm B]
    refine mul_le_mul_of_nonneg_left ((hB _ _ hXA).2 q ?_) (sq_nonneg s)
    rw [Prod.norm_def, max_le_iff]
    refine ⟨hYA, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hs)).trans hXYA

/-- Lie derivatives commute with multiplication by a constant. -/
lemma derivFun_const_mul (X₀ : Mat) {F : G → ℝ} (hF : F ∈ smoothFunctions G) (c : ℝ) :
    derivFun X₀ (fun g => c * F g) = fun g => c * derivFun X₀ F g :=
  congrArg Subtype.val ((derivLin X₀).map_smul c ⟨F, hF⟩)

/-- The two-sided translates by a compact set of the scaled cut-off, and their first two Lie
derivatives, are bounded by the square of the scale. -/
lemma exists_translate_cutOff_bound {K : Set G} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → ∀ a ∈ K, ∀ b ∈ K,
      (fun g : G => cutOff (scaleMap s a.1 b.1 g.1)) ∈ smoothFunctions G ∧
        ∀ g : G, |cutOff (scaleMap s a.1 b.1 g.1)| ≤ C * s ^ 2 ∧
          (∀ i : Fin 6, |derivFun (![hMat, I • hMat, eMat, I • eMat, fMat, I • fMat] i)
            (fun g : G => cutOff (scaleMap s a.1 b.1 g.1)) g| ≤ C * s ^ 2) ∧
          ∀ i j : Fin 6, |derivFun (![hMat, I • hMat, eMat, I • eMat, fMat, I • fMat] i)
            (derivFun (![hMat, I • hMat, eMat, I • eMat, fMat, I • fMat] j)
              (fun g : G => cutOff (scaleMap s a.1 b.1 g.1))) g| ≤ C * s ^ 2 := by
  set X : Fin 6 → Mat := ![hMat, I • hMat, eMat, I • eMat, fMat, I • fMat]
  have hK' : IsCompact ((fun p : G × G × G => (p.1⁻¹ * p.2.1 * p.2.2⁻¹).1) ''
      (K ×ˢ nearOne 1 ×ˢ K)) :=
    (hK.prod ((isCompact_nearOne 1).prod hK)).image (by fun_prop)
  obtain ⟨R₁, hR₁⟩ := hK'.isBounded.exists_norm_le
  obtain ⟨R₂, hR₂⟩ :=
    (hK.image (f := fun g : G => g.1) continuous_subtype_val).isBounded.exists_norm_le
  choose C hC0 hC using fun i j : Fin 6 => exists_entryDeriv_bound (max R₁ R₂) (X j) (X i)
  set C' := ∑ i, ∑ j, C i j
  have hC' : ∀ i j, C i j ≤ 1 + C' := fun i j =>
    (le_trans (Finset.single_le_sum (f := fun l => C i l) (fun l _ => hC0 i l) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun m => ∑ l, C m l)
        (fun m _ => Finset.sum_nonneg fun l _ => hC0 m l) (Finset.mem_univ i))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC0 i j
  refine ⟨1 + C', by positivity, fun s hs a ha b hb => ?_⟩
  have hf : ContDiff ℝ ∞ fun A => cutOff (scaleMap s a.1 b.1 A) :=
    contDiff_cutOff.comp (ContDiff.const_smul s
      ((((LinearMap.toContinuousLinearMap ((LinearMap.mulRight ℝ b.1).comp
        (LinearMap.mulLeft ℝ a.1)))).contDiff).sub contDiff_const))
  set F : G → ℝ := fun g => cutOff (scaleMap s a.1 b.1 g.1)
  have hsub : tsupport F ⊆ (fun g => a * g * b) ⁻¹' nearOne 1 := by
    refine closure_minimal (fun g hg => ?_)
      ((isCompact_nearOne 1).isClosed.preimage (by fun_prop))
    by_contra hgw
    refine hg (cutOff_eq_zero ?_)
    rw [scaleMap, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs)]
    have h1 : 1 < ‖(a * g * b).1 - 1‖ := not_le.1 hgw
    simp only [SpecialLinearGroup.coe_mul] at h1
    nlinarith [norm_nonneg (a.1 * g.1 * b.1 - 1)]
  have hin : ∀ g : G, g ∈ tsupport F → ‖g.1‖ ≤ max R₁ R₂ := fun g hg =>
    le_max_of_le_left (hR₁ _ ⟨(a, a * g * b, b), ⟨ha, hsub hg, hb⟩,
      congrArg Subtype.val (show a⁻¹ * (a * g * b) * b⁻¹ = g by group)⟩)
  have hbd : ∀ (x : ℝ) (i j : Fin 6), |x| ≤ C i j * s ^ 2 → |x| ≤ (1 + C') * s ^ 2 :=
    fun x i j hx => hx.trans (mul_le_mul_of_nonneg_right (hC' i j) (sq_nonneg s))
  have ha' := (hR₂ _ ⟨a, ha, rfl⟩).trans (le_max_right R₁ R₂)
  have hb' := (hR₂ _ ⟨b, hb, rfl⟩).trans (le_max_right R₁ R₂)
  have h0 : 0 ≤ (1 + C') * s ^ 2 := by positivity
  have hd1 : ∀ j, derivFun (X j) F =
      fun g => entryDeriv (X j) (fun A => cutOff (scaleMap s a.1 b.1 A)) g.1 := fun j =>
    derivFun_comp_val _ hf
  refine ⟨comp_val_mem_smoothFunctions hf, fun g => ⟨?_, fun j => ?_, fun i j => ?_⟩⟩
  · rw [abs_of_nonneg (show 0 ≤ cutOff (scaleMap s a.1 b.1 g.1) from
      Real.smoothTransition.nonneg _)]
    refine (Real.smoothTransition.le_one _).trans ?_
    nlinarith
  · rcases eq_or_ne (derivFun (X j) F g) 0 with h | h
    · rw [h, abs_zero]; exact h0
    have hA := hin g (support_derivFun_subset (X j) F h)
    rw [hd1]
    exact hbd _ 0 j (hC 0 j s hs a.1 b.1 g.1 ha' hb' hA).1
  · rcases eq_or_ne (derivFun (X i) (derivFun (X j) F) g) 0 with h | h
    · rw [h, abs_zero]; exact h0
    have hA := hin g (closure_minimal (support_derivFun_subset (X j) F) (isClosed_tsupport F)
      (support_derivFun_subset (X i) _ h))
    rw [hd1, derivFun_comp_val _ (contDiff_entryDeriv (X j) hf)]
    exact hbd _ i j (hC i j s hs a.1 b.1 g.1 ha' hb' hA).2

section Measure

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- **Bumps.** For each `w ∈ (0, 1]` there is a smooth bump of mass one within `w` of the identity;
the values and first two Lie derivatives of its two-sided translates by elements of a compact set
are `O(w⁻¹⁰)`. -/
theorem exists_sobolev_bump {K : Set G} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, 0 < w → w ≤ 1 → ∃ ρ : G → ℝ,
      Continuous ρ ∧ ρ ∈ smoothFunctions G ∧ tsupport ρ ⊆ nearOne w ∧ HasCompactSupport ρ ∧
      (∀ g, 0 ≤ ρ g) ∧ ∫ g, ρ g ∂μ = 1 ∧
      ∀ a ∈ K, ∀ b ∈ K, (fun g : G => ρ (a * g * b)) ∈ smoothFunctions G ∧
        ∀ g, |ρ (a * g * b)| ≤ C / w ^ 10 ∧
          (∀ i : Fin 6, |derivFun (![hMat, I • hMat, eMat, I • eMat, fMat, I • fMat] i)
              (fun g : G => ρ (a * g * b)) g| ≤ C / w ^ 10) ∧
          ∀ i j : Fin 6, |derivFun (![hMat, I • hMat, eMat, I • eMat, fMat, I • fMat] i)
              (derivFun (![hMat, I • hMat, eMat, I • eMat, fMat, I • fMat] j)
                (fun g : G => ρ (a * g * b))) g| ≤ C / w ^ 10 := by
  haveI := locallyCompactSpace_G
  haveI := secondCountableTopology_G
  obtain ⟨C', hC'0, hC'⟩ := exists_translate_cutOff_bound (hK.union (isCompact_singleton (x := (1 : G))))
  obtain ⟨c, hc, hvol⟩ := exists_pow_le_measure_nearOne μ
  refine ⟨C' / (c / 4 ^ 8), by positivity, fun w hw hw1 => ?_⟩
  set s := w⁻¹
  have hs : 1 ≤ s := (one_le_inv₀ hw).2 hw1
  set raw : G → ℝ := fun g => cutOff (s • (g.1 - 1))
  have hrawc : Continuous raw := contDiff_cutOff.continuous.comp (by fun_prop)
  have hsupp : tsupport raw ⊆ nearOne w := by
    refine closure_minimal (fun g hg => ?_) (isCompact_nearOne w).isClosed
    by_contra hgw
    refine hg (cutOff_eq_zero ?_)
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs), ← div_eq_inv_mul, one_lt_div hw]
    exact not_le.1 hgw
  have hcs : HasCompactSupport raw :=
    (isCompact_nearOne w).of_isClosed_subset (isClosed_tsupport _) hsupp
  set Z := ∫ g, raw g ∂μ
  have hZ : c / 4 ^ 8 * w ^ 8 ≤ Z := by
    have h1 : ∫ g, (nearOne (w / 4)).indicator (fun _ => (1 : ℝ)) g ∂μ ≤ Z := by
      refine integral_mono ?_ (hrawc.integrable_of_hasCompactSupport hcs) fun g => ?_
      · exact IntegrableOn.integrable_indicator
          (integrableOn_const (isCompact_nearOne _).measure_lt_top.ne)
          (isCompact_nearOne _).measurableSet
      · by_cases hg : g ∈ nearOne (w / 4)
        · rw [indicator_of_mem hg]
          refine (cutOff_eq_one ?_).ge
          rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs), ← div_eq_inv_mul,
            div_le_iff₀ hw]
          have hg' : ‖g.1 - 1‖ ≤ w / 4 := hg
          linarith
        · rw [indicator_of_notMem hg]
          exact Real.smoothTransition.nonneg _
    rw [integral_indicator (isCompact_nearOne _).measurableSet, setIntegral_const, smul_eq_mul,
      mul_one] at h1
    refine le_trans ?_ h1
    refine le_trans ?_ (hvol (w / 4) (by positivity) (by linarith))
    rw [div_pow]
    exact le_of_eq (by ring)
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hbase : ∀ x : ℝ, |x| ≤ C' * s ^ 2 → |Z⁻¹ * x| ≤ C' / (c / 4 ^ 8) / w ^ 10 := fun x hx => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hZ0)]
    calc Z⁻¹ * |x| ≤ (c / 4 ^ 8 * w ^ 8)⁻¹ * (C' * s ^ 2) :=
          mul_le_mul (inv_anti₀ (by positivity) hZ) hx (abs_nonneg _) (by positivity)
      _ = _ := by
          simp only [s]
          field_simp
  have hraw : ∀ a b g : G, raw (a * g * b) = cutOff (scaleMap s a.1 b.1 g.1) := fun a b g => by
    simp only [raw, scaleMap, SpecialLinearGroup.coe_mul]
  have h1 : (fun g => Z⁻¹ * raw g) ∈ smoothFunctions G := by
    have h := (smoothFunctions G).smul_mem Z⁻¹
      (hC' s hs 1 (Or.inr rfl) 1 (Or.inr rfl)).1
    simpa [raw, scaleMap, Pi.smul_def] using h
  refine ⟨fun g => Z⁻¹ * raw g, continuous_const.mul hrawc, h1,
    (closure_mono (Function.support_mul_subset_right _ _)).trans hsupp, hcs.mul_left,
    fun g => mul_nonneg (inv_nonneg.2 hZ0.le) (Real.smoothTransition.nonneg _),
    by rw [integral_const_mul, inv_mul_cancel₀ hZ0.ne'], fun a ha b hb => ?_⟩
  obtain ⟨hF, hbd⟩ := hC' s hs a (Or.inl ha) b (Or.inl hb)
  simp only [hraw]
  refine ⟨(smoothFunctions G).smul_mem Z⁻¹ hF, fun g => ⟨hbase _ (hbd g).1, fun i => ?_,
    fun i j => ?_⟩⟩
  · rw [derivFun_const_mul _ hF]
    exact hbase _ ((hbd g).2.1 i)
  · rw [derivFun_const_mul _ hF, derivFun_const_mul _ (derivFun_mem_smoothFunctions _ hF)]
    exact hbase _ ((hbd g).2.2 i j)

end Measure

end Hyperbolic.FrameFlow
