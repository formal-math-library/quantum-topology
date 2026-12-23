/-
Functions supported in a thin tube around a curve in the kernel of a one-form.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Tubes along curves in the kernel of a one-form

Let `a` be a locally Lipschitz one-form on a space with the basis `b` and `κ` a curve in its kernel
whose projection along `b 2` is straight.  A function supported in a thin tube around `κ` that grows
along the curve grows along the kernel, up to the end of the curve.

## Main results

* `FurtherProofs.TautFoliation.exists_tube`: the function.
-/

open Set Filter Metric Module
open scoped Topology NNReal ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

/-- A function supported in a thin tube around the curve `(t, 0, ζ t)`, for `t` between `- l` and
`1`. -/
def tube (ζ : ℝ → ℝ) (A k C τ l t u v : ℝ) : ℝ :=
  expNegInvGlue (t + l - A * Real.exp (-k * t) * (u ^ 2 + (v - ζ t) ^ 2)) *
    (Real.exp (C * t) * Real.smoothTransition ((1 - t) / τ))

/-- The function `tube` grows along the fields that point into the tube. -/
theorem tube_le {ζ : ℝ → ℝ} {A k C τ l t u v ζ' p q c d₁ d₂ : ℝ} (hζ : HasDerivAt ζ ζ' t)
    (hτ : 0 < τ) (ht : t < 1 - τ)
    (h₁ : HasDerivAt (fun s => tube ζ A k C τ l s u v) d₁ t)
    (h₂ : HasDerivAt (fun s => tube ζ A k C τ l t u s) d₂ v)
    (hp : 0 ≤ p + A * Real.exp (-k * t) *
      (k * (u ^ 2 + (v - ζ t) ^ 2) * p + 2 * (v - ζ t) * (p * ζ' + q)))
    (hc : 1 ≤ C * p - c) :
    tube ζ A k C τ l t u v ≤ p * d₁ - q * d₂ - tube ζ A k C τ l t u v * c := by
  have hχ : (fun s => Real.smoothTransition ((1 - s) / τ)) =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le ((one_le_div hτ).2 (by linarith))
  have hE (k : ℝ) : HasDerivAt (fun s => Real.exp (k * s)) (Real.exp (k * t) * k) t := by
    simpa using ((hasDerivAt_id t).const_mul k).exp
  set U := t + l - A * Real.exp (-k * t) * (u ^ 2 + (v - ζ t) ^ 2) with hU
  have hh : HasDerivAt expNegInvGlue (deriv expNegInvGlue U) U :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) U).hasDerivAt
  have hh0 : 0 ≤ deriv expNegInvGlue U := by
    rw [← derivWithin_univ]
    exact (expNegInvGlue.monotone.monotoneOn univ).derivWithin_nonneg
  have hU₁ : HasDerivAt (fun s => s + l - A * Real.exp (-k * s) * (u ^ 2 + (v - ζ s) ^ 2))
      (1 + A * Real.exp (-k * t) * (k * (u ^ 2 + (v - ζ t) ^ 2) + 2 * (v - ζ t) * ζ')) t := by
    refine HasDerivAt.congr_deriv (((hasDerivAt_id t).add_const l).sub (((hE (-k)).const_mul A).mul
      (((hζ.const_sub v).pow 2).const_add (u ^ 2)))) ?_
    push_cast
    ring
  have hU₂ : HasDerivAt (fun s => t + l - A * Real.exp (-k * t) * (u ^ 2 + (s - ζ t) ^ 2))
      (-(A * Real.exp (-k * t) * (2 * (v - ζ t)))) v := by
    refine HasDerivAt.congr_deriv ((((((hasDerivAt_id v).sub_const (ζ t)).pow 2).const_add
      (u ^ 2)).const_mul (A * Real.exp (-k * t))).const_sub (t + l)) ?_
    simp only [id]
    push_cast
    ring
  have h1 := h₁.unique (((hh.comp t hU₁).mul ((hE C).mul
    ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hχ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl))
  have h2 := h₂.unique ((hh.comp v hU₂).mul_const _)
  rw [h1, h2, tube, ← hU]
  simp only [Function.comp_apply, Pi.mul_apply, ← hU, hχ.self_of_nhds]
  generalize deriv expNegInvGlue U = d at *
  have h3 := expNegInvGlue.nonneg U
  generalize expNegInvGlue U = y at *
  have h4 := (Real.exp_pos (C * t)).le
  generalize Real.exp (C * t) = E at *
  generalize A * Real.exp (-k * t) = B at *
  nlinarith [mul_nonneg (mul_nonneg hh0 h4) hp, mul_nonneg (mul_nonneg h3 h4) (sub_nonneg.2 hc)]

/-- The tube lies between the times `- l` and `1`, near the curve. -/
theorem lt_of_tube_ne_zero {ζ : ℝ → ℝ} {A k C τ l t u v : ℝ} (hτ : 0 < τ)
    (h : tube ζ A k C τ l t u v ≠ 0) :
    A * Real.exp (-k * t) * (u ^ 2 + (v - ζ t) ^ 2) < t + l ∧ t < 1 := by
  rw [tube, mul_ne_zero_iff, mul_ne_zero_iff, Ne, expNegInvGlue.zero_iff_nonpos, Ne, Ne,
    Real.smoothTransition.zero_iff_nonpos, not_le, not_le, div_pos_iff_of_pos_right hτ] at h
  exact ⟨sub_pos.1 h.1, sub_pos.1 h.2.2⟩

/-- The field points into the tube. -/
theorem nonneg_of_abs_le {B k l m p u v w G : ℝ} (hB : 0 ≤ B) (hk : 0 ≤ k) (hm : 0 < m)
    (hp : m ≤ p) (h : 2 * |v * w| ≤ k * m * (u ^ 2 + v ^ 2) ∨
      |w| ≤ G ∧ B * (u ^ 2 + v ^ 2) ≤ l ∧ 4 * G ^ 2 * (B * l) ≤ m ^ 2) :
    0 ≤ p + B * (k * (u ^ 2 + v ^ 2) * p + 2 * v * w) := by
  have h1 : k * (u ^ 2 + v ^ 2) * m ≤ k * (u ^ 2 + v ^ 2) * p :=
    mul_le_mul_of_nonneg_left hp (by positivity)
  rcases h with h | ⟨hw, hl, hG⟩
  · have h2 := neg_abs_le (v * w)
    exact add_nonneg (hm.le.trans hp) (mul_nonneg hB (by linarith))
  · have h2 : w ^ 2 ≤ G ^ 2 := sq_le_sq' (abs_le.1 hw).1 (abs_le.1 hw).2
    have h3 : B * v ^ 2 ≤ l := by nlinarith [mul_nonneg hB (sq_nonneg u)]
    have h4 : (B * (2 * v * w)) ^ 2 ≤ m ^ 2 := calc
      (B * (2 * v * w)) ^ 2 = 4 * w ^ 2 * (B * (B * v ^ 2)) := by ring
      _ ≤ 4 * G ^ 2 * (B * l) := by gcongr
      _ ≤ m ^ 2 := hG
    have h5 := (abs_le_of_sq_le_sq' h4 hm.le).1
    have h6 : 0 ≤ B * (k * (u ^ 2 + v ^ 2) * p) := by
      have := hm.le.trans hp
      positivity
    rw [mul_add]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives along the vectors of a basis are the partial derivatives. -/
theorem hasDerivAt_coord (b : Basis (Fin 3) ℝ E) {z₀ z : E} {F : ℝ → ℝ → ℝ → ℝ} {f : E → ℝ}
    (hf : ∀ w, f w = F (b.repr (w - z₀) 0) (b.repr (w - z₀) 1) (b.repr (w - z₀) 2))
    (hd : DifferentiableAt ℝ f z) :
    HasDerivAt (fun s => F s (b.repr (z - z₀) 1) (b.repr (z - z₀) 2)) (fderiv ℝ f z (b 0))
        (b.repr (z - z₀) 0) ∧
      HasDerivAt (fun s => F (b.repr (z - z₀) 0) (b.repr (z - z₀) 1) s) (fderiv ℝ f z (b 2))
        (b.repr (z - z₀) 2) := by
  have hr (s : ℝ) (i j : Fin 3) :
      b.repr (z + s • b j - z₀) i = b.repr (z - z₀) i + s * if j = i then 1 else 0 := by
    rw [add_sub_right_comm, map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
  have hd (j : Fin 3) : HasDerivAt (fun s => f (z + s • b j)) (fderiv ℝ f z (b j))
      (b.repr (z - z₀) j - b.repr (z - z₀) j) := by
    rw [sub_self]
    exact hd.hasFDerivAt.hasLineDerivAt (b j)
  constructor
  · refine ((hd 0).comp_sub_const _ _).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [hf, hr]
    generalize b.repr (z - z₀) = g
    simp
  · refine ((hd 2).comp_sub_const _ _).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [hf, hr]
    generalize b.repr (z - z₀) = g
    simp

/-- The norm in coordinates. -/
theorem exists_norm_smul_add_smul_le (x : E) {y : E} (hy : y ≠ 0) :
    ∃ N > 0, ∀ u v : ℝ, ‖u • x + v • y‖ ^ 2 ≤ N ^ 2 * (u ^ 2 + v ^ 2) ∧
      |v| * ‖u • x + v • y‖ ≤ N * (u ^ 2 + v ^ 2) := by
  refine ⟨‖x‖ + ‖y‖, add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.2 hy), fun u v => ?_⟩
  have h : ‖u • x + v • y‖ ≤ |u| * ‖x‖ + |v| * ‖y‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (u • x) (v • y)
  rw [← sq_abs u, ← sq_abs v]
  have h1 := abs_nonneg u
  have h2 := abs_nonneg v
  have h3 := norm_nonneg x
  have h4 := norm_nonneg y
  generalize |u| = u at *
  generalize |v| = v at *
  constructor
  · refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    nlinarith [mul_nonneg h1 h4, mul_nonneg h2 h3, mul_nonneg h3 h4, sq_nonneg (u * ‖y‖),
      sq_nonneg (v * ‖x‖), mul_nonneg (mul_nonneg h3 h4) (sq_nonneg (u - v))]
  · refine (mul_le_mul_of_nonneg_left h h2).trans ?_
    nlinarith [mul_nonneg h3 (sq_nonneg (u - v)), mul_nonneg h3 (sq_nonneg u),
      mul_nonneg h3 (sq_nonneg v), mul_nonneg h4 (sq_nonneg u)]

/-- A tube around a curve in the kernel of a one-form. -/
theorem exists_tube {a : E → E →L[ℝ] ℝ} {O : Set E} (hO : IsOpen O) (ha : LocallyLipschitzOn O a)
    (b : Basis (Fin 3) ℝ E) {z₀ : E} {ζ ζ' : ℝ → ℝ} (hζ : ∀ t, HasDerivAt ζ (ζ' t) t)
    (hζ' : Continuous ζ')
    (hκ : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • b 0 + ζ t • b 2 ∈ O ∧
      0 < a (z₀ + t • b 0 + ζ t • b 2) (b 2) ∧
      a (z₀ + t • b 0 + ζ t • b 2) (b 0 + ζ' t • b 2) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ O ∧ (∀ z, 0 ≤ f z) ∧
      0 < f (z₀ + ζ 0 • b 2) ∧ ∀ z ∉ ball (z₀ + b 0 + ζ 1 • b 2) η, f z ≤
        a z (b 2) * fderiv ℝ f z (b 0) - a z (b 0) * fderiv ℝ f z (b 2) -
          f z * (fderiv ℝ a z (b 0) (b 2) - fderiv ℝ a z (b 2) (b 0)) := by
  have := b.finiteDimensional_of_finite
  have := FiniteDimensional.proper_real E
  have hζc : Continuous ζ := continuous_iff_continuousAt.2 fun t => (hζ t).continuousAt
  set κ : ℝ → E := fun t => z₀ + t • b 0 + ζ t • b 2 with hκdef
  have hκc : Continuous κ := by fun_prop
  have hκ1 : z₀ + b 0 + ζ 1 • b 2 = κ 1 := by rw [hκdef]; simp only [one_smul]
  have hκ0 : z₀ + ζ 0 • b 2 = κ 0 := by rw [hκdef]; simp only [zero_smul, add_zero]
  rw [hκ1, hκ0]
  -- a compact neighbourhood of the curve
  obtain ⟨r, hr, hrO⟩ := (isCompact_Icc.image hκc).exists_cthickening_subset_open
    ((ha.continuousOn.clm_apply continuousOn_const).isOpen_inter_preimage hO
      (isOpen_Ioi (a := (0 : ℝ)))) (image_subset_iff.2 fun t ht => ⟨(hκ t ht).1, (hκ t ht).2.1⟩)
  set D := cthickening r (κ '' Icc 0 1) with hDdef
  have hD : IsCompact D := (isCompact_Icc.image hκc).cthickening
  have haD := ha.mono (hrO.trans inter_subset_left)
  obtain ⟨K, hK⟩ := haD.exists_lipschitzOnWith_of_compact hD
  obtain ⟨m, hm, hmD⟩ := hD.exists_forall_le' (haD.continuousOn.clm_apply
    (continuousOn_const (c := b 2))) (a := 0) fun z hz => (hrO hz).2
  obtain ⟨G, hG⟩ := (hD.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (f := fun p => a p.1 (b 0 + ζ' p.2 • b 2))
    ((haD.continuousOn.comp continuousOn_fst fun p hp => hp.1).clm_apply (by fun_prop))
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t => b 0 + ζ' t • b 2) (by fun_prop)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 (by norm_num))
  -- the constants
  obtain ⟨N, hN, hNb⟩ := exists_norm_smul_add_smul_le (b 1) (b.ne_zero 2)
  set k := 2 * K * C₁ * N / m with hk
  have hk0 : 0 ≤ k := by positivity
  set ρ := min r η with hρ
  have hρ0 : 0 < ρ := lt_min hr hη
  set A := 8 * N ^ 2 * Real.exp k / ρ ^ 2 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨τ, hτ, hτκ⟩ := Metric.continuousAt_iff.1 (hκc.continuousAt (x := 1)) (η / 2) (half_pos hη)
  obtain ⟨l₀, hl₀, hlκ⟩ := Metric.continuousAt_iff.1 (hκc.continuousAt (x := 0)) (r / 2)
    (half_pos hr)
  obtain ⟨l, hl, hl0, hl1⟩ : ∃ l : ℝ, 4 * G ^ 2 * (A * Real.exp k) * l ≤ m ^ 2 ∧ 0 < l ∧
      l < min l₀ 1 := by
    have : Tendsto (fun l : ℝ => 4 * G ^ 2 * (A * Real.exp k) * l) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
    exact ((this.eventually (ge_mem_nhds (by positivity))).and
      (Ioo_mem_nhdsGT (lt_min hl₀ one_pos))).exists
  set C := (1 + 2 * K * ‖b 0‖ * ‖b 2‖) / m with hC
  have hL (i : Fin 3) : ContDiff ℝ 1 fun z => b.repr (z - z₀) i :=
    (b.coord i).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  let f : E → ℝ := fun z =>
    tube ζ A k C (τ / 2) l (b.repr (z - z₀) 0) (b.repr (z - z₀) 1) (b.repr (z - z₀) 2)
  have hζs : ContDiff ℝ 1 ζ := by
    refine contDiff_one_iff_deriv.2 ⟨fun t => (hζ t).differentiableAt, ?_⟩
    rwa [show deriv ζ = ζ' from funext fun t => (hζ t).deriv]
  have hf : ContDiff ℝ 1 f := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    refine ContDiff.mul ((expNegInvGlue.contDiff (n := 1)).comp ?_) (ContDiff.mul ?_
      ((Real.smoothTransition.contDiff (n := 1)).comp ?_)) <;> fun_prop
  have hf0 (z : E) : 0 ≤ f z := mul_nonneg (expNegInvGlue.nonneg _)
    (mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _))
  have hz (z : E) : z - κ (b.repr (z - z₀) 0) = b.repr (z - z₀) 1 • b 1 +
      (b.repr (z - z₀) 2 - ζ (b.repr (z - z₀) 0)) • b 2 := by
    have h := b.sum_repr (z - z₀)
    rw [Fin.sum_univ_three] at h
    simp only [κ]
    generalize b.repr (z - z₀) 0 = t at *
    generalize b.repr (z - z₀) 1 = u at *
    generalize b.repr (z - z₀) 2 = v at *
    linear_combination (norm := module) -h
  have hnear (z : E) (h : f z ≠ 0) : -l < b.repr (z - z₀) 0 ∧ b.repr (z - z₀) 0 < 1 ∧
      dist z (κ (b.repr (z - z₀) 0)) < ρ / 2 ∧ D ∈ 𝓝 z := by
    obtain ⟨h1, h2⟩ := lt_of_tube_ne_zero (half_pos hτ) h
    have h3 := (hNb (b.repr (z - z₀) 1) (b.repr (z - z₀) 2 - ζ (b.repr (z - z₀) 0))).1
    rw [← hz, ← dist_eq_norm] at h3
    have h4 : 0 ≤ b.repr (z - z₀) 1 ^ 2 + (b.repr (z - z₀) 2 - ζ (b.repr (z - z₀) 0)) ^ 2 := by
      positivity
    generalize b.repr (z - z₀) 1 ^ 2 + (b.repr (z - z₀) 2 - ζ (b.repr (z - z₀) 0)) ^ 2 = Q at *
    generalize b.repr (z - z₀) 0 = t at *
    have h5 : -l < t := by
      have : 0 ≤ A * Real.exp (-k * t) * Q := by positivity
      linarith
    have h6 : dist z (κ t) < ρ / 2 := by
      refine lt_of_pow_lt_pow_left₀ 2 (half_pos hρ0).le (h3.trans_lt ?_)
      have h7 : A * Real.exp (-k) * Q ≤ A * Real.exp (-k * t) * Q := by
        gcongr
        nlinarith
      have h8 : A * Real.exp (-k) = 8 * N ^ 2 / ρ ^ 2 := by
        rw [hA, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          mul_one]
      rw [h8, div_mul_eq_mul_div] at h7
      have h9 := (h7.trans_lt h1).trans (show t + l < 2 by linarith [min_le_right l₀ 1])
      rw [div_lt_iff₀ (by positivity)] at h9
      linarith
    refine ⟨h5, h2, h6, mem_of_superset (isOpen_thickening.mem_nhds (mem_thickening_iff.2 ?_))
      (thickening_subset_cthickening r _)⟩
    have h7 : ρ / 2 ≤ r / 2 := by linarith [min_le_left r η]
    by_cases h8 : 0 ≤ t
    · exact ⟨κ t, mem_image_of_mem κ ⟨h8, h2.le⟩, by linarith⟩
    · refine ⟨κ 0, mem_image_of_mem κ ⟨le_rfl, zero_le_one⟩, ?_⟩
      have h9 := hlκ (x := t) (by
        rw [Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [min_le_left l₀ 1])
      linarith [dist_triangle z (κ t) (κ 0)]
  have hfD (z : E) (h : z ∉ D) : f z = 0 := by
    by_contra h1
    exact h (mem_of_mem_nhds (hnear z h1).2.2.2)
  refine ⟨f, hf, HasCompactSupport.intro hD hfD, (closure_minimal (fun z h1 => ?_)
    isClosed_cthickening).trans (hrO.trans inter_subset_left), hf0, ?_, fun z hzη => ?_⟩
  · by_contra h2
    exact h1 (hfD z h2)
  · have h1 : κ 0 - z₀ = ζ 0 • b 2 := by rw [← hκ0, add_sub_cancel_left]
    have h2 (i : Fin 3) : b.repr (κ 0 - z₀) i = ζ 0 * if 2 = i then 1 else 0 := by
      rw [h1, map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    refine mul_pos (expNegInvGlue.pos_of_pos ?_) (mul_pos (Real.exp_pos _)
      (Real.smoothTransition.pos_of_pos ?_))
    · rw [h2, h2, h2]
      simpa using hl0
    · rw [h2]
      simpa using hτ
  · by_cases h0 : f z = 0
    · have h1 : fderiv ℝ f z = 0 := IsLocalMin.fderiv_eq_zero
        (Eventually.of_forall fun w => h0.trans_le (hf0 w))
      rw [h0, h1]
      simp
    obtain ⟨h1, h2, h3, h4⟩ := hnear z h0
    have h5 := hNb (b.repr (z - z₀) 1) (b.repr (z - z₀) 2 - ζ (b.repr (z - z₀) 0))
    rw [← hz, ← dist_eq_norm] at h5
    obtain ⟨hd₀, hd₂⟩ := hasDerivAt_coord b (z₀ := z₀) (fun w => rfl)
      (hf.differentiable (by simp) z)
    refine tube_le (hζ _) (half_pos hτ) ?_ hd₀ hd₂ ?_ ?_
    · by_contra h6
      have h7 := hτκ (x := b.repr (z - z₀) 0) (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith)
      refine hzη (mem_ball.2 ?_)
      linarith [dist_triangle z (κ (b.repr (z - z₀) 0)) (κ 1), min_le_right r η]
    · have hw (s : ℝ) : a z (b 2) * ζ' s + a z (b 0) = a z (b 0 + ζ' s • b 2) := by
        rw [map_add, map_smul, smul_eq_mul]
        ring
      have hzD := mem_of_mem_nhds h4
      rw [hw]
      refine nonneg_of_abs_le (l := l) (G := G) (by positivity) hk0 hm (hmD z hzD) ?_
      have h6 := (lt_of_tube_ne_zero (half_pos hτ) h0).1
      have ht : b.repr (z - z₀) 0 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [min_le_right l₀ 1], h2.le⟩
      by_cases h7 : 0 ≤ b.repr (z - z₀) 0
      · have h8 : κ (b.repr (z - z₀) 0) ∈ D :=
          self_subset_cthickening _ (mem_image_of_mem κ ⟨h7, h2.le⟩)
        have h9 : a (κ (b.repr (z - z₀) 0)) (b 0 + ζ' (b.repr (z - z₀) 0) • b 2) = 0 :=
          (hκ _ ⟨h7, h2.le⟩).2.2
        have h10 := (ContinuousLinearMap.le_opNorm (a z - a (κ (b.repr (z - z₀) 0)))
          (b 0 + ζ' (b.repr (z - z₀) 0) • b 2)).trans (mul_le_mul ((dist_eq_norm _ _).symm.trans_le
            (hK.dist_le_mul z hzD _ h8)) (hC₁ _ ht) (norm_nonneg _) (by positivity))
        rw [sub_apply, h9, sub_zero, Real.norm_eq_abs] at h10
        left
        rw [abs_mul, hk, div_mul_cancel₀ _ hm.ne']
        have h11 := mul_le_mul_of_nonneg_left h5.2 (show 0 ≤ K * C₁ by positivity)
        have h12 := mul_le_mul_of_nonneg_left h10 (abs_nonneg
          (b.repr (z - z₀) 2 - ζ (b.repr (z - z₀) 0)))
        linarith
      · right
        refine ⟨hG (z, _) ⟨hzD, ht⟩, by linarith, le_trans ?_ hl⟩
        rw [mul_assoc _ (A * Real.exp k)]
        gcongr
        nlinarith [ht.1]
    · have h6 := norm_fderiv_le_of_lipschitzOn ℝ h4 hK
      have h7 (v w : E) : |fderiv ℝ a z v w| ≤ K * ‖v‖ * ‖w‖ := by
        rw [← Real.norm_eq_abs]
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _))
        exact mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
      have h8 := (abs_le.1 (h7 (b 0) (b 2))).2
      have h9 := (abs_le.1 (h7 (b 2) (b 0))).1
      have h10 : C * m = 1 + 2 * K * ‖b 0‖ * ‖b 2‖ := div_mul_cancel₀ _ hm.ne'
      have h11 := mul_le_mul_of_nonneg_left (hmD z (mem_of_mem_nhds h4))
        (show 0 ≤ C by positivity)
      linarith

end FurtherProofs.TautFoliation
