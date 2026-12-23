/-
A line field near the hole of a surface which turns once.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Manifold.TorusCoefficients
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SimpleZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Radius
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic

/-!
# The collar of a hole

A surface with a hole has a field of complex lines in `ℂ²` which is the first axis near the hole and
the second axis far away.  On the collar between these parts it turns once around the hole.

## Main definition

* `FurtherProofs.InstantonKnot.HoledMetric.IsCollarLine`: these fields of lines.

## Main result

* `FurtherProofs.InstantonKnot.HoledMetric.exists_isCollarLine`: **the field of lines** exists.
-/

open scoped Manifold ContDiff ComplexConjugate Matrix
open Set Manifold Metric
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-! ### The lines on the cylinder -/

/-- The time on the collar. -/
private def collarTime (ε : ℝ) (p : ℝ × FlatTorus 1) : ℝ := -4 * (ε * p.1) - 9 / 2

/-- A unit vector on the cylinder: it is constant and on the second axis first, and it is on the
first axis and turns once around the circle later. -/
private def collarVector (ε : ℝ) (p : ℝ × FlatTorus 1) : Fin 2 → ℂ :=
  ![conj (FlatTorus.torusPhase (fun _ => 1) p.2) * neckLeft (collarTime ε p),
    neckRight (collarTime ε p)]

private theorem phase_mul_conj (q : FlatTorus 1) :
    FlatTorus.torusPhase (fun _ => 1) q * conj (FlatTorus.torusPhase (fun _ => 1) q) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, FlatTorus.norm_torusPhase]
  simp

private theorem sum_collarVector (ε : ℝ) (p : ℝ × FlatTorus 1) :
    ∑ a, collarVector ε p a * conj (collarVector ε p a) = 1 := by
  have h1 : (neckLeft (collarTime ε p) : ℂ) * neckLeft (collarTime ε p) +
      neckRight (collarTime ε p) * neckRight (collarTime ε p) = 1 := by
    exact_mod_cast neckLeft_mul_self_add (collarTime ε p)
  simp only [Fin.sum_univ_two, collarVector, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul,
    Complex.conj_ofReal, Complex.conj_conj]
  linear_combination h1 + neckLeft (collarTime ε p) * neckLeft (collarTime ε p) *
    phase_mul_conj p.2

/-- A section of the lines on the cylinder. -/
private theorem mulVec_collarVector (ε t y : ℝ) {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : ∀ a b, P a b = collarVector ε (t, FlatTorus.proj (.single 0 y)) a *
      conj (collarVector ε (t, FlatTorus.proj (.single 0 y)) b)) {α : ℝ}
    (hα : neckAngle (-4 * (ε * t) - 9 / 2) = α) :
    (P *ᵥ ![1, 1]) 0 = (Real.cos α * (Real.cos α + Real.sin α * Real.cos (2 * Real.pi * y)) : ℝ) -
        (Real.cos α * Real.sin α * Real.sin (2 * Real.pi * y) : ℝ) * Complex.I ∧
      (P *ᵥ ![1, 1]) 1 = (Real.sin α * (Real.sin α + Real.cos α * Real.cos (2 * Real.pi * y)) : ℝ) +
        (Real.sin α * Real.cos α * Real.sin (2 * Real.pi * y) : ℝ) * Complex.I := by
  have h1 : FlatTorus.torusPhase (fun _ => 1) (FlatTorus.proj (.single 0 y) : FlatTorus 1) =
      Real.cos (2 * Real.pi * y) + Real.sin (2 * Real.pi * y) * Complex.I := by
    rw [FlatTorus.torusPhase_proj, Fin.sum_univ_one, Complex.ofReal_cos, Complex.ofReal_sin,
      ← Complex.exp_mul_I]
    push_cast
    congr 1
    simp
    ring
  have h2 : (Real.cos (2 * Real.pi * y) : ℂ) ^ 2 + Real.sin (2 * Real.pi * y) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP, collarVector, h1, neckLeft, neckRight,
    collarTime, hα, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, map_mul, map_add, map_neg,
    Complex.conj_ofReal, Complex.conj_I]
  generalize Real.cos (2 * Real.pi * y) = c at h2 ⊢
  generalize Real.sin (2 * Real.pi * y) = s at h2 ⊢
  generalize Real.cos α = C
  push_cast
  constructor
  · linear_combination (C : ℂ) ^ 2 * h2 - (C : ℂ) ^ 2 * s ^ 2 * Complex.I_sq
  · ring

private theorem contMDiff_collarVector (ε : ℝ) (a : Fin 2) :
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p => collarVector ε p a := by
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ) ∞ (collarTime ε) :=
    (contDiff_const.mul (contDiff_const.mul contDiff_id) |>.sub contDiff_const).contMDiff.comp
      contMDiff_fst
  have h2 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (FlatTorus.torusPhase (d := 1) fun _ => 1) :=
    (FlatTorus.contMDiff_iff_contDiff_comp_proj _).2 (FlatTorus.contDiff_torusPhase _)
  fin_cases a
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      ((Complex.conjCLE.contDiff.contMDiff.comp (h2.comp contMDiff_snd)).prodMk_space
        ((Complex.ofRealCLM.contDiff.comp contDiff_neckLeft).contMDiff.comp h1))
  · exact (Complex.ofRealCLM.contDiff.comp contDiff_neckRight).contMDiff.comp h1

private theorem collarVector_of_ge {ε : ℝ} {p : ℝ × FlatTorus 1} (hp : -1 ≤ ε * p.1) :
    collarVector ε p = ![conj (FlatTorus.torusPhase (fun _ => 1) p.2), 0] := by
  have h1 : collarTime ε p ≤ -1 / 2 := by
    rw [collarTime]
    linarith
  simp [collarVector, neckLeft_eq_one h1, neckRight_eq_zero h1]

private theorem collarVector_of_le {ε : ℝ} {p : ℝ × FlatTorus 1} (hp : ε * p.1 ≤ -3 / 2) :
    collarVector ε p = ![0, 1] := by
  have h1 : 1 / 2 ≤ collarTime ε p := by
    rw [collarTime]
    linarith
  simp [collarVector, neckLeft_eq_zero h1, neckRight_eq_one h1]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {m : ℕ}
  {c : BoundaryCoordinates X m} {i : Fin m} {r ε : ℝ}

namespace HoledMetric

variable (S : HoledMetric c i r ε)

/-- The part of the cylinder from a time on is a part of a disc about the hole. -/
theorem image_map_eq (hε : ε * ε = 1) (hr : 0 < r) {s : ℝ} (hs : -2 < s) :
    S.map '' {p | s ≤ ε * p.1} =
      Subtype.val ⁻¹' ((c.coord i).symm '' closedBall 0 (Real.exp (r * holeRadius s))) := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨⟨t, y⟩, ht, rfl⟩
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective y
    refine ⟨_, ?_, (S.apply_eq t y (hs.trans_le ht)).symm⟩
    have h1 : ((r : ℂ) * holeRadius (ε * t) - ε * (2 * Real.pi * y 0) * Complex.I).re =
        r * holeRadius (ε * t) := by simp
    rw [mem_closedBall_zero_iff, Complex.norm_exp, h1, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (strictAnti_holeRadius.antitone ht) hr.le
  · obtain ⟨w, hw, hx⟩ := hx
    have h1 : 1 < ‖w‖ := by
      by_contra! h1
      exact x.2 ⟨w, mem_closedBall_zero_iff.2 h1, hx⟩
    obtain ⟨t, ht⟩ := exists_holeRadius_eq (div_pos (Real.log_pos h1) hr)
    rw [eq_div_iff hr.ne'] at ht
    have h2 : s ≤ t := by
      refine strictAnti_holeRadius.le_iff_ge.1 (le_of_mul_le_mul_right ?_ hr)
      rw [ht, Real.log_le_iff_le_exp (zero_lt_one.trans h1), mul_comm]
      exact mem_closedBall_zero_iff.1 hw
    have h3 : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
    have h4 : s ≤ ε * (ε * t) := h2.trans_eq h3.symm
    refine ⟨(ε * t, FlatTorus.proj (.single 0 (-(ε * w.arg) / (2 * Real.pi)))), h4,
      Subtype.ext ((S.apply_eq _ _ (hs.trans_le h4)).trans (Eq.trans ?_ hx))⟩
    have h5 : (ε : ℂ) * ε = 1 := by exact_mod_cast hε
    have h6 : (r : ℂ) * holeRadius t = Complex.log w - w.arg * Complex.I := by
      rw [Complex.log, ← ht]
      push_cast
      ring
    have h7 : (r : ℂ) * holeRadius t - ε * (2 * Real.pi * (-(ε * w.arg) / (2 * Real.pi) : ℝ)) *
        Complex.I = Complex.log w := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [h6]
      push_cast
      field_simp
      linear_combination w.arg * Complex.I * h5
    simp only [h3, PiLp.single_apply, if_true]
    rw [h7, Complex.exp_log (norm_pos_iff.1 (zero_lt_one.trans h1))]

/-- The derivatives along curves are values of the derivative. -/
private theorem exists_mfderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℂ} {c : ℝ → M} {s : ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f (c s))
    (hc : MDifferentiableAt 𝓘(ℝ) I c s) {w : ℂ} (hw : HasDerivAt (fun t => f (c t)) w s) :
    ∃ v : E, (mfderiv I 𝓘(ℝ, ℂ) f (c s) : E →L[ℝ] ℂ) v = w := by
  let A : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) f (c s)
  let B : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I c s
  have h : HasFDerivAt (fun t => f (c t)) (A.comp B) s :=
    (hf.hasMFDerivAt.comp s hc.hasMFDerivAt).hasFDerivAt
  exact ⟨B 1, h.hasDerivAt.unique hw⟩

/-- The lines have a section with one simple zero on the collar. -/
private theorem exists_isSimpleZero (hε : ε * ε = 1)
    {h : holedSurface c i → Matrix (Fin 2) (Fin 2) ℂ} (hh : IsLineField 𝓘(ℝ, ℂ) h)
    (h1 : ∀ p, -2 < ε * p.1 → ∀ a b, h (S.map p) a b =
      collarVector ε p a * conj (collarVector ε p b))
    (h2 : ∀ x ∉ S.map.target, h x = .single 1 1 1) :
    ∃ t, -2 < ε * t ∧ IsSimpleZero 𝓘(ℝ, ℂ) h (fun x => h x *ᵥ ![1, 1])
      (S.map (t, FlatTorus.proj (.single 0 (1 / 2)))) := by
  have h3 (t : ℝ) : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
  have h4 {t : ℝ} (ht : -2 < t) (y : ℝ) {α : ℝ} (hα : neckAngle (-4 * t - 9 / 2) = α) :=
    mulVec_collarVector ε (ε * t) y (α := α)
      (h1 (ε * t, FlatTorus.proj (.single 0 y)) (by simpa [h3] using ht)) (by rw [h3, hα])
  have h5 : neckAngle (-4 * (-9 / 8) - 9 / 2) = Real.pi / 4 := by
    rw [neckAngle, show -4 * (-9 / 8) - 9 / 2 + 1 / 2 = (1 / 2 : ℝ) by norm_num,
      Real.smoothTransition_half]
    ring
  have hs (a : Fin 2) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => (h x *ᵥ ![1, 1]) a := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    exact (hh.contMDiff a 0).add (hh.contMDiff a 1)
  refine ⟨ε * (-9 / 8), by rw [h3]; norm_num, hs, fun x => ?_, fun x => ⟨fun h0 => ?_, ?_⟩, 1, ?_,
    ?_⟩
  · obtain ⟨v, hv⟩ := hh.exists_projectsOnto x
    rw [Matrix.mulVec_mulVec, hv.mul_self]
  · by_cases hx : x ∈ S.map.target
    · obtain ⟨t, y, ht, rfl⟩ : ∃ t y, -2 < t ∧ S.map (ε * t, FlatTorus.proj (.single 0 y)) = x := by
        obtain ⟨y, hy⟩ := FlatTorus.proj_surjective (S.map.symm x).2
        refine ⟨ε * (S.map.symm x).1, y 0, (S.mem_source _).1 (S.map.map_target hx), ?_⟩
        have h6 : (EuclideanSpace.single 0 (y 0) : EuclideanSpace ℝ (Fin 1)) = y := by
          ext i
          simp [Subsingleton.elim i 0]
        rw [h3, h6, hy]
        exact S.map.right_inv hx
      obtain ⟨α, hα⟩ : ∃ α, neckAngle (-4 * t - 9 / 2) = α := ⟨_, rfl⟩
      obtain ⟨h6, h7⟩ := h4 ht y hα
      have h8 := congrArg Complex.re (h6.symm.trans (congrFun h0 0))
      have h9 := congrArg Complex.re (h7.symm.trans (congrFun h0 1))
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.I_re, mul_zero, sub_zero, add_zero, Pi.zero_apply, Complex.zero_re] at h8 h9
      have h10 := Real.smoothTransition.nonneg (-4 * t - 9 / 2 + 1 / 2)
      have h11 := Real.smoothTransition.le_one (-4 * t - 9 / 2 + 1 / 2)
      have h12 : 0 ≤ α ∧ α ≤ Real.pi / 2 := by
        rw [← hα, neckAngle]
        constructor <;> nlinarith [Real.pi_pos]
      have h13 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h12.2⟩
      have h14 := Real.sin_nonneg_of_nonneg_of_le_pi h12.1 (by linarith)
      have h15 := Real.cos_sq_add_sin_sq α
      have h16 : Real.cos α = Real.sin α := by nlinarith
      have h17 : Real.cos (2 * Real.pi * y) = -1 := by
        rw [h16] at h8 h15
        nlinarith
      have h18 := Real.injOn_cos ⟨h12.1, by linarith⟩ ⟨by linarith, by linarith⟩
        (h16.trans (Real.cos_pi_div_two_sub α).symm)
      have h19 : Real.smoothTransition (-4 * t - 9 / 2 + 1 / 2) = 1 / 2 := by
        refine mul_left_cancel₀ Real.pi_ne_zero ?_
        rw [neckAngle] at hα
        linarith
      obtain rfl : t = -9 / 8 := by linarith [Real.smoothTransition_eq_half_iff.1 h19]
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (2 * Real.pi * y - Real.pi)).1
        (by rw [Real.cos_sub_pi, h17, neg_neg])
      have h20 : (n : ℝ) = y - 1 / 2 := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
      refine congrArg (fun q => S.map (ε * (-9 / 8), q)) (FlatTorus.proj_eq_proj_iff.2 fun i =>
        ⟨-n, ?_⟩)
      rw [Subsingleton.elim i 0]
      simp [h20]
    · have h6 := congrFun h0 1
      rw [h2 x hx] at h6
      simp [Matrix.mulVec, dotProduct] at h6
  · rintro rfl
    obtain ⟨h6, h7⟩ := h4 (by norm_num) (1 / 2) h5
    have h8 : Real.cos (2 * Real.pi * (1 / 2)) = -1 ∧ Real.sin (2 * Real.pi * (1 / 2)) = 0 := by
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
      simp
    funext a
    fin_cases a
    · refine h6.trans ?_
      rw [h8.1, h8.2]
      simp
    · refine h7.trans ?_
      rw [h8.1, h8.2]
      simp
  · have h6 (q : FlatTorus 1) : collarVector ε (ε * (-9 / 8), q) 1 = Real.sin (Real.pi / 4) := by
      show ((neckRight (-4 * (ε * (ε * (-9 / 8))) - 9 / 2) : ℝ) : ℂ) = _
      rw [h3, neckRight, h5]
    rw [h1 _ (by rw [h3]; norm_num), h6, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.sin_pi_div_four]
    exact_mod_cast (by positivity : 0 < √2 / 2 * (√2 / 2)).ne'
  · let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x => (h x *ᵥ ![1, 1]) 1)
      (S.map (ε * (-9 / 8), FlatTorus.proj (.single 0 (1 / 2))))
    have key {c : ℝ → ℝ × FlatTorus 1} (hc : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod (𝓡 1)) ∞ c) {s : ℝ}
        (hs' : c s = (ε * (-9 / 8), FlatTorus.proj (.single 0 (1 / 2)))) {w : ℂ}
        (hw : HasDerivAt (fun s => (h (S.map (c s)) *ᵥ ![1, 1]) 1) w s) : ∃ v, A v = w := by
      have h6 : c s ∈ S.map.source := (S.mem_source _).2 (by rw [hs', h3]; norm_num)
      have h7 := exists_mfderiv_eq ((hs 1).mdifferentiable (by simp) _)
        (((S.isIdentification.contMDiffOn.contMDiffAt
          (S.map.open_source.mem_nhds h6)).comp s (hc s)).mdifferentiableAt (by simp)) hw
      rwa [Function.comp_apply, hs'] at h7
    have h6 : HasDerivAt (fun t => neckAngle (-4 * t - 9 / 2)) (-4 * Real.pi) (-9 / 8) := by
      have h6 : HasDerivAt (fun t : ℝ => -4 * t - 9 / 2 + 1 / 2) (-4) (-9 / 8) :=
        ((((hasDerivAt_id _).const_mul (-4)).sub_const _).add_const _).congr_deriv (mul_one _)
      have h7 : HasDerivAt Real.smoothTransition 2 (-4 * (-9 / 8) - 9 / 2 + 1 / 2) := by
        convert Real.smoothTransition_hasDerivAt_half using 1
        norm_num
      exact ((h7.comp (-9 / 8 : ℝ) h6).const_mul (Real.pi / 2)).congr_deriv (by ring)
    have h7 : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by simp
    have h8 : Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
      rw [Real.cos_pi_div_four]
      nlinarith [Real.mul_self_sqrt zero_le_two]
    obtain ⟨v, hv⟩ := key (c := fun t => (ε * t, FlatTorus.proj (.single 0 (1 / 2))))
      ((contDiff_const.mul contDiff_id).contMDiff.prodMk contMDiff_const) rfl
      (w := (-4 * Real.pi : ℝ)) (by
        refine HasDerivAt.congr_of_eventuallyEq
          ((h6.sin.fun_mul (h6.sin.fun_sub h6.cos)).ofReal_comp.congr_deriv ?_) ?_
        · rw [h5, h7]
          refine congrArg Complex.ofReal ?_
          linear_combination -8 * Real.pi * h8
        · filter_upwards [lt_mem_nhds (by norm_num : (-2 : ℝ) < -9 / 8)] with t ht
          refine (h4 ht (1 / 2) rfl).2.trans ?_
          rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi]
          simp [sub_eq_add_neg])
    obtain ⟨v', hv'⟩ := key (c := fun y => (ε * (-9 / 8), FlatTorus.proj (.single 0 y)))
      (contMDiff_const.prodMk ((FlatTorus.contMDiff_proj ∞).comp (ContDiff.contMDiff
        (contDiff_euclidean.2 fun i => by
          rw [Subsingleton.elim i 0]
          simp only [PiLp.single_apply, if_true]
          fun_prop)))) rfl (w := (-Real.pi : ℝ) * Complex.I) (by
        have h9 : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) (1 / 2) :=
          ((hasDerivAt_id _).const_mul _).congr_deriv (mul_one _)
        have h10 := ((h9.cos.const_add 1).div_const 2).ofReal_comp.add
          ((h9.sin.div_const 2).ofReal_comp.mul_const Complex.I)
        rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi] at h10
        refine (h10.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
        · push_cast
          ring
        · refine (h4 (by norm_num) y h5).2.trans ?_
          rw [h7]
          refine congrArg₂ (fun a b : ℝ => (a : ℂ) + b * Complex.I) ?_ ?_
          · linear_combination (1 + Real.cos (2 * Real.pi * y)) * h8
          · linear_combination Real.sin (2 * Real.pi * y) * h8)
    refine fun w : ℂ => ⟨((-(w.re / (4 * Real.pi))) • v - (w.im / Real.pi) • v' : ℂ),
      (map_sub A _ _).trans ?_⟩
    rw [map_smul, map_smul, hv, hv']
    apply Complex.ext <;> simp

/-- The field of lines `h` is the first axis near the hole and the second axis far away.  A unit
vector on these lines turns once around the hole, so a section of them has one simple zero. -/
structure IsCollarLine (h : holedSurface c i → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  isLineField : IsLineField 𝓘(ℝ, ℂ) h
  apply_map (p : ℝ × FlatTorus 1) : -1 ≤ ε * p.1 → h (S.map p) = .single 0 0 1
  apply_of_notMem (x : holedSurface c i) : x ∉ S.map.target → h x = .single 1 1 1
  exists_projectsOnto (t : ℝ) : -2 < ε * t → ∃ α ∈ Icc 0 (Real.pi / 2), ∀ y,
    ProjectsOnto (h (S.map (t, FlatTorus.proj y)))
      ![Real.cos α, Complex.exp (2 * Real.pi * y 0 * Complex.I) * Real.sin α]
  exists_vector : ∃ v : holedSurface c i → Fin 2 → ℂ,
    (∀ a, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x a) ∧ (∀ x, ProjectsOnto (h x) (v x)) ∧
      ∀ p, -1 ≤ ε * p.1 → v (S.map p) = ![conj (FlatTorus.torusPhase (fun _ => 1) p.2), 0]
  exists_isSimpleZero : ∃ t, -2 < ε * t ∧ IsSimpleZero 𝓘(ℝ, ℂ) h (fun x => h x *ᵥ ![1, 1])
    (S.map (t, FlatTorus.proj (.single 0 (1 / 2))))

/-- **The field of lines exists.** -/
theorem exists_isCollarLine (hε : ε * ε = 1) (hr : 0 < r)
    (hc : closedBall 0 (Real.exp (3 * r)) ⊆ (c.coord i).target) : ∃ h, S.IsCollarLine h := by
  classical
  let v (x : holedSurface c i) : Fin 2 → ℂ :=
    if x ∈ S.map.target then collarVector ε (S.map.symm x) else ![0, 1]
  have h1 {p : ℝ × FlatTorus 1} (hp : -2 < ε * p.1) : v (S.map p) = collarVector ε p := by
    have h2 := (S.mem_source p).2 hp
    exact (if_pos (S.map.map_source h2)).trans (congrArg _ (S.map.left_inv h2))
  have h2 {x : holedSurface c i} (hx : x ∉ S.map '' {p | -3 / 2 ≤ ε * p.1}) : v x = ![0, 1] := by
    by_cases h2 : x ∈ S.map.target
    · refine (if_pos h2).trans (collarVector_of_le ?_)
      by_contra! h3
      exact hx ⟨_, h3.le, S.map.right_inv h2⟩
    · exact if_neg h2
  have h3 : IsClosed (S.map '' {p | -3 / 2 ≤ ε * p.1}) := by
    have h4 : holeRadius (-3 / 2) ≤ 3 := by
      have h4 : √((1 + -3 / 2 : ℝ) ^ 2 + 1) ≤ 2 := Real.sqrt_le_iff.2 (by norm_num)
      rw [holeRadius]
      linarith
    rw [S.image_map_eq hε hr (by norm_num)]
    refine ((isCompact_closedBall _ _).image_of_continuousOn ((c.coord i).continuousOn_symm.mono
      ((closedBall_subset_closedBall (Real.exp_le_exp.2 ?_)).trans hc))).isClosed.preimage
        continuous_subtype_val
    nlinarith
  have h4 (a : Fin 2) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x a := fun x => by
    by_cases hx : x ∈ S.map.target
    · refine ((contMDiff_collarVector ε a).contMDiffAt.comp x
        (S.isIdentification.contMDiffOn_symm.contMDiffAt
          (S.map.open_target.mem_nhds hx))).congr_of_eventuallyEq ?_
      filter_upwards [S.map.open_target.mem_nhds hx] with y hy
      exact congrFun (if_pos hy) a
    · have h4 : x ∉ S.map '' {p | -3 / 2 ≤ ε * p.1} := by
        rintro ⟨p, hp, rfl⟩
        exact hx (S.map.map_source ((S.mem_source p).2 (lt_of_lt_of_le (by norm_num) hp)))
      refine (contMDiffAt_const (c := ![(0 : ℂ), 1] a)).congr_of_eventuallyEq ?_
      filter_upwards [h3.isOpen_compl.mem_nhds h4] with y hy
      rw [h2 hy]
  have h5 (x : holedSurface c i) : ProjectsOnto (.of fun a b => v x a * conj (v x b)) (v x) := by
    refine ⟨?_, fun _ _ => rfl⟩
    by_cases hx : x ∈ S.map.target
    · rw [show v x = _ from if_pos hx, sum_collarVector]
    · rw [show v x = _ from if_neg hx]
      simp
  have h6 (p : ℝ × FlatTorus 1) (hp : -1 ≤ ε * p.1) :
      v (S.map p) = ![conj (FlatTorus.torusPhase (fun _ => 1) p.2), 0] :=
    (h1 (by linarith)).trans (collarVector_of_ge hp)
  have h7 : IsLineField 𝓘(ℝ, ℂ) fun x => .of fun a b => v x a * conj (v x b) :=
    ⟨fun a b => (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp ((h4 a).prodMk_space
      (Complex.conjCLE.contDiff.contMDiff.comp (h4 b))), fun x => ⟨v x, h5 x⟩⟩
  have h8 (x : holedSurface c i) (hx : x ∉ S.map.target) :
      (.of fun a b => v x a * conj (v x b)) = Matrix.single 1 1 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [show v x = ![0, 1] from if_neg hx]
  have h9 := S.exists_isSimpleZero hε h7 (fun p hp a b => by rw [Matrix.of_apply, h1 hp]) h8
  refine ⟨_, h7, fun p hp => ?_, h8, fun t ht => ?_, ⟨v, h4, h5, h6⟩, h9⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [h6 p hp, phase_mul_conj, mul_comm (conj _)]
  · refine ⟨neckAngle (-4 * (ε * t) - 9 / 2), ⟨?_, ?_⟩, fun y => ?_⟩
    · exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
    · exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)
    · let q : FlatTorus 1 := FlatTorus.proj y
      have h7 : FlatTorus.torusPhase (fun _ => 1) q =
          Complex.exp (2 * Real.pi * y 0 * Complex.I) := by
        rw [FlatTorus.torusPhase_proj, Fin.sum_univ_one, Int.cast_one, one_mul, mul_right_comm]
      have h8 := (h5 (S.map (t, q))).circle_mul
        ⟨FlatTorus.torusPhase (fun _ => 1) q,
          mem_sphere_zero_iff_norm.2 (FlatTorus.norm_torusPhase _ _)⟩
      rw [← h7]
      convert h8 using 1
      funext a
      rw [h1 ht]
      fin_cases a
      · simp [collarVector, ← mul_assoc, phase_mul_conj, neckLeft, collarTime]
      · simp [collarVector, neckRight, collarTime]

end HoledMetric

end FurtherProofs.InstantonKnot
