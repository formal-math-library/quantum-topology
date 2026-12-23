/-
The orbits of the linear flow near the disc of the sweep of a bend.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.BendOval
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBox
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The window of the disc

In a window of the coordinates of the disc, thin across it, the depth is a function of the share,
and the share rises along the linear flow wherever it is at most minus one half. So every orbit
through the side of a thin box meets the top exactly once, and below the crossing it stays in the
window.

## Main definitions

* `HandleCalculus.PieceSplitting.discFirst`: the first coordinate of the slice in the coordinates.
* `HandleCalculus.PieceSplitting.discWindow a`: the window, of the thickness `a`.
* `HandleCalculus.PieceSplitting.discInv`: the inverse of the coordinates.

## Main results

* `HandleCalculus.PieceSplitting.discInv_spec`: the inverse on the window.
* `HandleCalculus.PieceSplitting.exists_hasDerivAt_share`: the share rises along the flow.
* `HandleCalculus.PieceSplitting.share_pos_of_lt`, `eq_of_share_eq`: one crossing.
* `HandleCalculus.PieceSplitting.exists_share_eq`: the crossing.
-/

open Set Function Filter Metric
open scoped ContDiff Topology Manifold

noncomputable section

namespace HandleCalculus.PieceSplitting

open Canon Canon.BirthModel Canon.FlowHandle

/-- The first coordinate of the slice, read in the coordinates of the disc. -/
def discFirst (r : ℂ × ℂ) : ℝ := √(3 / 2) * r.1.re + 3 / 4 * (√(8 / 3) * r.2.re)

/-- The window about the disc, of the thickness `a`. -/
def discWindow (a : ℝ) : Set (ℂ × ℂ) :=
  {r | ‖r.2‖ < a ∧ |√(3 / 2) * r.1.re| < 51 / 10 ∧ |r.1.im| < 61 / 10 ∧
    discShare r ∈ Ioo (-6 / 5 : ℝ) 1}

/-- The inverse of the coordinates of the disc. -/
def discInv : ℂ × ℂ → Space × ℝ := invFunOn discCoord discDomain

private theorem sqrt_bounds : 1 ≤ √(3 / 2 : ℝ) ∧ √(3 / 2 : ℝ) ≤ 5 / 4 ∧ 1 ≤ √(8 / 3 : ℝ) ∧
    √(8 / 3 : ℝ) ≤ 5 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Real.one_le_sqrt.2 (by norm_num)
  · exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  · exact Real.one_le_sqrt.2 (by norm_num)
  · exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)

/-- In thin sets the lift is small. -/
theorem abs_lift_le {r : ℂ × ℂ} {a : ℝ} (h : ‖r.2‖ ≤ a) : |√(8 / 3) * r.2.re| ≤ 2 * a := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have := (Complex.abs_re_le_norm r.2).trans h
  nlinarith [sqrt_bounds.2.2.2, abs_nonneg r.2.re, Real.sqrt_nonneg (8 / 3 : ℝ)]

/-- The share by the first coordinate. -/
theorem discShare_eq (r : ℂ × ℂ) :
    discShare r = √(8 / 3) * r.2.re - discShift (discFirst r) r.1.im := rfl

/-- The window is open. -/
theorem isOpen_discWindow {a : ℝ} (ha : a ≤ 1 / 1000) : IsOpen (discWindow a) := by
  set O : Set (ℂ × ℂ) :=
    {r | ‖r.2‖ < a ∧ |√(3 / 2) * r.1.re| < 51 / 10 ∧ |r.1.im| < 61 / 10}
  have hO : IsOpen O :=
    (isOpen_lt (f := fun r : ℂ × ℂ => ‖r.2‖) (by fun_prop) continuous_const).inter
      ((isOpen_lt (f := fun r : ℂ × ℂ => |√(3 / 2) * r.1.re|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun r : ℂ × ℂ => |r.1.im|) (by fun_prop) continuous_const))
  have hc : ContinuousOn discShare O := by
    intro r hr
    have hd : 6 + discFirst r ≠ 0 := by
      have h1 := abs_le.1 (abs_lift_le hr.1.le)
      have h2 := abs_lt.1 hr.2.1
      simp only [discFirst]
      linarith
    unfold discShare discShift
    unfold discFirst at hd
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hd))
  have e : discWindow a = O ∩ discShare ⁻¹' Ioo (-6 / 5 : ℝ) 1 := by
    ext r; simp [discWindow, O, and_assoc]
  rw [e]
  exact hc.isOpen_inter_preimage hO isOpen_Ioo

/-- The bounds of the window. -/
theorem bounds_of_window {r : ℂ × ℂ} {a : ℝ} (ha : a ≤ 1 / 1000) (h2 : ‖r.2‖ ≤ a)
    (hx : |√(3 / 2) * r.1.re| ≤ 51 / 10) :
    |√(8 / 3) * r.2.re| ≤ 1 / 500 ∧ |discFirst r| ≤ 52 / 10 ∧
      |discFirst r - √(3 / 2) * r.1.re| ≤ 1 / 500 := by
  have h1 := abs_lift_le h2
  have hu : |√(8 / 3) * r.2.re| ≤ 1 / 500 := by linarith
  rw [abs_le] at hu hx
  refine ⟨abs_le.2 hu, abs_le.2 ?_, abs_le.2 ?_⟩ <;> simp only [discFirst] <;>
    constructor <;> linarith

/-- **The inverse on the window.** -/
theorem discInv_spec {r : ℂ × ℂ} {a : ℝ} (ha : a ≤ 1 / 1000) (hr : r ∈ discWindow a) :
    discInv r ∈ discDomain ∧ discCoord (discInv r) = r ∧
      (discInv r).1 0 = discFirst r ∧ -1 / 4 < (discInv r).2 ∧
      (discInv r).1 1 = r.2.im ∧ |(discInv r).1 2| ≤ 25 ∧
      ((discInv r).2 = 0 ↔ discShare r = -1) ∧ (0 < (discInv r).2 ↔ -1 < discShare r) := by
  obtain ⟨h2, hx, hy, hs⟩ := hr
  obtain ⟨-, hX, -⟩ := bounds_of_window ha h2.le hx.le
  rw [abs_le] at hX
  -- the depth
  have hanti : StrictAntiOn sweepWeight (Iio 1) :=
    strictAntiOn_of_deriv_neg (convex_Iio 1) contDiff_sweepWeight.continuous.continuousOn
      fun x hx => by rw [interior_Iio] at hx; exact deriv_sweepWeight_neg hx
  have hq : (11 / 10 : ℝ) < sweepWeight (-1 / 4) := by
    rw [sweepWeight, expNegInvGlue, expNegInvGlue, if_neg (by norm_num), if_neg (by norm_num),
      ← Real.exp_sub]
    have := Real.add_one_le_exp (-(1 - -1 / 4 : ℝ)⁻¹ - -(1 : ℝ)⁻¹)
    norm_num at this ⊢
    linarith
  obtain ⟨z, hz, hwz⟩ := intermediate_value_Ioo' (show (-1 / 4 : ℝ) ≤ 1 by norm_num)
    contDiff_sweepWeight.continuous.continuousOn
    (show (1 - discShare r) / 2 ∈ Ioo (sweepWeight 1) (sweepWeight (-1 / 4)) by
      rw [sweepWeight_of_one_le le_rfl]
      constructor <;> linarith [hs.1, hs.2])
  have hX0 : 0 < (6 - discFirst r) / (6 + discFirst r) :=
    div_pos (by linarith) (by linarith)
  set q : Space × ℝ :=
    (!₂[discFirst r, r.2.im, r.1.im * √((6 - discFirst r) / (6 + discFirst r))], z) with hqdef
  have hside : discSide q.1 = r.1.im := by
    have e : √((6 - discFirst r) / (6 + discFirst r)) *
        √((6 + discFirst r) / (6 - discFirst r)) = 1 := by
      rw [← Real.sqrt_mul hX0.le, div_mul_div_comm, mul_comm (6 + discFirst r), div_self,
        Real.sqrt_one]
      exact mul_ne_zero (by linarith) (by linarith)
    simp [discSide, q, mul_assoc, e]
  have hlift : discLift q = √(8 / 3) * r.2.re := by
    rw [discLift, hside]
    simp only [q, Matrix.cons_val_zero, hwz]
    rw [discShare_eq]
    ring
  have hcq : discCoord q = r := by
    have e1 : √(2 / 3 : ℝ) * √(3 / 2) = 1 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have e2 : √(3 / 8 : ℝ) * √(8 / 3) = 1 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    refine Prod.ext (Complex.ext ?_ hside) (Complex.ext ?_ (by simp [discCoord, q]))
    · simp only [discCoord, hlift]
      simp [q, discFirst, ← mul_assoc]
    · simp only [discCoord, hlift]
      rw [← mul_assoc, e2, one_mul]
  have h2' : |r.1.im * √((6 - discFirst r) / (6 + discFirst r))| ≤ 25 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have : √((6 - discFirst r) / (6 + discFirst r)) ≤ 4 := by
      refine (Real.sqrt_le_left (by norm_num)).2 ?_
      rw [div_le_iff₀ (by linarith)]
      linarith
    nlinarith [abs_nonneg r.1.im, Real.sqrt_nonneg ((6 - discFirst r) / (6 + discFirst r))]
  have hqd : q ∈ discDomain := by
    refine ⟨?_, ?_, hz.2⟩
    · simp [q, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      nlinarith [abs_le.1 h2', abs_le.1 ((Complex.abs_im_le_norm r.2).trans h2.le)]
    · simp [q, abs_lt]
      constructor <;> linarith
  have hinv : discInv r = q := by
    rw [discInv, ← hcq]
    exact injOn_discCoord.leftInvOn_invFunOn hqd
  have h1 : q.2 < 1 := hz.2
  rw [hinv]
  refine ⟨hqd, hcq, by simp [q], hz.1, by simp [q], by simpa [q] using h2', ?_, ?_⟩
  · constructor
    · intro e
      have : sweepWeight z = 1 := by rw [show z = 0 from e, sweepWeight_zero]
      linarith
    · intro e
      refine hanti.injOn h1 (show (0 : ℝ) ∈ Iio 1 by norm_num) ?_
      rw [sweepWeight_zero, show sweepWeight q.2 = _ from hwz, e]
      norm_num
  · rw [← hanti.lt_iff_gt h1 (show (0 : ℝ) ∈ Iio 1 by norm_num), sweepWeight_zero,
      show sweepWeight q.2 = _ from hwz]
    constructor <;> intro e <;> linarith

/-- The inverse is smooth on the window. -/
theorem contDiffAt_discInv {r : ℂ × ℂ} {a : ℝ} (ha : a ≤ 1 / 1000) (hr : r ∈ discWindow a) :
    ContDiffAt ℝ ∞ discInv r := by
  obtain ⟨hd, hc, -⟩ := discInv_spec ha hr
  have := (map_nhds_and_contMDiffAt_invFunOn (I := 𝓘(ℝ, Space × ℝ))
    (J := 𝓘(ℝ, ℂ × ℂ)) isOpen_discDomain contDiffOn_discCoord.contMDiffOn injOn_discCoord hd
    (by rw [mfderiv_eq_fderiv]; exact bijective_fderiv_discCoord hd)).2
  rw [hc] at this
  exact contMDiffAt_iff_contDiffAt.1 this

/-- **The share rises along the flow** where it is at most minus one half. -/
theorem exists_hasDerivAt_share {r : ℂ × ℂ} {a : ℝ} (ha : a ≤ 1 / 1000) (t : ℝ)
    (h2 : ‖(boxFlow t r).2‖ ≤ a) (hx : |√(3 / 2) * (boxFlow t r).1.re| ≤ 51 / 10)
    (hy : |(boxFlow t r).1.im| ≤ 61 / 10) :
    ∃ d, HasDerivAt (fun s => discShare (boxFlow s r)) d t ∧
      (discShare (boxFlow t r) ≤ -1 / 2 → 0 < d) := by
  set p := boxFlow t r with hp
  obtain ⟨hu, hX, -⟩ := bounds_of_window ha h2 hx
  have hd : 6 + discFirst p ≠ 0 := by linarith [abs_le.1 hX]
  have hv : HasDerivAt (fun s => boxFlow s r) (-p.1, p.2) t := by
    simp only [hp, boxFlow_apply]
    exact (((hasDerivAt_id t).neg.exp.smul_const r.1).congr_deriv (by simp)).prodMk
      (((Real.hasDerivAt_exp t).smul_const r.2))
  set u := √(8 / 3) * p.2.re
  set y := p.1.im
  set X := discFirst p with hXdef
  set D1 := 2 / 3 + 2 / 3 * X - 2 * y ^ 2 / (6 + X) ^ 2
  set D2 := 4 * y / (6 + X)
  have hur : HasDerivAt (fun s => √(8 / 3) * (boxFlow s r).2.re) u t :=
    (((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt t hv
      ).const_mul _).congr_deriv (by simp [u])
  have hyr : HasDerivAt (fun s => (boxFlow s r).1.im) (-y) t :=
    ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt t hv
      ).congr_deriv (by simp [y])
  have hXr : HasDerivAt (fun s => discFirst (boxFlow s r)) (-(X - 3 / 2 * u)) t := by
    refine ((((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt t hv
      ).const_mul (√(3 / 2))).add (hur.const_mul (3 / 4 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [discFirst]) |>.congr_deriv ?_
    simp [X, discFirst, u, p]
    ring
  have hfrac := ((hyr.fun_pow 2).const_mul (2 : ℝ)).fun_div (hXr.const_add 6) hd
  have h := hur.fun_sub (((hXr.const_mul (2 / 3 : ℝ)).fun_add ((hXr.fun_pow 2).div_const 3)).fun_add
    hfrac)
  refine ⟨u + (D1 * (X - 3 / 2 * u) + D2 * y), ?_, fun hs => ?_⟩
  · refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp [discShare_eq, discShift, discFirst])).congr_deriv ?_
    simp only [← hp, ← hXdef, D1, D2, y]
    field_simp
    ring
  · rw [discShare_eq, ← hXdef] at hs
    change u - discShift X y ≤ -1 / 2 at hs
    rw [abs_le] at hX hu
    have h6 : (4 / 5 : ℝ) ≤ 6 + X := by linarith
    have heul : discShift X y ≤ 2 / 3 * X + 2 / 3 * X ^ 2 +
        (4 * y ^ 2 / (6 + X) - 2 * y ^ 2 * X / (6 + X) ^ 2) := by
      have e : 4 * y ^ 2 / (6 + X) - 2 * y ^ 2 * X / (6 + X) ^ 2 =
          2 * y ^ 2 / (6 + X) + 12 * y ^ 2 / (6 + X) ^ 2 := by
        field_simp
        ring
      have : 0 ≤ 12 * y ^ 2 / (6 + X) ^ 2 := by positivity
      rw [e, discShift]
      nlinarith [sq_nonneg X]
    have hD : |D1| ≤ 130 := by
      have h1 : 2 * y ^ 2 / (6 + X) ^ 2 ≤ 117 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [abs_le.1 hy]
      have h0 : 0 ≤ 2 * y ^ 2 / (6 + X) ^ 2 := by positivity
      rw [abs_le]
      constructor <;> simp only [D1] <;> linarith
    have hprod : |u * D1| ≤ 1 / 500 * 130 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 hu) hD (abs_nonneg _) (by norm_num)
    have : D1 * X + D2 * y = 2 / 3 * X + 2 / 3 * X ^ 2 +
        (4 * y ^ 2 / (6 + X) - 2 * y ^ 2 * X / (6 + X) ^ 2) := by
      simp only [D1, D2]
      field_simp
      ring
    nlinarith [abs_le.1 hprod]

/-- The bounds of the window pass to the times between two. -/
theorem bounds_between {r : ℂ × ℂ} {a t₁ t₂ t : ℝ} (h : t ∈ Icc t₁ t₂)
    (h2 : ‖(boxFlow t₂ r).2‖ ≤ a) (hx : |√(3 / 2) * (boxFlow t₁ r).1.re| ≤ 51 / 10)
    (hy : |(boxFlow t₁ r).1.im| ≤ 61 / 10) :
    ‖(boxFlow t r).2‖ ≤ a ∧ |√(3 / 2) * (boxFlow t r).1.re| ≤ 51 / 10 ∧
      |(boxFlow t r).1.im| ≤ 61 / 10 := by
  have e1 : Real.exp t ≤ Real.exp t₂ := Real.exp_le_exp.2 h.2
  have e2 : Real.exp (-t) ≤ Real.exp (-t₁) := Real.exp_le_exp.2 (neg_le_neg h.1)
  simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp] at h2 ⊢
  refine ⟨(mul_le_mul_of_nonneg_right e1 (norm_nonneg _)).trans h2, ?_, ?_⟩
  all_goals simp only [boxFlow_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, abs_mul,
    Real.abs_exp] at hx hy ⊢
  · exact le_trans (by gcongr) hx
  · exact le_trans (by gcongr) hy

/-- After a crossing the share stays above minus one. -/
theorem share_pos_of_lt {r : ℂ × ℂ} {a t₁ t₂ : ℝ} (ha : a ≤ 1 / 1000) (ht : t₁ < t₂)
    (h2 : ‖(boxFlow t₂ r).2‖ ≤ a) (hx : |√(3 / 2) * (boxFlow t₁ r).1.re| ≤ 51 / 10)
    (hy : |(boxFlow t₁ r).1.im| ≤ 61 / 10) (h : -1 ≤ discShare (boxFlow t₁ r)) :
    -1 < discShare (boxFlow t₂ r) := by
  set f : ℝ → ℝ := fun t => -discShare (boxFlow t r) - 1
  have hder : ∀ t ∈ Icc t₁ t₂, ∃ d, HasDerivAt f d t ∧ (0 ≤ f t → d < 0) := fun t ht' => by
    obtain ⟨b1, b2, b3⟩ := bounds_between ht' h2 hx hy
    obtain ⟨d, hd, hpos⟩ := exists_hasDerivAt_share ha t b1 b2 b3
    exact ⟨-d, hd.neg.sub_const 1, fun hf => neg_neg_of_pos (hpos (by simp only [f] at hf; linarith))⟩
  choose! D hD hDneg using hder
  have hle := image_le_of_deriv_right_lt_deriv_boundary (f := f) (f' := D) (B := fun _ => 0)
    (B' := fun _ => 0) (fun t ht' => (hD t ht').continuousAt.continuousWithinAt)
    (fun t ht' => (hD t (Ico_subset_Icc_self ht')).hasDerivWithinAt)
    (by simp only [f]; linarith) (fun t => hasDerivAt_const t (0 : ℝ))
    fun t ht' e => hDneg t (Ico_subset_Icc_self ht') e.ge
  rcases (hle (right_mem_Icc.2 ht.le)).lt_or_eq with h' | h'
  · simp only [f] at h'
    linarith
  exfalso
  have hlim := (hD t₂ (right_mem_Icc.2 ht.le)).tendsto_slope_zero_left
  obtain ⟨s, hs, hneg⟩ := ((hlim.eventually (eventually_lt_nhds
    (hDneg t₂ (right_mem_Icc.2 ht.le) h'.ge))).and
      (Ioo_mem_nhdsLT (show t₁ - t₂ < 0 by linarith))).exists
  have := hle (x := t₂ + s) ⟨by linarith [hneg.1], by linarith [hneg.2]⟩
  rw [smul_eq_mul, h', sub_zero] at hs
  have hfs : 0 < f (t₂ + s) := by
    by_contra hh
    exact hs.not_ge (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 hneg.2.le) (not_lt.1 hh))
  linarith

/-- An orbit crosses once. -/
theorem eq_of_share_eq {r : ℂ × ℂ} {a t₁ t₂ : ℝ} (ha : a ≤ 1 / 1000)
    (h2 : ∀ t ∈ ({t₁, t₂} : Set ℝ), ‖(boxFlow t r).2‖ ≤ a ∧
      |√(3 / 2) * (boxFlow t r).1.re| ≤ 51 / 10 ∧ |(boxFlow t r).1.im| ≤ 61 / 10 ∧
      discShare (boxFlow t r) = -1) : t₁ = t₂ := by
  obtain ⟨a1, b1, c1, e1⟩ := h2 t₁ (by simp)
  obtain ⟨a2, b2, c2, e2⟩ := h2 t₂ (by simp)
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · exact absurd e2 (share_pos_of_lt ha h a2 b1 c1 e1.ge).ne'
  · exact h
  · exact absurd e1 (share_pos_of_lt ha h a1 b2 c2 e2.ge).ne'

/-- **The crossing.** An orbit of a point with the first norm `1 / 10` and a thin second one
crosses backwards, inside smaller bounds. -/
theorem exists_share_eq {r : ℂ × ℂ} {a : ℝ} (ha : a ≤ 1 / 1000) (h1 : ‖r.1‖ = 1 / 10)
    (h2 : ‖r.2‖ ≤ a) :
    ∃ τ < (0 : ℝ), discShare (boxFlow τ r) = -1 ∧
      (∀ t ∈ Icc τ 0, ‖(boxFlow t r).2‖ ≤ a ∧ |√(3 / 2) * (boxFlow t r).1.re| ≤ 5 ∧
        |(boxFlow t r).1.im| ≤ 6 ∧ discShare (boxFlow t r) ≤ 9 / 10) ∧
      ∀ t ∈ Ioc τ 0, -1 < discShare (boxFlow t r) := by
  obtain ⟨hs1, hs2, -, hs4⟩ := sqrt_bounds
  set M : ℝ → ℝ := fun t =>
    max (|√(3 / 2) * (boxFlow t r).1.re| / 5) (|(boxFlow t r).1.im| / 6)
  have hflow : Continuous fun t : ℝ => boxFlow t r := by
    simp only [boxFlow_apply]; fun_prop
  have hM : Continuous M := by fun_prop
  set L := -Real.log 200
  have hr2 : ∀ t ≤ (0 : ℝ), ‖(boxFlow t r).2‖ ≤ a := fun t ht => by
    simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ht)).trans h2
  have hL : L < 0 := neg_neg_of_pos (Real.log_pos (by norm_num))
  have hsmall : |√(3 / 2) * r.1.re| ≤ 1 / 8 ∧ |r.1.im| ≤ 1 / 10 := by
    refine ⟨?_, (Complex.abs_im_le_norm _).trans h1.le⟩
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [(Complex.abs_re_le_norm r.1).trans h1.le, abs_nonneg r.1.re]
  have h0 : boxFlow 0 r = r := by simp
  have hM0 : M 0 < 1 := by
    simp only [M, h0]
    exact max_lt (by linarith [hsmall.1]) (by linarith [hsmall.2])
  have hML : 1 ≤ M L := by
    by_contra h
    obtain ⟨ha1, ha2⟩ := max_lt_iff.1 (not_le.1 h)
    have hn : ‖(boxFlow L r).1‖ = 20 := by
      simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, h1, L, neg_neg,
        Real.exp_log (show (0 : ℝ) < 200 by norm_num)]
      norm_num
    have h' := Complex.norm_le_abs_re_add_abs_im (boxFlow L r).1
    rw [hn] at h'
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at ha1
    nlinarith [abs_nonneg (boxFlow L r).1.re]
  -- the last time at the edge
  set A : Set ℝ := Icc L 0 ∩ M ⁻¹' Ici 1
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_Ici.preimage hM)
  obtain ⟨t₁, ht₁, hmax⟩ := hA.exists_isGreatest ⟨L, left_mem_Icc.2 hL.le, hML⟩
  have hlt : ∀ t ∈ Ioc t₁ 0, M t < 1 := fun t ht => not_le.1 fun h =>
    ht.1.not_ge (hmax ⟨⟨ht₁.1.1.trans ht.1.le, ht.2⟩, h⟩)
  have ht₁0 : t₁ < 0 := ht₁.1.2.lt_of_ne fun e => hM0.not_ge (e ▸ ht₁.2)
  have hMt₁ : M t₁ = 1 := by
    refine le_antisymm ?_ ht₁.2
    refine le_of_tendsto (hM.continuousWithinAt (s := Ioi t₁) (x := t₁)) ?_
    filter_upwards [Ioc_mem_nhdsGT ht₁0] with t ht using (hlt t ht).le
  have hin : ∀ t ∈ Icc t₁ 0, |√(3 / 2) * (boxFlow t r).1.re| ≤ 5 ∧
      |(boxFlow t r).1.im| ≤ 6 := fun t ht => by
    have : M t ≤ 1 := by
      rcases ht.1.eq_or_lt with rfl | h
      · exact hMt₁.le
      · exact (hlt t ⟨h, ht.2⟩).le
    obtain ⟨b1, b2⟩ := max_le_iff.1 this
    constructor <;> linarith
  have hφc : ContinuousOn (fun t => discShare (boxFlow t r)) (Icc t₁ 0) := fun t ht => by
    obtain ⟨d, hd, -⟩ := exists_hasDerivAt_share ha t (hr2 t ht.2) ((hin t ht).1.trans (by norm_num))
      ((hin t ht).2.trans (by norm_num))
    exact hd.continuousAt.continuousWithinAt
  have hlow : discShare (boxFlow t₁ r) < -1 := by
    obtain ⟨b1, b2⟩ := hin t₁ (left_mem_Icc.2 ht₁0.le)
    obtain ⟨hu, hX, hXr⟩ := bounds_of_window ha (hr2 t₁ ht₁0.le) (b1.trans (by norm_num))
    rw [discShare_eq]
    set X := discFirst (boxFlow t₁ r)
    set y := (boxFlow t₁ r).1.im
    rw [abs_le] at hX hXr hu
    have hq : 0 ≤ 2 * y ^ 2 / (6 + X) := div_nonneg (by positivity) (by linarith)
    rcases max_choice (|√(3 / 2) * (boxFlow t₁ r).1.re| / 5) (|y| / 6) with e | e <;>
      simp only [M] at hMt₁ <;> rw [e] at hMt₁
    · have : 4 ≤ |X| := by
        rcases abs_cases (√(3 / 2) * (boxFlow t₁ r).1.re) with c | c <;>
          rcases abs_cases X with c' | c' <;> linarith
      simp only [discShift]
      nlinarith [sq_abs X, neg_abs_le X]
    · have h6 : y ^ 2 = 36 := by rw [← sq_abs, show |y| = 6 by linarith]; norm_num
      have : 2 * 36 / 12 ≤ 2 * y ^ 2 / (6 + X) := by
        rw [h6]; exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      simp only [discShift]
      nlinarith [sq_nonneg (X + 1)]
  have hhigh : -1 < discShare (boxFlow 0 r) := by
    obtain ⟨hu, hX, hXr⟩ := bounds_of_window ha h2 (hsmall.1.trans (by norm_num))
    rw [h0, discShare_eq]
    obtain ⟨x1, x2⟩ := hsmall
    rw [abs_le] at hX hXr hu x1 x2
    have : 2 * r.1.im ^ 2 / (6 + discFirst r) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    simp only [discShift]
    nlinarith
  obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Ioo ht₁0.le hφc ⟨hlow, hhigh⟩
  refine ⟨τ, hτ.2, hτe, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨b1, b2⟩ := hin t ⟨hτ.1.le.trans ht.1, ht.2⟩
    refine ⟨hr2 t ht.2, b1, b2, ?_⟩
    obtain ⟨hu, hX, -⟩ := bounds_of_window ha (hr2 t ht.2) (b1.trans (by norm_num))
    rw [abs_le] at hu hX
    have : 0 ≤ 2 * (boxFlow t r).1.im ^ 2 / (6 + discFirst (boxFlow t r)) :=
      div_nonneg (by positivity) (by linarith)
    rw [discShare_eq]
    simp only [discShift]
    nlinarith [sq_nonneg (discFirst (boxFlow t r) + 1)]
  · obtain ⟨b1, b2⟩ := hin τ ⟨hτ.1.le, hτ.2.le⟩
    exact share_pos_of_lt ha ht.1 (hr2 t ht.2) (b1.trans (by norm_num)) (b2.trans (by norm_num))
      hτe.ge

end HandleCalculus.PieceSplitting

end
