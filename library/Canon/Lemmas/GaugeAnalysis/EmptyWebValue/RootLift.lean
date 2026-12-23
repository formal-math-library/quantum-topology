/-
Changes of charts of the bifold of the empty web with given signs of the square roots.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Bundle

/-!
# Changes of charts with given signs

Two points of charts over one regular point have pairs of square roots which agree up to signs and a
positive factor.  The points of a band whose roots, with given signs, lie over a second band form a
convex set, and the change of charts with these signs is smooth on it.

## Main definitions

* `GaugeAnalysis.EmptyWebFlat.signPair`: a pair with other signs.
* `GaugeAnalysis.EmptyWebFlat.rootPoint`: the point of a band with given roots.
* `GaugeAnalysis.EmptyWebFlat.signDomain`: where the change of charts is defined.

## Main results

* `GaugeAnalysis.EmptyWebFlat.isLift_rootPoint`: the change of charts.
* `GaugeAnalysis.EmptyWebFlat.rootPoint_eq`: every change of charts is one of these.
-/

open scoped ContDiff
open Set InstantonWeb InstantonWeb.FlatModel
open GaugeAnalysis.WebAtlas

noncomputable section

namespace GaugeAnalysis.EmptyWebFlat

/-- A pair with other signs. -/
def signPair (s : Bool → Bool) (v : ℂ × ℂ) : ℂ × ℂ :=
  ((if s false then -1 else 1) * v.1, (if s true then -1 else 1) * v.2)

/-- The height of a pair over the boundary of a band. -/
def bandHeight (i : Bool × Bool) (v : ℂ × ℂ) : ℝ := (phase (-bandMid i.2) * entry i.1 v).re

/-- The point of a band whose roots are a positive multiple of a pair. -/
def rootPoint (i : Bool × Bool) (v : ℂ × ℂ) : E3 :=
  split.symm (bandMid i.2 + (phase (-bandMid i.2) * entry i.1 v).arg,
    ‖entry i.1 v‖⁻¹ • entry (!i.1) v)

/-- The points of a band whose roots with other signs are over a second band. -/
def signDomain (i j : Bool × Bool) (s : Bool → Bool) : Set E3 :=
  {x | x ∈ band i ∧ 0 < bandHeight j (signPair s (rootPair i x))}

variable {r : ℝ} {i j : Bool × Bool} {s : Bool → Bool} {v : ℂ × ℂ} {x y : E3} {l : ℝ}

theorem entry_signPair (s : Bool → Bool) (v : ℂ × ℂ) (k : Bool) :
    entry k (signPair s v) = (if s k then -1 else 1) * entry k v := by
  cases k <;> rfl

theorem squares_signPair (s : Bool → Bool) (v : ℂ × ℂ) : squares (signPair s v) = squares v := by
  simp only [squares, signPair, mul_pow]
  split_ifs <;> simp

theorem pair_ext {v w : ℂ × ℂ} (h : ∀ k, entry k v = entry k w) : v = w :=
  Prod.ext (h false) (h true)

theorem bandHeight_smul (i : Bool × Bool) (l : ℝ) (v : ℂ × ℂ) :
    bandHeight i (l • v) = l * bandHeight i v := by
  rw [bandHeight, entry_smul, mul_left_comm, Complex.re_ofReal_mul, bandHeight]

theorem bandHeight_signPair (i : Bool × Bool) (s : Bool → Bool) (v : ℂ × ℂ) :
    bandHeight i (signPair s v) = (if s i.1 then -1 else 1) * bandHeight i v := by
  rw [bandHeight, entry_signPair, mul_left_comm, bandHeight]
  split_ifs <;> simp

theorem signPair_signPair (s t : Bool → Bool) (v : ℂ × ℂ) :
    signPair t (signPair s v) = signPair (fun k => Bool.xor (s k) (t k)) v := pair_ext fun k => by
  simp only [entry_signPair]
  cases s k <;> cases t k <;> simp

theorem bandHeight_rootPair (hy : y ∈ band j) : 0 < bandHeight j (rootPair j y) := by
  rw [bandHeight, entry_rootPair, if_pos rfl, ← phase_add, phase, Complex.exp_ofReal_mul_I_re]
  obtain ⟨h1, h2⟩ := abs_lt.1 (show |y 0 - bandMid j.2| < Real.pi / 2 from hy)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- The point has these roots. -/
theorem rootPoint_mem (h : 0 < bandHeight i v) :
    rootPoint i v ∈ band i ∧ rootPair i (rootPoint i v) = ‖entry i.1 v‖⁻¹ • v := by
  have h0 : (rootPoint i v) 0 = bandMid i.2 + (phase (-bandMid i.2) * entry i.1 v).arg :=
    split_symm_zero _
  have hne : entry i.1 v ≠ 0 := fun e => by simp [bandHeight, e] at h
  refine ⟨?_, pair_ext fun k => ?_⟩
  · show |(rootPoint i v) 0 - bandMid i.2| < Real.pi / 2
    rw [h0, add_sub_cancel_left, Complex.abs_arg_lt_pi_div_two_iff]
    exact Or.inl h
  · rw [entry_rootPair, entry_smul]
    split_ifs with hk
    · subst hk
      have hn : ‖phase (-bandMid i.2) * entry i.1 v‖ = ‖entry i.1 v‖ := by
        rw [norm_mul, norm_phase, one_mul]
      have h1 : (‖phase (-bandMid i.2) * entry i.1 v‖ : ℂ) *
          phase (phase (-bandMid i.2) * entry i.1 v).arg = phase (-bandMid i.2) * entry i.1 v :=
        Complex.norm_mul_exp_arg_mul_I _
      rw [hn] at h1
      have hne' : (‖entry i.1 v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
      rw [Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ hne', h0, phase_add, mul_left_comm, h1,
        ← mul_assoc, ← phase_add, add_neg_cancel, phase_zero, one_mul]
    · rw [rootPoint, split.apply_symm_apply, Complex.real_smul,
        show k = !i.1 by revert hk; cases k <;> cases i.1 <;> simp]

/-- A point of a band is determined by its roots. -/
theorem rootPoint_smul_rootPair (hl : 0 < l) (hy : y ∈ band j) :
    rootPoint j (l • rootPair j y) = y := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (show |y 0 - bandMid j.2| < Real.pi / 2 from hy)
  have hp := Real.pi_pos
  refine split.injective ?_
  rw [rootPoint, split.apply_symm_apply, entry_smul, entry_smul, entry_rootPair, entry_rootPair,
    if_pos rfl, if_neg (by cases j.1 <;> simp), mul_left_comm, ← phase_add,
    Complex.arg_real_mul _ hl, phase, Complex.arg_exp_mul_I,
    (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩, norm_mul, norm_phase, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl, ← Complex.real_smul,
    inv_smul_smul₀ hl.ne', split_apply]
  exact Prod.ext (by ring) rfl

theorem contDiff_entry (k : Bool) : ContDiff ℝ ∞ (entry k) := by
  cases k
  · exact contDiff_fst
  · exact contDiff_snd

theorem contDiffOn_rootPoint (i : Bool × Bool) :
    ContDiffOn ℝ ∞ (rootPoint i) {v | 0 < bandHeight i v} := fun v (hv : 0 < bandHeight i v) => by
  have hne : entry i.1 v ≠ 0 := fun e => by simp [bandHeight, e] at hv
  have h1 : ContDiffAt ℝ ∞ (fun v => phase (-bandMid i.2) * entry i.1 v) v :=
    (contDiff_const.mul (contDiff_entry i.1)).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun v => (phase (-bandMid i.2) * entry i.1 v).arg) v := by
    simp only [← Complex.log_im]
    exact Complex.imCLM.contDiff.contDiffAt.comp v (ContDiffAt.comp (g := Complex.log) v
      ((analyticAt_clog (Or.inl hv)).restrictScalars (𝕜 := ℝ)).contDiffAt h1)
  exact (split.symm.contDiff.contDiffAt.comp v ((contDiffAt_const.add h2).prodMk
    ((((contDiff_entry i.1).contDiffAt.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul
      (contDiff_entry (!i.1)).contDiffAt))).contDiffWithinAt

theorem contDiff_signPair (s : Bool → Bool) : ContDiff ℝ ∞ (signPair s) :=
  (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)

/-- **The change of charts with given signs.** -/
theorem isLift_rootPoint (hr : 0 < r) (i j : Bool × Bool) (s : Bool → Bool) :
    (flatAtlas hr).IsLift i j (signDomain i j s) fun x =>
      rootPoint j (signPair s (rootPair i x)) := by
  have h1 := (contDiff_signPair s).comp (contDiff_rootPair i)
  have h2 : Continuous (bandHeight j) := Complex.continuous_re.comp
    (continuous_const.mul (continuous_entry j.1))
  refine ⟨(bandMap hr i).open_source.inter (isOpen_lt continuous_const (h2.comp h1.continuous)),
    fun x hx => hx.1, fun x hx => (rootPoint_mem hx.2).1,
    (contDiffOn_rootPoint j).comp h1.contDiffOn fun x hx => hx.2, fun x hx => ?_⟩
  have hne : entry j.1 (signPair s (rootPair i x)) ≠ 0 := fun e => by
    have := hx.2
    simp [bandHeight, e] at this
  show coverPoint r j _ = coverPoint r i x
  rw [coverPoint, (rootPoint_mem hx.2).2, squares_smul, squares_signPair,
    rayPoint_smul hr (squares_rootPair_ne_zero i x)
      (pow_pos (inv_pos.2 (norm_pos_iff.2 hne)) 2), coverPoint]

/-- A cosine that is positive at the ends of an interval shorter than a half turn is positive. -/
private theorem ordConnected_cos (m m' σ : ℝ) :
    OrdConnected {t : ℝ | |t - m'| < Real.pi / 2 ∧ 0 < σ * Real.cos (t - m)} := by
  refine ⟨fun a ha b hb t ht => ?_⟩
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha.1
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb.1
  refine ⟨abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  rcases ht.1.eq_or_lt with rfl | h1
  · exact ha.2
  rcases ht.2.eq_or_lt with rfl | h2
  · exact hb.2
  have e : Real.sin (b - a) * (σ * Real.cos (t - m)) =
      Real.sin (b - t) * (σ * Real.cos (a - m)) + Real.sin (t - a) * (σ * Real.cos (b - m)) := by
    simp only [Real.sin_sub, Real.cos_sub]
    ring
  have p1 : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p2 : 0 < Real.sin (b - t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p3 : 0 < Real.sin (t - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact pos_of_mul_pos_right (e ▸ add_pos (mul_pos p2 ha.2) (mul_pos p3 hb.2)) p1.le

/-- The points where this change of charts is defined form a convex set. -/
theorem convex_signDomain (i j : Bool × Bool) (s : Bool → Bool) : Convex ℝ (signDomain i j s) := by
  simp only [signDomain, bandHeight_signPair]
  set σ : ℝ := if s j.1 then -1 else 1
  simp only [bandHeight]
  by_cases hij : j.1 = i.1
  · have he (x : E3) : (phase (-bandMid j.2) * entry j.1 (rootPair i x)).re =
        Real.cos (x 0 - bandMid j.2) := by
      rw [entry_rootPair, if_pos hij, ← phase_add, phase, Complex.exp_ofReal_mul_I_re,
        neg_add_eq_sub]
    simp only [he]
    exact (ordConnected_cos _ _ σ).convex.linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap
  · have he (x : E3) : (phase (-bandMid j.2) * entry j.1 (rootPair i x)).re =
        (phase (-bandMid j.2) * (split x).2).re := by rw [entry_rootPair, if_neg hij]
    simp only [he]
    have hl : IsLinearMap ℝ fun x : E3 => σ * (phase (-bandMid j.2) * (split x).2).re :=
      ⟨fun a b => by simp [mul_add], fun c a => by simp; ring⟩
    exact (convex_band i).inter (convex_halfSpace_gt hl 0)

/-- Over one regular point the roots agree up to their signs and a positive factor. -/
theorem exists_signPair_eq (hr : 0 < r) (hx : IsFree ({1, 2} : Finset (Fin 3)) x)
    (h : coverPoint r i x = coverPoint r j y) :
    ∃ l : ℝ, 0 < l ∧ signPair (fun k => opposite (entry k (rootPair j y)) (entry k (rootPair i x)))
      (rootPair i x) = l • rootPair j y := by
  obtain ⟨l, hl, e⟩ := squares_eq_of_coverPoint_eq hr h
  refine ⟨(Real.sqrt l)⁻¹, inv_pos.2 (Real.sqrt_pos.2 hl), pair_ext fun k => ?_⟩
  have hk : entry k (rootPair i x) ≠ 0 := entry_ne_zero i hx k
  have e' := congrArg (entry k) e
  have hs : ((Real.sqrt l : ℝ) : ℂ) ^ 2 = (l : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hl.le]
  have hne : ((Real.sqrt l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hl).ne'
  rw [entry_smul, entry_squares, entry_squares, ← hs, ← mul_pow] at e'
  rw [entry_signPair, entry_smul, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ hne]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e' with e'' | e''
  · rw [e'', opposite_smul hk, decide_eq_false (Real.sqrt_nonneg l).not_gt]
    simp
  · rw [e'', ← neg_mul, ← Complex.ofReal_neg, opposite_smul hk,
      decide_eq_true (neg_lt_zero.2 (Real.sqrt_pos.2 hl))]
    simp

/-- Every change of charts is one of these. -/
theorem rootPoint_eq (hr : 0 < r) (hx : x ∈ band i) (hfree : IsFree ({1, 2} : Finset (Fin 3)) x)
    (hy : y ∈ band j) (h : coverPoint r i x = coverPoint r j y)
    (hs : ∀ k, opposite (entry k (rootPair j y)) (entry k (rootPair i x)) = s k) :
    x ∈ signDomain i j s ∧ rootPoint j (signPair s (rootPair i x)) = y := by
  obtain ⟨l, hl, e⟩ := exists_signPair_eq hr hfree h
  rw [show (fun k => opposite (entry k (rootPair j y)) (entry k (rootPair i x))) = s from
    funext hs] at e
  rw [signDomain, mem_ofPred_eq, e, bandHeight_smul]
  exact ⟨⟨hx, mul_pos hl (bandHeight_rootPair hy)⟩, rootPoint_smul_rootPair hl hy⟩

end GaugeAnalysis.EmptyWebFlat

end
