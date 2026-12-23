import Canon.Lemmas.GarsideBaxter.CATZero.ConeCriterion
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Fan.Centre
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# A fan is a metric cone

A fan is a cone over the constant flag `0` for the scalings. In one chamber the law of cosines
holds exactly. A broken line is unfolded into the plane one step at a time: either the developed
segment between its ends meets the ray through the middle vertex, or the line is at least as long
as the way through the apex. Either way scalings obey the law of cosines as an upper bound, and
applying the bound to the inverse scalings gives equality.

* `GarsideBaxter.Orthoscheme.Fan.sq_dist_scale`: the law of cosines.
* `GarsideBaxter.Orthoscheme.Fan.isCone`: a fan is a cone.
* `GarsideBaxter.Orthoscheme.Fan.isCone_centred`: so is its centred part.
-/

open Module Filter Topology
open scoped NNReal

namespace GarsideBaxter.Orthoscheme

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]

namespace WeightedFlag

/-- The law of cosines for two scaled flags. -/
theorem sq_dist_scale (r s : ℝ≥0) (v w : WeightedFlag K V) :
    dist (v.scale r) (w.scale s) ^ 2 = r * s * dist v w ^ 2 +
      ((r : ℝ) - s) * (r * dist v (const 0) ^ 2 - s * dist w (const 0) ^ 2) := by
  obtain ⟨b, a, c, hv, hw⟩ := exists_common_adapted v w
  simp only [dist_eq_of_adapted (hv.scale r) (hw.scale s), dist_eq_of_adapted hv hw,
    dist_const_zero_eq hv, dist_const_zero_eq hw,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end WeightedFlag

namespace Fan

/-- The law of cosines in the plane. -/
private theorem sq_norm_smul_sub_smul (a b : ℝ) (P Q : ℂ) :
    ‖a • P - b • Q‖ ^ 2 = a * b * ‖P - Q‖ ^ 2 + (a - b) * (a * ‖P‖ ^ 2 - b * ‖Q‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- A triangle in the upper half-plane with one side on the real axis. -/
private theorem exists_triangle {p z d : ℝ} (hp : 0 ≤ p) (hz : 0 < z) (h₁ : |p - z| ≤ d)
    (h₂ : d ≤ p + z) : ∃ P : ℂ, 0 ≤ P.im ∧ ‖P‖ = p ∧ ‖P - z‖ = d := by
  have hd := (abs_nonneg _).trans h₁
  have h : 0 ≤ ((p + z) ^ 2 - d ^ 2) * (d ^ 2 - (p - z) ^ 2) :=
    mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hd h₂ 2))
      (sub_nonneg.2 (sq_le_sq.2 (h₁.trans (le_abs_self d))))
  set x := (p ^ 2 + z ^ 2 - d ^ 2) / (2 * z)
  have hx : 2 * z * x = p ^ 2 + z ^ 2 - d ^ 2 := mul_div_cancel₀ _ (by positivity)
  have hy : x ^ 2 ≤ p ^ 2 := by
    rw [← show (2 * z) ^ 2 * (p ^ 2 - x ^ 2) = ((p + z) ^ 2 - d ^ 2) * (d ^ 2 - (p - z) ^ 2) by
      linear_combination -(2 * z * x + p ^ 2 + z ^ 2 - d ^ 2) * hx] at h
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h (by positivity))
  refine ⟨⟨x, √(p ^ 2 - x ^ 2)⟩, Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) hp, Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq,
      Real.sq_sqrt (sub_nonneg.2 hy)]
    ring
  · rw [← sq_eq_sq₀ (norm_nonneg _) hd, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    linear_combination Real.sq_sqrt (sub_nonneg.2 hy) - hx

/-- If the way from `P` to `Q` through `z` on the positive axis is shorter than the way through
`0`, the segment between their positive multiples meets the axis at a multiple `c • z`, `c ≥ 0`. -/
private theorem exists_crossing {P Q : ℂ} {z a b : ℝ} (hz : 0 < z) (hP : 0 ≤ P.im) (hQ : Q.im ≤ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ‖P - z‖ + ‖(z : ℂ) - Q‖ < ‖P‖ + ‖Q‖) :
    ∃ c : ℝ, 0 ≤ c ∧ ‖a • P - c • (z : ℂ)‖ + ‖c • (z : ℂ) - b • Q‖ = ‖a • P - b • Q‖ := by
  have h₁ : 0 ≤ a * P.im := mul_nonneg ha hP
  have h₂ : b * Q.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hQ
  set t := a * P.im / (a * P.im - b * Q.im)
  have ht : t * (a * P.im - b * Q.im) = a * P.im :=
    div_mul_cancel_of_imp fun h => le_antisymm (by linarith) h₁
  have ht0 : 0 ≤ t := div_nonneg h₁ (by linarith)
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  set w := (1 - t) • a • P + t • b • Q
  have him : w.im = 0 := by
    simp only [w, Complex.add_im, Complex.smul_im, smul_eq_mul]
    linarith
  have hw : w = (w.re : ℂ) := Complex.ext rfl (by simpa using him)
  rcases le_or_gt 0 w.re with hre | hre
  · refine ⟨w.re / z, div_nonneg hre hz.le, ?_⟩
    have hmem : w ∈ segment ℝ (a • P) (b • Q) := ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    have hc : (w.re / z) • (z : ℂ) = w := by
      rw [Complex.real_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hz.ne', ← hw]
    simpa [hc, dist_eq_norm] using dist_add_dist_of_mem_segment hmem
  · set α := (1 - t) * a
    set β := t * b
    have hw' : w = α • P + β • Q := by simp only [w, α, β, smul_smul]
    have hα : 0 ≤ α := mul_nonneg (by linarith) ha
    have hβ : 0 ≤ β := mul_nonneg ht0 hb
    have hs : 0 < α + β := by
      refine lt_of_le_of_ne (by linarith) fun h0 => hre.ne ?_
      rw [hw', show α = 0 by linarith, show β = 0 by linarith]
      simp
    have hmem : (α + β)⁻¹ • w ∈ segment ℝ P Q :=
      ⟨α / (α + β), β / (α + β), by positivity, by positivity, by field_simp, by
        rw [hw', smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]⟩
    set u := (α + β)⁻¹ • w
    set v := (α + β)⁻¹ * w.re
    have hu : u = (v : ℂ) := by
      simp only [u, v]; rw [hw, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hv : v < 0 := mul_neg_of_pos_of_neg (inv_pos.2 hs) hre
    have hzv : 0 < z - v := by linarith
    have hPQ : dist P u + dist u Q = dist P Q :=
      dist_add_dist_of_mem_segment hmem
    have hcomb : (z / (z - v)) • u + (-v / (z - v)) • (z : ℂ) = 0 := by
      rw [hu, Complex.real_smul, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, Complex.ofReal_eq_zero]
      ring
    have key : ∀ R : ℂ, ‖R‖ ≤ z / (z - v) * ‖R - u‖ + -v / (z - v) * ‖R - z‖ := fun R => by
      calc
        ‖R‖ = ‖(z / (z - v)) • (R - u) + (-v / (z - v)) • (R - z)‖ := by
          congr 1
          rw [smul_sub, smul_sub, sub_add_sub_comm, hcomb, sub_zero, ← add_smul, ← add_div,
            ← sub_eq_add_neg, div_self hzv.ne', one_smul]
        _ ≤ _ := (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hz.le hzv.le),
            Real.norm_of_nonneg (div_nonneg (by linarith) hzv.le)])
    have hsum : z / (z - v) + -v / (z - v) = 1 := by field_simp; ring
    have htri : ‖P - u‖ + ‖Q - u‖ ≤ ‖P - z‖ + ‖(z : ℂ) - Q‖ := by
      rw [norm_sub_rev Q, ← dist_eq_norm, ← dist_eq_norm, hPQ, ← dist_eq_norm, ← dist_eq_norm]
      exact dist_triangle _ _ _
    have hA : 0 ≤ z / (z - v) := div_nonneg hz.le hzv.le
    rw [eq_sub_of_add_eq' hsum] at key
    nlinarith [key P, key Q, mul_le_mul_of_nonneg_left htri hA, norm_sub_rev (z : ℂ) Q]

variable {P : Set (Submodule K V)}

/-- The flag of a constant point. -/
@[simp]
theorem flag_const (p : Fan P) (t : ℝ) : (p.const t).flag = WeightedFlag.const t := rfl

/-- The factor `0` gives the apex. -/
@[simp]
theorem scale_zero (p : Fan P) : p.scale 0 = p.const 0 :=
  Fan.ext (p.flag.scale_zero)

/-- The distance from a constant point `0` is that of the flags. -/
theorem dist_const_zero (p q : Fan P) :
    dist p (q.const 0) = dist p.flag (WeightedFlag.const 0) :=
  dist_eq_of_comonotone (p.flag.comonotone_const 0)

/-- The law of cosines, as an upper bound along a broken line. -/
private theorem dist_scale_le_sqrt {p q : Fan P} {L : ℝ} (h : IsBrokenLine p q L) (r s : ℝ≥0) :
    dist (p.scale r) (q.scale s) ≤ √(r * s * L ^ 2 + ((r : ℝ) - s) *
      (r * dist p.flag (WeightedFlag.const 0) ^ 2 -
        s * dist q.flag (WeightedFlag.const 0) ^ 2)) := by
  induction h generalizing r s with
  | refl p =>
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [dist_eq_of_comonotone ((WeightedFlag.comonotone_self _).scale r s), flag_scale, flag_scale,
      WeightedFlag.sq_dist_scale, dist_self]
  | @cons a b c L hab hbc ih =>
    have step : ∀ t : ℝ≥0, dist (a.scale r) (b.scale t) ^ 2 = r * t * dist a.flag b.flag ^ 2 +
        ((r : ℝ) - t) * (r * dist a.flag (WeightedFlag.const 0) ^ 2 -
          t * dist b.flag (WeightedFlag.const 0) ^ 2) := fun t => by
      rw [dist_eq_of_comonotone (hab.scale r t), flag_scale, flag_scale,
        WeightedFlag.sq_dist_scale]
    set x := dist a.flag (WeightedFlag.const 0)
    set z := dist b.flag (WeightedFlag.const 0)
    set y := dist c.flag (WeightedFlag.const 0)
    set d := dist a.flag b.flag
    have hL : 0 ≤ L := dist_nonneg.trans hbc.dist_flag_le
    rcases le_or_gt (x + y) (d + L) with hle | hlt
    · have h₁ : dist (a.scale r) (b.scale 0) = r * x := by
        rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg r.coe_nonneg dist_nonneg), step]
        push_cast; ring
      have h₂ : dist (b.scale 0) (c.scale s) ≤ s * y := by
        refine (ih 0 s).trans_eq ?_
        rw [← Real.sqrt_sq (mul_nonneg s.coe_nonneg (dist_nonneg : 0 ≤ y))]
        congr 1; push_cast; ring
      refine (dist_triangle _ (b.scale 0) _).trans ((add_le_add h₁.le h₂).trans ?_)
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg dist_nonneg dist_nonneg) hle 2)
        (mul_nonneg r.coe_nonneg s.coe_nonneg)]
    have hzy : dist b.flag c.flag ≤ L := hbc.dist_flag_le
    have hab₁ := abs_dist_sub_le a.flag b.flag (WeightedFlag.const 0)
    have hbc₁ : |y - z| ≤ L :=
      (abs_dist_sub_le c.flag b.flag (WeightedFlag.const 0)).trans (by rwa [dist_comm])
    have hxz : x ≤ d + z := dist_triangle _ _ _
    have hz : 0 < z := by
      have := (abs_le.1 hbc₁).2
      linarith
    obtain ⟨A, hA, hnA, hdA⟩ := exists_triangle dist_nonneg hz hab₁ (dist_triangle_right _ _ _)
    obtain ⟨B, hB, hnB, hdB⟩ := exists_triangle dist_nonneg hz hbc₁ (by linarith)
    set C : ℂ := (starRingEnd ℂ) B
    have hnC : ‖C‖ = y := by rw [Complex.norm_conj, hnB]
    have hdC : ‖(z : ℂ) - C‖ = L := by
      rw [norm_sub_rev, ← Complex.conj_ofReal z, ← map_sub, Complex.norm_conj, hdB]
    obtain ⟨t, ht, hsum⟩ := exists_crossing (a := r) (b := s) hz hA (Q := C)
      (by simpa [C] using hB) r.coe_nonneg s.coe_nonneg (by rwa [hdA, hdC, hnA, hnC])
    have hnz : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_of_nonneg hz.le]
    lift t to ℝ≥0 using ht
    refine (dist_triangle _ (b.scale t) _).trans ?_
    refine (add_le_add (le_of_eq ?_) ((ih t s).trans_eq ?_)).trans
      (hsum.le.trans (Real.le_sqrt_of_sq_le ?_))
    · rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg _), step, sq_norm_smul_sub_smul, hdA, hnA, hnz]
    · rw [← Real.sqrt_sq (norm_nonneg _), sq_norm_smul_sub_smul, hdC, hnz, hnC]
    · rw [sq_norm_smul_sub_smul, hnA, hnC]
      have hAC : ‖A - C‖ ≤ d + L := by
        rw [← hdC, show d = _ from hdA.symm]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      gcongr

/-- The law of cosines, as an upper bound. -/
private theorem sq_dist_scale_le (p q : Fan P) (r s : ℝ≥0) :
    dist (p.scale r) (q.scale s) ^ 2 ≤ r * s * dist p q ^ 2 + ((r : ℝ) - s) *
      (r * dist p.flag (WeightedFlag.const 0) ^ 2 -
        s * dist q.flag (WeightedFlag.const 0) ^ 2) := by
  set g : ℝ → ℝ := fun L => r * s * L ^ 2 + ((r : ℝ) - s) *
    (r * dist p.flag (WeightedFlag.const 0) ^ 2 - s * dist q.flag (WeightedFlag.const 0) ^ 2)
  have hev : ∀ᶠ c in 𝓝[>] dist p q, dist (p.scale r) (q.scale s) ^ 2 ≤ g c := by
    filter_upwards [self_mem_nhdsWithin] with c (hc : dist p q < c)
    obtain ⟨L, hL, h⟩ := exists_isBrokenLine_lt p q hc
    have h0 : 0 ≤ L := dist_nonneg.trans h.dist_flag_le
    have hflag := WeightedFlag.sq_dist_scale r s p.flag q.flag
    have hg : 0 ≤ g L := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h.dist_flag_le 2)
        (mul_nonneg r.coe_nonneg s.coe_nonneg)
      simp only [g]
      nlinarith [sq_nonneg (dist (p.flag.scale r) (q.flag.scale s))]
    refine (((pow_le_pow_left₀ dist_nonneg (dist_scale_le_sqrt h r s) 2)).trans_eq
      (Real.sq_sqrt hg)).trans ?_
    simp only [g]
    gcongr
  exact ge_of_tendsto (((by fun_prop : Continuous g).tendsto _).mono_left nhdsWithin_le_nhds) hev

/-- The law of cosines for two scaled points, seen from the constant flag `0`. -/
theorem sq_dist_scale (p q : Fan P) (r s : ℝ≥0) :
    dist (p.scale r) (q.scale s) ^ 2 = r * s * dist p q ^ 2 + ((r : ℝ) - s) *
      (r * dist p.flag (WeightedFlag.const 0) ^ 2 -
        s * dist q.flag (WeightedFlag.const 0) ^ 2) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [dist_eq_of_comonotone
      (by simpa using ((q.flag.comonotone_const 0).scale s 0).symm), flag_scale, flag_scale,
      WeightedFlag.sq_dist_scale]
    simp
  rcases eq_or_ne s 0 with rfl | hs
  · rw [dist_eq_of_comonotone
      (by simpa using (p.flag.comonotone_const 0).scale r 0), flag_scale, flag_scale,
      WeightedFlag.sq_dist_scale]
    simp
  refine le_antisymm (sq_dist_scale_le p q r s) ?_
  have h := sq_dist_scale_le (p.scale r) (q.scale s) r⁻¹ s⁻¹
  have hdist : ∀ (t : ℝ≥0) (v : WeightedFlag K V), dist (v.scale t) (WeightedFlag.const 0) ^ 2 =
      t ^ 2 * dist v (WeightedFlag.const 0) ^ 2 := fun t v => by
    rw [← WeightedFlag.scale_zero v, WeightedFlag.sq_dist_scale, WeightedFlag.scale_zero]
    push_cast; ring
  rw [scale_scale, scale_scale, inv_mul_cancel₀ hr, inv_mul_cancel₀ hs, scale_one, scale_one,
    flag_scale, flag_scale, hdist, hdist, NNReal.coe_inv, NNReal.coe_inv] at h
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr)
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have h' := mul_le_mul_of_nonneg_left h (mul_pos hr' hs').le
  field_simp at h'
  nlinarith

/-- A fan is a cone over the constant flag `0`. -/
theorem isCone {o : Fan P} (ho : o.flag = WeightedFlag.const 0) :
    CATZero.IsCone o fun a p => p.scale a.toNNReal where
  smul_zero p := Fan.ext (by simp [ho])
  smul_one p := by simp
  sq_dist_smul a b ha hb p q := by
    have hd : ∀ x : Fan P, dist o x = dist x.flag (WeightedFlag.const 0) := fun x => by
      rw [show o = x.const 0 from Fan.ext ho, dist_comm, dist_const_zero]
    rw [sq_dist_scale, Real.coe_toNNReal a ha, Real.coe_toNNReal b hb, hd, hd]

/-- The centred part of a fan is a cone over the constant flag `0`. -/
theorem isCone_centred {o : {p : Fan P // p.flag.mean = 0}}
    (ho : o.1.flag = WeightedFlag.const 0) :
    CATZero.IsCone o fun a p => ⟨p.1.scale a.toNNReal, by simp [p.2]⟩ where
  smul_zero p := Subtype.ext ((isCone ho).smul_zero p.1)
  smul_one p := Subtype.ext ((isCone ho).smul_one p.1)
  sq_dist_smul a b ha hb p q := (isCone ho).sq_dist_smul a b ha hb p.1 q.1

end Fan

end GarsideBaxter.Orthoscheme
