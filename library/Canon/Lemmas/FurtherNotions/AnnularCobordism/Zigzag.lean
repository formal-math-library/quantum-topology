/-
The zigzags of a strand are isotopic to a vertical strand.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Interchange

/-!
# Zigzags

At each level a zigzag has up to three points, the zeros of a cubic polynomial of the radius.  The
convex combinations of this polynomial with a linear one make a regular family, which ends at a
graph.  So a strand that turns up and then down again is isotopic to a vertical strand.

## Main results

* `FurtherNotions.AnnularCobordism.Block.comp_cup_cap`,
  `FurtherNotions.AnnularCobordism.Block.comp_cup_cap'`: the two zigzags are identities.
-/

open Set TopologicalSpace Function Manifold Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

namespace Block

/-! ### The straightening of a zigzag -/

/-- Half the width, less `1 / 2`, of a zigzag. -/
def zigWidth (t : ℝ) : ℝ := cupWidth (2 * t) * cupWidth (2 - 2 * t)

/-- The squared radius of the turning strands of a zigzag. -/
def zigSq (t : ℝ) : ℝ := cupSq (2 * t) + cupSq (2 - 2 * t) - 1 / 4

/-- A function that is `0` near the lower half of a zigzag and `1` near the upper half. -/
def zigCut (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 3 / 2)

/-- The function that vanishes, at the level `t`, on the three points of a zigzag. -/
def zigFn (t X : ℝ) : ℝ :=
  (1 - zigCut t) * (((X + 1 / 2) ^ 2 - zigSq t) * (X - zigWidth t)) +
    zigCut t * (((X - 1 / 2) ^ 2 - zigSq t) * (X + zigWidth t))

/-- The straightening of a zigzag. -/
def zagFn (a t X : ℝ) : ℝ := (1 - a) * zigFn t X + a * (X - (1 / 2 - t) * zigWidth t)

/-- The width of a zigzag is a smooth function of the level. -/
theorem contDiff_zigWidth : ContDiff ℝ ∞ zigWidth :=
  (contDiff_cupWidth.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_cupWidth.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The squared radius of the turning strands is a smooth function of the level. -/
theorem contDiff_zigSq : ContDiff ℝ ∞ zigSq :=
  ((contDiff_cupSq.comp (contDiff_const.mul contDiff_id)).add
    (contDiff_cupSq.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))).sub contDiff_const

/-- The cut between the halves of a zigzag is a smooth function of the level. -/
theorem contDiff_zigCut : ContDiff ℝ ∞ zigCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The straightening of a zigzag is smooth in the parameter, the level and the radius. -/
theorem contDiff_zagFn : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => zagFn p.1 p.2.1 p.2.2 := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have w := contDiff_zigWidth.comp h1
  have v := contDiff_zigSq.comp h1
  have c := contDiff_zigCut.comp h1
  have f : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => zigFn p.2.1 p.2.2 :=
    ((contDiff_const.sub c).mul ((((h2.add contDiff_const).pow 2).sub v).mul (h2.sub w))).add
      (c.mul ((((h2.sub contDiff_const).pow 2).sub v).mul (h2.add w)))
  exact ((contDiff_const.sub h0).mul f).add (h0.mul (h2.sub ((contDiff_const.sub h1).mul w)))

/-- A zigzag turned upside down has the same width. -/
theorem zigWidth_one_sub (t : ℝ) : zigWidth (1 - t) = zigWidth t := by
  unfold zigWidth
  rw [mul_comm, show 2 - 2 * (1 - t) = 2 * t by ring, show 2 * (1 - t) = 2 - 2 * t by ring]

/-- A zigzag turned upside down has the same squared radius. -/
theorem zigSq_one_sub (t : ℝ) : zigSq (1 - t) = zigSq t := by
  unfold zigSq
  rw [show 2 - 2 * (1 - t) = 2 * t by ring, show 2 * (1 - t) = 2 - 2 * t by ring]
  ring

/-- Up to the level `7 / 8` a zigzag is as wide as a strand that turns up. -/
theorem zigWidth_of_le {t : ℝ} (h : t ≤ 7 / 8) : zigWidth t = cupWidth (2 * t) := by
  rw [zigWidth, cupWidth_of_ge (t := 2 - 2 * t) (by linarith), mul_one]

/-- Up to the level `23 / 32` the squared radius is that of a strand that turns up. -/
theorem zigSq_of_le {t : ℝ} (h : t ≤ 23 / 32) : zigSq t = cupSq (2 * t) := by
  rw [zigSq, cupSq_of_ge (t := 2 - 2 * t) (by linarith)]
  ring

/-- Below the level `5 / 8` the function is a product. -/
theorem zigFn_of_le {t : ℝ} (h : t ≤ 5 / 8) (X : ℝ) :
    zigFn t X = ((X + 1 / 2) ^ 2 - cupSq (2 * t)) * (X - cupWidth (2 * t)) := by
  rw [zigFn, zigWidth_of_le (by linarith), zigSq_of_le (by linarith)]
  rcases le_total t (3 / 8) with h1 | h1
  · rw [zigCut, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rw [cupSq_of_ge (by linarith), cupWidth_of_ge (by linarith)]
    ring

/-- The smooth transition is symmetric about its middle. -/
theorem smoothTransition_one_sub (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  have h := (Real.smoothTransition.pos_denom x).ne'
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, add_comm,
    eq_sub_iff_add_eq, ← add_div, add_comm (expNegInvGlue (1 - x)), div_self h]

/-- The cut is symmetric about the level `1 / 2`. -/
theorem zigCut_one_sub (t : ℝ) : zigCut (1 - t) = 1 - zigCut t := by
  rw [zigCut, zigCut, ← smoothTransition_one_sub]
  congr 1
  ring

/-- A zigzag is symmetric. -/
theorem zagFn_one_sub (a t X : ℝ) : zagFn a (1 - t) (-X) = -zagFn a t X := by
  rw [zagFn, zagFn, zigFn, zigFn, zigCut_one_sub, zigWidth_one_sub, zigSq_one_sub]
  ring

/-- The number `zigWidth t` lies between `0` and `1`. -/
theorem zigWidth_mem (t : ℝ) : zigWidth t ∈ Icc (0 : ℝ) 1 := by
  have h1 := Real.smoothTransition.nonneg (8 * (2 * t) - 1)
  have h2 := Real.smoothTransition.le_one (8 * (2 * t) - 1)
  have h3 := Real.smoothTransition.nonneg (8 * (2 - 2 * t) - 1)
  have h4 := Real.smoothTransition.le_one (8 * (2 - 2 * t) - 1)
  exact ⟨mul_nonneg h1 h3, mul_le_one₀ h2 h3 h4⟩

/-- The turning strands of a zigzag stay inside their width. -/
theorem zigSq_lt (t : ℝ) : zigSq t < zigWidth t - 1 / 4 := by
  rcases le_total t (1 / 2) with h | h
  · rw [zigSq_of_le (by linarith), zigWidth_of_le (by linarith)]
    exact cupSq_lt _
  · rw [← zigSq_one_sub, ← zigWidth_one_sub, zigSq_of_le (by linarith),
      zigWidth_of_le (by linarith)]
    exact cupSq_lt _

/-- The straightening of a zigzag is positive on the right. -/
theorem zagFn_pos {a t X : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hX : 1 / 2 + zigWidth t ≤ X) :
    0 < zagFn a t X := by
  have hw := zigWidth_mem t
  have hv := zigSq_lt t
  have h1 : 0 < zigFn t X := by
    have hP : 0 < ((X + 1 / 2) ^ 2 - zigSq t) * (X - zigWidth t) :=
      mul_pos (by nlinarith [hw.1]) (by linarith)
    have hQ : 0 < ((X - 1 / 2) ^ 2 - zigSq t) * (X + zigWidth t) :=
      mul_pos (by nlinarith [hw.1, sq_nonneg (zigWidth t - 1 / 2)]) (by linarith [hw.1])
    have h2 := Real.smoothTransition.nonneg (4 * t - 3 / 2)
    have h3 := Real.smoothTransition.le_one (4 * t - 3 / 2)
    rw [zigFn]
    rcases h2.eq_or_lt with h4 | h4
    · rw [zigCut, ← h4]
      linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h3) hP.le) (mul_pos h4 hQ)
  have h2 : 0 < X - (1 / 2 - t) * zigWidth t := by
    rcases le_total t 0 with ht | ht
    · have : zigWidth t = 0 := by
        rw [zigWidth_of_le (by linarith), cupWidth_of_le (by linarith)]
      rw [this, mul_zero, sub_zero]
      linarith [hw.1]
    · nlinarith [hw.1, hw.2]
  rw [zagFn]
  rcases ha.1.eq_or_lt with h4 | h4
  · rw [← h4]
    linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ha.2) h1.le) (mul_pos h4 h2)

/-- The points of the straightening of a zigzag lie inside its width. -/
theorem abs_lt_of_zagFn_eq_zero {a t X : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (h : zagFn a t X = 0) :
    |X| < 1 / 2 + zigWidth t := by
  rw [abs_lt]
  constructor
  · by_contra h1
    have h2 := zagFn_pos (t := 1 - t) (X := -X) ha (by rw [zigWidth_one_sub]; linarith)
    rw [zagFn_one_sub, h, neg_zero] at h2
    exact h2.false
  · by_contra h1
    exact (zagFn_pos ha (not_lt.1 h1)).ne' h

/-- The lower half of the straightening of a zigzag is regular. -/
theorem fderiv_zagFn_ne_zero_of_le {a t X : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ht : t ≤ 1 / 2)
    (h : zagFn a t X = 0) : fderiv ℝ (fun q : ℝ × ℝ => zagFn a q.1 q.2) (t, X) ≠ 0 := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => zagFn a q.1 q.2) (t, X) :=
    (contDiff_zagFn.comp ((contDiff_const (c := a)).prodMk contDiff_id)).differentiable
      (by simp) _
  have hw := zigWidth_mem t
  set ξ := zigWidth t with hξ
  set v := zigSq t with hv
  have hξ' : cupWidth (2 * t) = ξ := (zigWidth_of_le (by linarith)).symm
  have hv' : cupSq (2 * t) = v := (zigSq_of_le (by linarith)).symm
  -- the derivative along the radius
  have hX : HasDerivAt (fun s : ℝ => zagFn a t (X + s))
      ((1 - a) * (2 * (X + 1 / 2) * (X - ξ) + ((X + 1 / 2) ^ 2 - v)) + a) 0 := by
    have e : (fun s : ℝ => zagFn a t (X + s)) = fun s =>
        (1 - a) * (((X + s + 1 / 2) ^ 2 - v) * (X + s - ξ)) + a * (X + s - (1 / 2 - t) * ξ) :=
      funext fun s => by rw [zagFn, zigFn_of_le (by linarith), hv', hξ']
    have h0 : HasDerivAt (fun s : ℝ => X + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add X
    have h2 := (((((h0.add_const (1 / 2)).fun_pow 2).sub_const v).fun_mul
      (h0.sub_const ξ)).const_mul (1 - a)).fun_add ((h0.sub_const ((1 / 2 - t) * ξ)).const_mul a)
    rw [e]
    refine h2.congr_deriv ?_
    simp only [add_zero]
    ring
  by_cases h1 : (1 - a) * (2 * (X + 1 / 2) * (X - ξ) + ((X + 1 / 2) ^ 2 - v)) + a = 0
  · -- where it vanishes the width is constant
    have hv1 : v ≤ 1 / 4 := hv' ▸ cupSq_le _
    have ht8 : 1 / 8 < t := by
      by_contra ht8
      have hv2 : v ≤ -1 := by
        rw [← hv', cupSq_of_le (by linarith)]
        linarith
      have hQ : 0 < 2 * (X + 1 / 2) * (X - ξ) + ((X + 1 / 2) ^ 2 - v) := by
        nlinarith [sq_nonneg (3 * X + (1 - ξ)), hw.1, hw.2, mul_nonneg hw.1 (sub_nonneg.2 hw.2)]
      rcases ha.1.eq_or_lt with h4 | h4
      · rw [← h4] at h1
        linarith
      · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ha.2) hQ.le) h4).ne' h1
    have hξ1 : ξ = 1 := by rw [← hξ', cupWidth_of_ge (by linarith)]
    have hX1 : X < 1 := by
      by_contra hX1
      have hQ : 0 < 2 * (X + 1 / 2) * (X - ξ) + ((X + 1 / 2) ^ 2 - v) := by
        rw [hξ1]
        nlinarith [not_lt.1 hX1]
      rcases ha.1.eq_or_lt with h4 | h4
      · rw [← h4] at h1
        linarith
      · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ha.2) hQ.le) h4).ne' h1
    have hD : 0 ≤ deriv cupSq (2 * t) := monotone_cupSq.deriv_nonneg
    have hT : HasDerivAt (fun s : ℝ => zagFn a (t + s) X)
        ((1 - a) * (2 * deriv cupSq (2 * t) * (1 - X)) + a) 0 := by
      have e : (fun s : ℝ => zagFn a (t + s) X) =ᶠ[𝓝 0] fun s =>
          (1 - a) * (((X + 1 / 2) ^ 2 - cupSq (2 * (t + s))) * (X - 1)) +
            a * (X - (1 / 2 - (t + s))) := by
        filter_upwards [Ioo_mem_nhds (show 1 / 8 - t < 0 by linarith)
          (show (0 : ℝ) < 5 / 8 - t by linarith)] with s hs
        rw [zagFn, zigFn_of_le (by linarith [hs.2]), zigWidth_of_le (by linarith [hs.2]),
          cupWidth_of_ge (by linarith [hs.1]), mul_one]
      have h0 : HasDerivAt (fun s : ℝ => t + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t
      have hc : HasDerivAt (fun s => cupSq (2 * (t + s))) (deriv cupSq (2 * t) * (2 * 1)) 0 := by
        refine HasDerivAt.comp (h₂ := cupSq) 0 ?_ (h0.const_mul 2)
        rw [add_zero]
        exact (contDiff_cupSq.differentiable (by simp) _).hasDerivAt
      have h2 := (((hc.const_sub ((X + 1 / 2) ^ 2)).mul_const (X - 1)).const_mul (1 - a)).fun_add
        (((h0.const_sub (1 / 2)).const_sub X).const_mul a)
      refine (h2.congr_deriv ?_).congr_of_eventuallyEq e
      ring
    refine fderiv_ne_zero_of_hasDerivAt hd (w := (1, 0)) (by simpa using hT) ?_
    rcases ha.1.eq_or_lt with h4 | h4
    · -- the turning point
      rw [← h4] at h h1 ⊢
      rw [zagFn, zigFn_of_le (by linarith), hv', hξ', hξ1] at h
      have h5 : (X + 1 / 2) ^ 2 - v = 0 := by
        have : ((X + 1 / 2) ^ 2 - v) * (X - 1) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by linarith)
      have h6 : X + 1 / 2 = 0 := by
        rw [hξ1, h5] at h1
        have : (X + 1 / 2) * (X - 1) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by linarith)
      rw [h6] at h5
      have h7 : cupSq (2 * t) = 0 := by rw [hv']; linarith
      rw [eq_half_of_cupSq_eq_zero h7, hasDerivAt_cupSq.deriv]
      intro h8
      linarith
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ha.2)
        (mul_nonneg (mul_nonneg zero_le_two hD) (by linarith))) h4).ne'
  · exact fderiv_ne_zero_of_hasDerivAt hd (w := (0, 1)) (by simpa using hX) h1

/-- The straightening of a zigzag is regular. -/
theorem fderiv_zagFn_ne_zero {a t X : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (h : zagFn a t X = 0) :
    fderiv ℝ (fun q : ℝ × ℝ => zagFn a q.1 q.2) (t, X) ≠ 0 := by
  rcases le_total t (1 / 2) with ht | ht
  · exact fderiv_zagFn_ne_zero_of_le ha ht h
  · have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => zagFn a q.1 q.2 :=
      contDiff_zagFn.comp ((contDiff_const (c := a)).prodMk contDiff_id)
    have h1 := fderiv_zagFn_ne_zero_of_le (t := 1 - t) (X := -X) ha (by linarith)
      (by rw [zagFn_one_sub, h, neg_zero])
    have h2 := fderiv_comp_ne_zero (f := fun q : ℝ × ℝ => zagFn a q.1 q.2) (p := (t, X))
      (φ := fun q : ℝ × ℝ => (1 - q.1, -q.2)) (ψ := fun q : ℝ × ℝ => (1 - q.1, -q.2))
      (hd.differentiable (by simp)) (by fun_prop) (by fun_prop) (fun q => by simp) (by simp) h1
    simp only [zagFn_one_sub] at h2
    rw [fderiv_fun_neg] at h2
    exact neg_ne_zero.1 h2

/-- The smooth transition has its values between `0` and `1`. -/
theorem smoothTransition_mem (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

/-- The straightening of a zigzag, from the zigzag at the parameter `0` to a graph at the parameter
`1`. -/
def zigzag : Block where
  dom := 1
  cod := 1
  width _ t := 2 * (1 / 2 + zigWidth t)
  fn s t x := zagFn (Real.smoothTransition s) t (x - (1 / 2 + zigWidth t))
  contDiff_width := contDiff_const.mul (contDiff_const.add (contDiff_zigWidth.comp contDiff_snd))
  contDiff_fn := by
    have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    exact contDiff_zagFn.comp (h0.prodMk (h1.prodMk
      (h2.sub (contDiff_const.add (contDiff_zigWidth.comp h1)))))
  width_nonneg _ t := by linarith [(zigWidth_mem t).1]
  mem_Ioo s t x h := by
    have := abs_lt.1 (abs_lt_of_zagFn_eq_zero (smoothTransition_mem s) h)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  regular s t x h := by
    have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => zagFn (Real.smoothTransition s) q.1 q.2 :=
      contDiff_zagFn.comp (contDiff_const.prodMk contDiff_id)
    have hw := contDiff_zigWidth.differentiable (by simp)
    refine fderiv_comp_ne_zero (f := fun q : ℝ × ℝ => zagFn (Real.smoothTransition s) q.1 q.2)
      (φ := fun q : ℝ × ℝ => (q.1, q.2 - (1 / 2 + zigWidth q.1)))
      (ψ := fun q : ℝ × ℝ => (q.1, q.2 + (1 / 2 + zigWidth q.1))) (hd.differentiable (by simp))
      (by fun_prop) (by fun_prop) (fun q => by simp) (by simp)
      (fderiv_zagFn_ne_zero (smoothTransition_mem s) h)
  exists_collar := by
    have key : ∀ {a t : ℝ}, a ∈ Icc (0 : ℝ) 1 → t ≤ 1 / 16 → ∀ X, zagFn a t X = 0 ↔ X = 0 := by
      intro a t ha ht X
      have h1 : cupSq (2 * t) ≤ -1 := by
        rw [cupSq_of_le (by linarith)]
        linarith
      rw [zagFn, zigFn_of_le (by linarith), zigWidth_of_le (by linarith),
        cupWidth_of_le (by linarith), mul_zero, sub_zero, ← mul_assoc, ← add_mul,
        mul_eq_zero, or_iff_right]
      have h2 : 1 ≤ (X + 1 / 2) ^ 2 - cupSq (2 * t) := by nlinarith [sq_nonneg (X + 1 / 2)]
      have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 ha.2)
      exact (by linarith : (0 : ℝ) < _).ne'
    have key' : ∀ {a t : ℝ}, a ∈ Icc (0 : ℝ) 1 → 15 / 16 ≤ t → ∀ X, zagFn a t X = 0 ↔ X = 0 := by
      intro a t ha ht X
      have h1 := key (t := 1 - t) ha (by linarith) (-X)
      rwa [zagFn_one_sub, neg_eq_zero, neg_eq_zero] at h1
    have w : ∀ {t : ℝ}, t ≤ 1 / 16 → zigWidth t = 0 := fun {t} ht => by
      rw [zigWidth_of_le (by linarith), cupWidth_of_le (by linarith)]
    have w' : ∀ {t : ℝ}, 15 / 16 ≤ t → zigWidth t = 0 := fun {t} ht => by
      rw [← zigWidth_one_sub, w (by linarith)]
    refine ⟨1 / 16, by norm_num, fun s t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · refine ⟨by simp [w ht.le], fun x => ?_⟩
      rw [key (smoothTransition_mem s) ht.le, w ht.le]
      simp [sub_eq_zero]
    · refine ⟨by simp [w' (show 15 / 16 ≤ t by linarith)], fun x => ?_⟩
      rw [key' (smoothTransition_mem s) (by linarith), w' (by linarith)]
      simp [sub_eq_zero]

/-- The middle of the graph at the end of the straightening stays inside the width. -/
theorem abs_mul_zigWidth_le (t : ℝ) : |(1 / 2 - t) * zigWidth t| ≤ 1 / 2 * zigWidth t := by
  have hw := (zigWidth_mem t).1
  rw [abs_mul, abs_of_nonneg hw]
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩) hw
  · have h0 : ∀ {t : ℝ}, t ≤ 0 → zigWidth t = 0 := fun {t} ht => by
      rw [zigWidth_of_le (by linarith), cupWidth_of_le (by linarith)]
    have : zigWidth t = 0 := by
      rcases not_and_or.1 ht with ht | ht
      · exact h0 (by linarith)
      · rw [← zigWidth_one_sub, h0 (by linarith)]
    rw [this, mul_zero, mul_zero]

/-- A strand that is a graph at the parameter `0` is made vertical. -/
def settle : Block where
  dom := 1
  cod := 1
  width s t := 2 * (1 / 2 + (1 - Real.smoothTransition s) * zigWidth t)
  fn s t x := x - (1 / 2 + (1 - Real.smoothTransition s) * zigWidth t) -
    (1 - Real.smoothTransition s) * ((1 / 2 - t) * zigWidth t)
  contDiff_width := contDiff_const.mul (contDiff_const.add
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (contDiff_zigWidth.comp contDiff_snd)))
  contDiff_fn := by
    have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 1 - Real.smoothTransition p.1 :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    have w := contDiff_zigWidth.comp h1
    exact (h2.sub (contDiff_const.add (h0.mul w))).sub (h0.mul ((contDiff_const.sub h1).mul w))
  width_nonneg s t := by
    have := mul_nonneg (sub_nonneg.2 (smoothTransition_mem s).2) (zigWidth_mem t).1
    linarith
  mem_Ioo s t x h := by
    have h1 := abs_le.1 (abs_mul_zigWidth_le t)
    have h2 := smoothTransition_mem s
    have h3 := (zigWidth_mem t).1
    have h4 := mul_nonneg (sub_nonneg.2 h2.2) h3
    have h5 := mul_le_mul_of_nonneg_left h1.1 (sub_nonneg.2 h2.2)
    have h6 := mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.2 h2.2)
    constructor <;> nlinarith
  regular s t x h := by
    have hw := contDiff_zigWidth.differentiable (by simp)
    refine fderiv_ne_zero_of_hasDerivAt (w := (0, 1)) (d := 1) ?_ ?_ one_ne_zero
    · exact DifferentiableAt.fun_sub (by fun_prop) (by fun_prop)
    · simpa using (((hasDerivAt_id (0 : ℝ)).const_add x).sub_const
        (1 / 2 + (1 - Real.smoothTransition s) * zigWidth t)).sub_const
          ((1 - Real.smoothTransition s) * ((1 / 2 - t) * zigWidth t))
  exists_collar := by
    have w : ∀ {t : ℝ}, t ≤ 1 / 16 → zigWidth t = 0 := fun {t} ht => by
      rw [zigWidth_of_le (by linarith), cupWidth_of_le (by linarith)]
    refine ⟨1 / 16, by norm_num, fun s t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · simp [w ht.le, sub_eq_zero]
    · have : zigWidth t = 0 := by rw [← zigWidth_one_sub, w (by linarith)]
      simp [this, sub_eq_zero]

/-- A piece upside down. -/
def flip (B : Block) : Block where
  dom := B.cod
  cod := B.dom
  width s t := B.width s (1 - t)
  fn s t x := B.fn s (1 - t) x
  contDiff_width := B.contDiff_width.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))
  contDiff_fn := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    exact B.contDiff_fn.comp (contDiff_fst.prodMk ((contDiff_const.sub h1).prodMk h2))
  width_nonneg s t := B.width_nonneg s _
  mem_Ioo s t x := B.mem_Ioo s _ x
  regular s t x h := by
    have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B.fn s q.1 q.2 :=
      B.contDiff_fn.comp (contDiff_const.prodMk contDiff_id)
    exact fderiv_comp_ne_zero (f := fun q : ℝ × ℝ => B.fn s q.1 q.2)
      (φ := fun q : ℝ × ℝ => (1 - q.1, q.2)) (ψ := fun q : ℝ × ℝ => (1 - q.1, q.2))
      (hB.differentiable (by simp)) (by fun_prop) (by fun_prop) (fun q => by simp) (by simp)
      (B.regular s _ x h)
  exists_collar := by
    obtain ⟨ε, hε, h⟩ := B.exists_collar
    exact ⟨ε, hε, fun s t =>
      ⟨fun ht => (h s (1 - t)).2 (by linarith), fun ht => (h s (1 - t)).1 (by linarith)⟩⟩

/-- A piece that is turned upside down looks at the level `t` like the piece at the level `1 - t`.
-/
theorem sameSlice_flip (B : Block) (s t : ℝ) : SameSlice [B.flip] [B] s t s (1 - t) := by
  constructor
  · simp [totalWidth, flip]
  · simp [slice, flip]

/-- The lower half of a zigzag. -/
theorem sameSlice_zigzag_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    SameSlice [zigzag] [cup, strand] 0 t 0 (2 * t) := by
  have hw := zigWidth_of_le (t := t) (by linarith)
  constructor
  · simp only [totalWidth, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zigzag, hw]
    show _ = 2 * cupWidth (2 * t) + (1 + 0)
    ring
  · ext x
    simp only [slice, mem_ofPred_eq, mem_empty_iff_false, or_false]
    show zagFn (Real.smoothTransition 0) t (x - (1 / 2 + zigWidth t)) = 0 ↔
      (x - cupWidth (2 * t)) ^ 2 - cupSq (2 * t) = 0 ∨ x - 2 * cupWidth (2 * t) - 1 / 2 = 0
    rw [Real.smoothTransition.zero, zagFn, sub_zero, one_mul, zero_mul, add_zero,
      zigFn_of_le (by linarith), hw, mul_eq_zero]
    ring_nf

/-- The upper half of a zigzag. -/
theorem sameSlice_zigzag_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) :
    SameSlice [zigzag] [strand, cap] 0 t 0 (2 * t - 1) := by
  have hw : zigWidth t = cupWidth (2 * (1 - t)) := by
    rw [← zigWidth_one_sub, zigWidth_of_le (by linarith)]
  have e : 1 - (2 * t - 1) = 2 * (1 - t) := by ring
  constructor
  · simp only [totalWidth, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zigzag, hw]
    show _ = 1 + (2 * cupWidth (1 - (2 * t - 1)) + 0)
    rw [e]
    ring
  · ext x
    simp only [slice, mem_ofPred_eq, mem_empty_iff_false, or_false]
    show zagFn (Real.smoothTransition 0) t (x - (1 / 2 + zigWidth t)) = 0 ↔
      x - 1 / 2 = 0 ∨ (x - 1 - cupWidth (1 - (2 * t - 1))) ^ 2 - cupSq (1 - (2 * t - 1)) = 0
    rw [← neg_eq_zero, ← zagFn_one_sub, Real.smoothTransition.zero, zagFn, sub_zero, one_mul,
      zero_mul, add_zero, zigFn_of_le (by linarith), hw, e, mul_eq_zero, or_comm]
    refine or_congr ?_ ?_
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linear_combination h

/-- The straightening of a zigzag ends with the graph with which the settling begins. -/
theorem sameSlice_zigzag_one (t : ℝ) : SameSlice [zigzag] [settle] 1 t 0 t := by
  constructor
  · simp [totalWidth, zigzag, settle]
  · ext x
    simp [slice, zigzag, settle, zagFn]

/-- The settling ends with a vertical strand. -/
theorem sameSlice_settle_one (t s' t' : ℝ) : SameSlice [settle] [strand] 1 t s' t' := by
  constructor
  · simp [totalWidth, strand, settle]
  · ext x
    simp [slice, strand, settle]

/-- Pictures that look the same at every level are equal. -/
theorem picture_congr {L L' : List Block} {s s' : ℝ} {n m : ℕ} {hn : (L.map dom).sum = n}
    {hm : (L.map cod).sum = m} {hn' : (L'.map dom).sum = n} {hm' : (L'.map cod).sum = m}
    (h : ∀ t, SameSlice L L' s t s' t) : picture L s hn hm = picture L' s' hn' hm' := by
  refine Picture.ext (ext fun p => ?_)
  show p.re - 1 / 2 ∈ slice L s p.im ↔ p.re - 1 / 2 ∈ slice L' s' p.im
  rw [(h p.im).2]

/-- Vertical strands revolve to a cylinder. -/
theorem surface_picture_strands {n : ℕ} (s : ℝ) (hn : ((List.replicate n strand).map dom).sum = n)
    (hm : ((List.replicate n strand).map cod).sum = n) :
    (picture (List.replicate n strand) s hn hm).surface = .cylinder (roundCurve n) := by
  refine DottedSurface.ext (ext fun q => ?_) rfl
  show ‖q.1‖ - 1 / 2 ∈ slice (List.replicate n strand) s q.2 ↔ q ∈ circles n ×ˢ univ
  rw [mem_slice_replicate_strand]
  simp only [circles, mem_prod, mem_univ, and_true, mem_ofPred_eq]
  exact exists_congr fun i => and_congr_right fun _ => by constructor <;> intro h <;> linarith

/-- If two pieces look the same, then so do they among vertical strands. -/
theorem SameSlice.layer {B B' : Block} {s t s' t' : ℝ} (h : SameSlice [B] [B'] s t s' t')
    (a b : ℕ) : SameSlice (layer a B b) (layer a B' b) s t s' t' :=
  (sameSlice_replicate a _ _ _ _).append (h.append (sameSlice_replicate b _ _ _ _))

/-- A vertical strand among vertical strands is a row of vertical strands. -/
theorem layer_strand (a b : ℕ) : layer a strand b = List.replicate (a + 1 + b) strand := by
  rw [add_assoc, List.replicate_add, List.replicate_add]
  rfl

/-- A strand that turns down is one that turns up upside down. -/
theorem sameSlice_cap (t : ℝ) : SameSlice [cap] [cup] 0 t 0 (1 - t) := ⟨rfl, rfl⟩

/-- A strand that turns up looks like a strand that turns down, upside down. -/
theorem sameSlice_cup (t : ℝ) : SameSlice [cup] [cap] 0 t 0 (1 - t) := by
  have h := sameSlice_cap (1 - t)
  rw [sub_sub_cancel] at h
  exact ⟨h.1.symm, h.2.symm⟩

variable {k : Type*} [CommRing k]

/-- A piece that settles to a vertical strand in two steps is the identity. -/
theorem cls_picture_of_settle (a b : ℕ) {n : ℕ} {B S : Block} (hd : S.dom = B.dom)
    (hc : S.cod = B.cod) (h₁ : ∀ t, SameSlice [B] [S] 1 t 0 t)
    (h₂ : ∀ t, SameSlice [S] [strand] 1 t 0 t) (hn : ((layer a B b).map dom).sum = n)
    (hm : ((layer a B b).map cod).sum = n) (h : a + 1 + b = n) :
    cls k (picture (layer a B b) 0 hn hm).surface =
      cls k (DottedSurface.cylinder (roundCurve n)) := by
  have hn' : ((layer a S b).map dom).sum = n := by rw [← hn, dom_layer, dom_layer, hd]
  have hm' : ((layer a S b).map cod).sum = n := by rw [← hm, cod_layer, cod_layer, hc]
  rw [cls_picture_eq, picture_congr (L' := layer a S b) (hn' := hn') (hm' := hm')
    fun t => (h₁ t).layer a b, cls_picture_eq]
  subst h
  rw [picture_congr (L' := List.replicate (a + 1 + b) strand) (s' := 0) (hn' := by simp [strand])
    (hm' := by simp [strand]) fun t => layer_strand a b ▸ (h₂ t).layer a b, surface_picture_strands]

/-- **The first zigzag.** -/
theorem comp_cup_cap (a b : ℕ) {n m : ℕ} (h₁ : a + 0 + (1 + b) = n) (h₂ : a + 2 + (1 + b) = m)
    (h₃ : a + 1 + 2 + b = m) (h₄ : a + 1 + 0 + b = n) :
    comp _ _ _
        (cls k (picture (layer a cup (1 + b)) 0 ((dom_layer _ _ _).trans h₁)
          ((cod_layer _ _ _).trans h₂)).surface)
        (cls k (picture (layer (a + 1) cap b) 0 ((dom_layer _ _ _).trans h₃)
          ((cod_layer _ _ _).trans h₄)).surface) =
      cls k (DottedSurface.cylinder (roundCurve n)) := by
  have h : a + 1 + b = n := by omega
  rw [comp_picture (L := layer a zigzag b) (s := 0) (hn := (dom_layer _ _ _).trans h)
    (hl := (cod_layer _ _ _).trans h) (fun t ht => ?_) fun t ht => ?_]
  · exact cls_picture_of_settle a b (B := zigzag) (S := settle) rfl rfl sameSlice_zigzag_one
      (fun t => sameSlice_settle_one t _ _) _ _ h
  · have h := (sameSlice_replicate a 0 t 0 (2 * t)).append
      ((sameSlice_zigzag_of_le ht).append (sameSlice_replicate b 0 t 0 (2 * t)))
    simpa [layer, add_comm 1 b, List.replicate_succ] using h
  · have h := (sameSlice_replicate a 0 t 0 (2 * t - 1)).append
      ((sameSlice_zigzag_of_ge ht).append (sameSlice_replicate b 0 t 0 (2 * t - 1)))
    simpa [layer, List.replicate_succ'] using h

/-- **The second zigzag.** -/
theorem comp_cup_cap' (a b : ℕ) {n m : ℕ} (h₁ : a + 1 + 0 + b = n) (h₂ : a + 1 + 2 + b = m)
    (h₃ : a + 2 + (1 + b) = m) (h₄ : a + 0 + (1 + b) = n) :
    comp _ _ _
        (cls k (picture (layer (a + 1) cup b) 0 ((dom_layer _ _ _).trans h₁)
          ((cod_layer _ _ _).trans h₂)).surface)
        (cls k (picture (layer a cap (1 + b)) 0 ((dom_layer _ _ _).trans h₃)
          ((cod_layer _ _ _).trans h₄)).surface) =
      cls k (DottedSurface.cylinder (roundCurve n)) := by
  have h : a + 1 + b = n := by omega
  rw [comp_picture (L := layer a zigzag.flip b) (s := 0) (hn := (dom_layer _ _ _).trans h)
    (hl := (cod_layer _ _ _).trans h) (fun t ht => ?_) fun t ht => ?_]
  · refine cls_picture_of_settle a b (B := zigzag.flip) (S := settle.flip) rfl rfl (fun t => ?_)
      (fun t => ?_) _ _ h
    · have h := (sameSlice_flip settle 0 t)
      exact (sameSlice_flip zigzag 1 t).trans ((sameSlice_zigzag_one (1 - t)).trans
        ⟨h.1.symm, h.2.symm⟩)
    · exact (sameSlice_flip settle 1 t).trans (sameSlice_settle_one (1 - t) _ _)
  · have hc := sameSlice_cap (2 * (1 - t) - 1)
    rw [show 1 - (2 * (1 - t) - 1) = 2 * t by ring] at hc
    have h := (sameSlice_replicate a 0 t 0 (2 * t)).append (((sameSlice_flip zigzag 0 t).trans
      ((sameSlice_zigzag_of_ge (t := 1 - t) (by linarith)).trans
        ((sameSlice_replicate 1 0 _ 0 (2 * t)).append hc))).append
          (sameSlice_replicate b 0 t 0 (2 * t)))
    simpa [layer, List.replicate_succ'] using h
  · have hc := sameSlice_cup (2 * (1 - t))
    rw [show 1 - 2 * (1 - t) = 2 * t - 1 by ring] at hc
    have h := (sameSlice_replicate a 0 t 0 (2 * t - 1)).append (((sameSlice_flip zigzag 0 t).trans
      ((sameSlice_zigzag_of_le (t := 1 - t) (by linarith)).trans
        (hc.append (sameSlice_replicate 1 0 _ 0 (2 * t - 1))))).append
          (sameSlice_replicate b 0 t 0 (2 * t - 1)))
    simpa [layer, add_comm 1 b, List.replicate_succ] using h

end Block

end FurtherNotions.AnnularCobordism
