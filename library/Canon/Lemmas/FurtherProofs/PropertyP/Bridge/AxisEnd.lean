/-
Joined surfaces in the ring along a third axis.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MovedRing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetRegular

/-!
# Joined surfaces along a third axis

The holes `smoothHole` and `foldHole` of the ring are two ways to join the same surfaces.  They are
moved, and the ball is turned by a quarter turn, until both are functions of `z ^ 2` and `x`, where
`x` is the logarithm of the modulus of `q.1` and `z` is `q.2`.

## Main definitions

* `FurtherProofs.PropertyP.tiltTurn`: the quarter turn, cut off near the boundary.
* `FurtherProofs.PropertyP.axisEnd`: the new holes.

## Main results

* `FurtherProofs.PropertyP.axisEnd_eq`: the new holes in the inner part of the ring.
* `FurtherProofs.PropertyP.exists_isRingIsomorphism_smoothRing`,
  `FurtherProofs.PropertyP.exists_isRingIsomorphism_foldRing`: the coverings stay the same.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.PropertyP

theorem sq_norm_eq_add (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- A quarter turn of the ball, cut off near the boundary. -/
def tiltTurn (t : ℝ) (v : ℝ × ℂ) : ℝ × ℂ :=
  let φ := t * (Real.pi / 2 * Real.smoothTransition (4 - ballHeight v))
  (v.1 * Real.cos φ + v.2.re * Real.sin φ, ⟨v.2.re * Real.cos φ - v.1 * Real.sin φ, v.2.im⟩)

theorem ballHeight_tiltTurn (t : ℝ) (v : ℝ × ℂ) : ballHeight (tiltTurn t v) = ballHeight v := by
  rw [tiltTurn]
  generalize t * (Real.pi / 2 * Real.smoothTransition (4 - ballHeight v)) = φ
  simp only [ballHeight, sq_norm_eq_add]
  linear_combination (v.1 ^ 2 + v.2.re ^ 2) * Real.sin_sq_add_cos_sq φ

theorem tiltTurn_neg_tiltTurn (t : ℝ) (v : ℝ × ℂ) : tiltTurn (-t) (tiltTurn t v) = v := by
  have h := ballHeight_tiltTurn t v
  rw [tiltTurn, h]
  have h1 := Real.sin_sq_add_cos_sq (t * (Real.pi / 2 * Real.smoothTransition (4 - ballHeight v)))
  simp only [tiltTurn, neg_mul, Real.cos_neg, Real.sin_neg]
  refine Prod.ext ?_ (Complex.ext ?_ rfl)
  · linear_combination v.1 * h1
  · linear_combination v.2.re * h1

theorem isBallIsotopy_tiltTurn : IsBallIsotopy tiltTurn fun t => tiltTurn (-t) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => tiltTurn p.1 p.2 := by
    have h0 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.1 := contDiff_snd.fst
    have h2 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.re :=
      Complex.reCLM.contDiff.comp contDiff_snd.snd
    have h3 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.im :=
      Complex.imCLM.contDiff.comp contDiff_snd.snd
    have h4 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) =>
        q.1 * (Real.pi / 2 * Real.smoothTransition (4 - ballHeight q.2)) :=
      contDiff_fst.mul (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub ((h0.pow 2).add (contDiff_snd.snd.norm_sq ℝ)))))
    exact ((h0.mul h4.cos).add (h2.mul h4.sin)).prodMk (Complex.equivRealProdCLM.symm.contDiff.comp
      (((h2.mul h4.cos).sub (h0.mul h4.sin)).prodMk h3))
  refine ⟨h1, h1.comp (contDiff_fst.neg.prodMk contDiff_snd), fun v => ?_, tiltTurn_neg_tiltTurn,
    fun t v => ?_, fun t v hv => ?_⟩
  · simp [tiltTurn]
  · simpa using tiltTurn_neg_tiltTurn (-t) v
  · simp [tiltTurn, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hv)]

theorem tiltTurn_neg_one {v : ℝ × ℂ} (hv : ballHeight v ≤ 3) :
    tiltTurn (-1) v = (-v.2.re, ⟨v.1, v.2.im⟩) := by
  rw [tiltTurn, Real.smoothTransition.one_of_one_le (by linarith)]
  simp

/-- The function by which the sheets are joined at the time `t`. -/
def axisBump (t : ℝ) (v : ℝ × ℂ) : ℝ :=
  (1 - t) * Real.smoothTransition (2 - v.1 ^ 2 - ‖v.2‖ ^ 2) +
    t * (Real.smoothTransition (2 - 16 * v.2.re ^ 2) *
      Real.smoothTransition (8 - 4 * (v.1 ^ 2 + v.2.im ^ 2)))

/-- The joined sheets at the time `t`. -/
def axisHole (ε t : ℝ) (v : ℝ × ℂ) : ℂ :=
  ⟨v.1 ^ 2 - v.2.im ^ 2 - ε * axisBump t v / 2,
    4 * v.2.re - 2 * t * Real.smoothTransition (5 - 2 * (v.1 ^ 2 + v.2.im ^ 2)) * (v.1 * v.2.im)⟩

theorem contDiff_axisBump : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => axisBump q.1 q.2 := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.1 := contDiff_snd.fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.re :=
    Complex.reCLM.contDiff.comp contDiff_snd.snd
  have h3 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.im :=
    Complex.imCLM.contDiff.comp contDiff_snd.snd
  have h4 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => ‖q.2.2‖ ^ 2 := contDiff_snd.snd.norm_sq ℝ
  have hσ {f : ℝ × (ℝ × ℂ) → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun q => Real.smoothTransition (f q) := Real.smoothTransition.contDiff.comp hf
  exact ((contDiff_const.sub contDiff_fst).mul (hσ ((contDiff_const.sub (h0.pow 2)).sub h4))).add
    (contDiff_fst.mul ((hσ (contDiff_const.sub (contDiff_const.mul (h2.pow 2)))).mul
      (hσ (contDiff_const.sub (contDiff_const.mul ((h0.pow 2).add (h3.pow 2)))))))

theorem contDiff_axisHole (ε : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => axisHole ε q.1 q.2 := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.1 := contDiff_snd.fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.re :=
    Complex.reCLM.contDiff.comp contDiff_snd.snd
  have h3 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.im :=
    Complex.imCLM.contDiff.comp contDiff_snd.snd
  have hσ {f : ℝ × (ℝ × ℂ) → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun q => Real.smoothTransition (f q) := Real.smoothTransition.contDiff.comp hf
  exact Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk
    (((h0.pow 2).sub (h3.pow 2)).sub ((contDiff_const.mul contDiff_axisBump).div_const 2))
    ((contDiff_const.mul h2).sub (((contDiff_const.mul contDiff_fst).mul (hσ (contDiff_const.sub
      (contDiff_const.mul ((h0.pow 2).add (h3.pow 2)))))).mul (h0.mul h3))))

theorem axisBump_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : ℝ × ℂ) : 0 ≤ axisBump t v :=
  add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (Real.smoothTransition.nonneg _)) (mul_nonneg ht.1
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)))

theorem axisBump_eq_zero {t : ℝ} {v : ℝ × ℂ} (h : 2 ≤ v.1 ^ 2 + v.2.im ^ 2) :
    axisBump t v = 0 := by
  rw [axisBump, Real.smoothTransition.zero_of_nonpos,
    Real.smoothTransition.zero_of_nonpos (x := 8 - _)]
  · ring
  · linarith
  · rw [sq_norm_eq_add]
    nlinarith [sq_nonneg v.2.re]

/-- A curve on which the second part of the function is zero. -/
private def axisCurve (t x s r : ℝ) : ℝ × ℂ :=
  (r * x, ⟨t * Real.smoothTransition (5 - 2 * ((r * x) ^ 2 + s ^ 2)) * (r * x * s) / 2, s⟩)

private theorem antitoneOn_axisBump {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x s : ℝ) :
    AntitoneOn (fun r => axisBump t (axisCurve t x s r)) (Ici 0) := by
  intro r hr r' hr' h
  have h1 : (r * x) ^ 2 ≤ (r' * x) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h 2) (sq_nonneg x)
  rcases le_or_gt 2 ((r' * x) ^ 2 + s ^ 2) with h2 | h2
  · exact (axisBump_eq_zero (v := axisCurve t x s r') h2).trans_le (axisBump_nonneg ht _)
  · have h3 (r : ℝ) (hr : (r * x) ^ 2 + s ^ 2 < 2) :
        (axisCurve t x s r).2.re = t * (r * x * s) / 2 := by
      simp only [axisCurve]
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    have h4 := h3 r (by linarith)
    have h5 := h3 r' h2
    have h6 : (t * (r * x * s) / 2) ^ 2 ≤ (t * (r' * x * s) / 2) ^ 2 := by
      have h7 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (t * s / 2))
      nlinarith
    simp only [axisBump, sq_norm_eq_add, h4, h5]
    simp only [axisCurve]
    have hm := Real.smoothTransition.monotone
    have h7 := Real.smoothTransition.nonneg
    exact add_le_add (mul_le_mul_of_nonneg_left (hm (by linarith)) (sub_nonneg.2 ht.2))
      (mul_le_mul_of_nonneg_left (mul_le_mul (hm (by linarith)) (hm (by linarith)) (h7 _) (h7 _))
        ht.1)

private theorem surjective_fderiv_axisHole_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : ℝ × ℂ}
    (h : axisHole 1 t v = 0) : Function.Surjective (fderiv ℝ (axisHole 1 t) v) := by
  have hd : ContDiff ℝ ∞ (axisHole 1 t) := (contDiff_axisHole 1).comp (contDiff_prodMk_right t)
  have hv : axisCurve t v.1 v.2.im 1 = v := by
    have h1 := congrArg Complex.im h
    simp only [axisHole, Complex.zero_im] at h1
    refine Prod.ext (one_mul _) (Complex.ext ?_ rfl)
    simp only [axisCurve, one_mul]
    linarith
  have h0 : v.1 ^ 2 - v.2.im ^ 2 - 1 * axisBump t v / 2 = 0 := congrArg Complex.re h
  have hx : 0 < v.1 ^ 2 := by
    refine (sq_nonneg _).lt_of_ne fun h1 => ?_
    have h2 := axisBump_nonneg ht v
    have h3 : v.2.im = 0 := by nlinarith [sq_nonneg v.2.im]
    have h4 : v.1 = 0 := by nlinarith
    have h5 : v = 0 := by
      rw [← hv, h3, h4]
      simp [axisCurve, Prod.ext_iff, Complex.ext_iff]
    rw [h5] at h0
    norm_num [axisBump, Real.smoothTransition.one_of_one_le] at h0
  have hc : ContDiff ℝ ∞ (axisCurve t v.1 v.2.im) := by
    have h1 : ContDiff ℝ ∞ fun r : ℝ => r * v.1 := contDiff_id.mul contDiff_const
    exact h1.prodMk (Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk
      (((contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub
        (contDiff_const.mul ((h1.pow 2).add contDiff_const))))).mul
          (h1.mul contDiff_const)).div_const 2) contDiff_const))
  have hB : ContDiff ℝ ∞ fun r => axisBump t (axisCurve t v.1 v.2.im r) :=
    contDiff_axisBump.comp (contDiff_const.prodMk hc)
  set B := fun r => axisBump t (axisCurve t v.1 v.2.im r)
  have hB1 := (hB.differentiable (by simp) 1).hasDerivAt
  have hB0 : deriv B 1 ≤ 0 := by
    have h1 := (antitoneOn_axisBump ht v.1 v.2.im).derivWithin_nonpos (x := 1)
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds zero_lt_one)] at h1
  -- along the curve
  have h1 : HasDerivAt (fun r : ℝ => (r * v.1) ^ 2 - v.2.im ^ 2 - 1 * B r / 2)
      (2 * v.1 ^ 2 - deriv B 1 / 2) 1 :=
    (((((hasDerivAt_id (1 : ℝ)).mul_const v.1).pow 2).sub_const (v.2.im ^ 2)).sub
      ((hB1.const_mul 1).div_const 2)).congr_deriv (by simp; ring)
  have h2 : fderiv ℝ (axisHole 1 t) v (deriv (axisCurve t v.1 v.2.im) 1) =
      ((2 * v.1 ^ 2 - deriv B 1 / 2 : ℝ) : ℂ) := by
    have h3 := (hd.differentiable (by simp) (axisCurve t v.1 v.2.im 1)).hasFDerivAt.comp_hasDerivAt
      1 (hc.differentiable (by simp) 1).hasDerivAt
    rw [hv] at h3
    refine h3.unique (h1.ofReal_comp.congr_of_eventuallyEq (.of_forall fun r => ?_))
    refine Complex.ext rfl ?_
    simp only [Function.comp_apply, axisHole, axisCurve, Complex.ofReal_im]
    ring
  -- along the axis
  have h3 : (fderiv ℝ (axisHole 1 t) v (0, 1)).im = 4 := by
    have h3 : HasDerivAt (fun r : ℝ => v + r • ((0, 1) : ℝ × ℂ)) (0, 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add v).congr_deriv (one_smul ℝ _)
    have h4 := (hd.differentiable (by simp) (v + (0 : ℝ) • ((0, 1) : ℝ × ℂ))).hasFDerivAt
    rw [zero_smul, add_zero] at h4
    have h5 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h4.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp))
    refine h5.unique (((((hasDerivAt_id (0 : ℝ)).const_mul 4).const_add
      (axisHole 1 t v).im).congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_deriv
        (by norm_num))
    simp [axisHole]
    ring
  refine surjective_of_im_ne_zero (fderiv ℝ (axisHole 1 t) v).toLinearMap (u := (0, 1))
    (v := deriv (axisCurve t v.1 v.2.im) 1) ?_
  show (fderiv ℝ (axisHole 1 t) v (0, 1) * (starRingEnd ℂ) (fderiv ℝ (axisHole 1 t) v _)).im ≠ 0
  rw [h2, Complex.conj_ofReal, Complex.im_mul_ofReal, h3]
  exact mul_ne_zero four_ne_zero (by linarith)

/-- Zero is a regular value. -/
theorem surjective_fderiv_axisHole {ε t : ℝ} (hε : ε = 1 ∨ ε = -1) (ht : t ∈ Icc (0 : ℝ) 1)
    {v : ℝ × ℂ} (h : axisHole ε t v = 0) : Function.Surjective (fderiv ℝ (axisHole ε t) v) := by
  rcases hε with rfl | rfl
  · exact surjective_fderiv_axisHole_one ht h
  let σ : ℝ × ℂ →L[ℝ] ℝ × ℂ := (Complex.imCLM ∘L .snd ℝ ℝ ℂ).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
      (Complex.reCLM ∘L .snd ℝ ℝ ℂ).prod (.fst ℝ ℝ ℂ))
  have hσ (v : ℝ × ℂ) : σ v = (v.2.im, ⟨v.2.re, v.1⟩) := rfl
  have h1 : axisHole (-1) t = fun v => -(starRingEnd ℂ) (axisHole 1 t (σ v)) := funext fun v => by
    have h2 : axisBump t (v.2.im, ⟨v.2.re, v.1⟩) = axisBump t v := by
      simp only [axisBump, sq_norm_eq_add]
      ring_nf
    refine Complex.ext ?_ ?_
    · simp only [axisHole, hσ, h2, Complex.neg_re, Complex.conj_re]
      ring
    · simp only [axisHole, hσ, Complex.neg_im, Complex.conj_im]
      ring_nf
  have h0 : axisHole 1 t (σ v) = 0 := by
    rw [h1] at h
    simpa using h
  have h2 : HasFDerivAt (axisHole 1 t) (fderiv ℝ (axisHole 1 t) (σ v)) (σ v) :=
    (((contDiff_axisHole 1).comp (contDiff_prodMk_right t)).differentiable (by simp) _).hasFDerivAt
  have h3 := (-Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp v
    (h2.comp v σ.hasFDerivAt)
  rw [h1, show (fun v => -(starRingEnd ℂ) (axisHole 1 t (σ v))) =
    (-Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) ∘ axisHole 1 t ∘ σ from rfl, h3.fderiv]
  intro w
  obtain ⟨y, hy⟩ := surjective_fderiv_axisHole_one ht h0 (-(starRingEnd ℂ) w)
  refine ⟨σ y, ?_⟩
  have h4 : σ (σ y) = y := rfl
  simp [h4, hy]

/-- Outside a ball the zeros do not move. -/
theorem axisHole_eq_zero {ε r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {v : ℝ × ℂ} (hv : 3 < ballHeight v)
    (h : axisHole ε r v = 0) (t : ℝ) : axisHole ε t v = 0 := by
  have h1 := congrArg Complex.im h
  simp only [axisHole, Complex.zero_im] at h1
  have h2 : 5 / 2 ≤ v.1 ^ 2 + v.2.im ^ 2 := by
    by_contra! h2
    have h3 := Real.smoothTransition.nonneg (5 - 2 * (v.1 ^ 2 + v.2.im ^ 2))
    have h4 := Real.smoothTransition.le_one (5 - 2 * (v.1 ^ 2 + v.2.im ^ 2))
    set κ := Real.smoothTransition (5 - 2 * (v.1 ^ 2 + v.2.im ^ 2))
    have h5 : 0 ≤ r * κ := mul_nonneg hr.1 h3
    have h6 : r * κ ≤ 1 := mul_le_one₀ hr.2 h3 h4
    have h7 : v.2.re = (r * κ) * (v.1 * v.2.im) / 2 := by linarith
    have h8 : v.2.re ^ 2 ≤ (v.1 * v.2.im) ^ 2 / 4 := by
      rw [h7]
      nlinarith [sq_nonneg (v.1 * v.2.im), mul_nonneg h5 (sub_nonneg.2 h6)]
    have h9 : ballHeight v = v.1 ^ 2 + (v.2.re ^ 2 + v.2.im ^ 2) := by
      rw [ballHeight, sq_norm_eq_add]
    nlinarith [sq_nonneg (v.1 ^ 2 - v.2.im ^ 2), sq_nonneg v.1, sq_nonneg v.2.im]
  have h3 : Real.smoothTransition (5 - 2 * (v.1 ^ 2 + v.2.im ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h4 (t : ℝ) : axisBump t v = 0 := axisBump_eq_zero (by linarith)
  have h5 (t : ℝ) : axisHole ε t v = axisHole ε r v := by
    simp only [axisHole, h3, h4, mul_zero, zero_mul]
  rw [h5, h]

variable {W : Type*} [TopologicalSpace W] {U : Set W} {τ u s : W → ℝ}

/-- A sum of two squares is a square times a function which is linear in `u`. -/
theorem isSquareTimes_sq_add_sq (hτ : ContinuousOn τ U) (hu : ContinuousOn u U)
    (hs : ContinuousOn s U) (hτ0 : ∀ w ∈ U, 0 ≤ τ w) (h : ∀ w ∈ U, u w = 0 → τ w ^ 2 ≠ s w ^ 2) :
    IsSquareTimes U (fun w => (⟨τ w ^ 2 - s w ^ 2, 4 * u w⟩ : ℂ))
      fun w => (τ w : ℂ) ^ 2 + (⟨u w, s w⟩ : ℂ) ^ 2 := by
  have hmk {V : Type _} [TopologicalSpace V] {A : Set V} {a b : V → ℝ} (ha : ContinuousOn a A)
      (hb : ContinuousOn b A) : ContinuousOn (fun v => (⟨a v, b v⟩ : ℂ)) A :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (ha.prodMk hb)
  have h1 : IsSquareTimes U (fun w => (⟨τ w ^ 2 - s w ^ 2, 4 * u w⟩ : ℂ))
      fun w => ⟨τ w ^ 2 - s w ^ 2 - u w ^ 2, 2 * u w * τ w⟩ := by
    have h2 := IsSquareTimes.of_homotopy (U := U) (K := fun p => (⟨τ p.2 ^ 2 - s p.2 ^ 2 -
      p.1 * u p.2 ^ 2, 2 * u p.2 * (2 * (1 - p.1) + p.1 * τ p.2)⟩ : ℂ)) ?_ fun t ht w hw h0 => ?_
    · convert h2 using 2 with w w
      · exact Complex.ext (by ring) (by ring)
      · exact Complex.ext (by ring) (by ring)
    · have h3 {f : W → ℝ} (hf : ContinuousOn f U) :
          ContinuousOn (fun p : ℝ × W => f p.2) (Icc 0 1 ×ˢ U) :=
        hf.comp continuousOn_snd fun p hp => hp.2
      have h4 := h3 hτ
      have h5 := h3 hu
      have h6 := h3 hs
      exact hmk (by fun_prop) (by fun_prop)
    · obtain ⟨h3, h4⟩ := Complex.ext_iff.1 h0
      have h5 := hτ0 w hw
      have h6 := h w hw
      simp only [Complex.zero_re, Complex.zero_im] at h3 h4
      by_cases h7 : u w = 0
      · exact h6 h7 (by rw [h7] at h3; linarith)
      · have h8 : 2 * (1 - t) + t * τ w = 0 := by simpa [h7] using h4
        have h9 : t = 1 := by nlinarith [ht.1, ht.2, mul_nonneg ht.1 h5]
        subst h9
        have h10 : τ w = 0 := by linarith
        exact h7 (by nlinarith [sq_nonneg (s w), sq_nonneg (u w)])
  have h0 : ∀ w ∈ U, (⟨τ w + s w, u w⟩ : ℂ) ≠ 0 := fun w hw h0 => by
    have h2 : τ w + s w = 0 := congrArg Complex.re h0
    exact h w hw (congrArg Complex.im h0) (by linear_combination (τ w - s w) * h2)
  refine h1.trans ⟨fun w => (⟨τ w + s w, -u w⟩ : ℂ) / ‖(⟨τ w + s w, u w⟩ : ℂ)‖, (hmk (hτ.add hs)
    hu.neg).div (Complex.continuous_ofReal.comp_continuousOn (hmk (hτ.add hs) hu).norm)
      fun w hw => by simpa using h0 w hw, fun w hw => ⟨div_ne_zero (fun h2 => h0 w hw ?_)
        (by simpa using h0 w hw), ?_⟩⟩
  · obtain ⟨h3, h4⟩ := Complex.ext_iff.1 h2
    exact Complex.ext h3 (neg_eq_zero.1 h4)
  · have h2 := Complex.mul_conj' (⟨τ w + s w, u w⟩ : ℂ)
    have h3 : (starRingEnd ℂ) (⟨τ w + s w, u w⟩ : ℂ) = ⟨τ w + s w, -u w⟩ := rfl
    rw [h3] at h2
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (by simpa using h0 w hw), ← h2]
    refine Complex.ext ?_ ?_ <;> simp [pow_two] <;> ring

/-- The joined sheets in the ring at the time `t`. -/
def axisRing (ε t : ℝ) : RingHole :=
  .ofBall (axisHole ε t) ((contDiff_axisHole ε).comp (contDiff_prodMk_right t))

theorem axisRing_zero (ε : ℝ) (q : ℂ × ℂ) : axisRing ε 0 q =
    ⟨Real.log ‖q.1‖ ^ 2 - q.2.im ^ 2 - ε * ringBump q / 2, 4 * q.2.re⟩ := by
  refine Complex.ext ?_ ?_ <;>
    simp [axisRing, RingHole.ofBall, axisHole, axisBump, ballPoint, ringBump]

theorem ringBump_nonneg (q : ℂ × ℂ) : 0 ≤ ringBump q := Real.smoothTransition.nonneg _

theorem isSquareTimes_smoothRing : IsSquareTimes smoothRing.part smoothRing (axisRing (-1) 0) := by
  have hb (q : ℂ × ℂ) : √(Real.log ‖q.1‖ ^ 2 + ringBump q / 2) ^ 2 =
      Real.log ‖q.1‖ ^ 2 + ringBump q / 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg (ringBump_nonneg q) zero_le_two))
  have hF (q : ℂ × ℂ) : smoothHole q = (√(Real.log ‖q.1‖ ^ 2 + ringBump q / 2) : ℂ) ^ 2 +
      (⟨q.2.re, q.2.im⟩ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, hb, smoothHole]
    push_cast
    ring
  have h1 := isSquareTimes_sq_add_sq (U := (smoothRing.part : Set (ℂ × ℂ)))
    (τ := fun q => √(Real.log ‖q.1‖ ^ 2 + ringBump q / 2)) (u := fun q => q.2.re)
    (s := fun q => q.2.im) (((contDiffOn_log_norm.continuousOn.pow 2).add
      (contDiffOn_ringBump.continuousOn.div_const 2)).sqrt.mono fun q hq => hq.1.1) (by fun_prop)
    (by fun_prop) (fun q _ => Real.sqrt_nonneg _) fun q hq hu h0 => hq.2 (by
      show smoothHole q = 0
      rw [hF, ← Complex.ofReal_pow, h0, hu]
      exact Complex.ext (by simp [sq]) (by simp [sq]))
  refine IsSquareTimes.symm ?_
  convert h1 using 2 with q q
  · rw [hb, axisRing_zero]
    exact Complex.ext (by ring) rfl
  · exact hF q

theorem isSquareTimes_foldRing : IsSquareTimes foldRing.part foldRing (axisRing 1 0) := by
  have hb (q : ℂ × ℂ) : √(q.2.im ^ 2 + ringBump q / 2) ^ 2 = q.2.im ^ 2 + ringBump q / 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg (ringBump_nonneg q) zero_le_two))
  have hF (q : ℂ × ℂ) : foldHole q = (√(q.2.im ^ 2 + ringBump q / 2) : ℂ) ^ 2 +
      (⟨-q.2.re, Real.log ‖q.1‖⟩ : ℂ) ^ 2 := by
    have h1 : (‖q.2‖ : ℂ) ^ 2 = ((q.2.re ^ 2 + q.2.im ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, sq_norm_eq_add]
    rw [← Complex.ofReal_pow, hb, foldHole, h1]
    refine Complex.ext ?_ ?_ <;> simp [sq] <;> ring
  have h1 := isSquareTimes_sq_add_sq (U := (foldRing.part : Set (ℂ × ℂ)))
    (τ := fun q => √(q.2.im ^ 2 + ringBump q / 2)) (u := fun q => -q.2.re)
    (s := fun q => Real.log ‖q.1‖) ?_ (by fun_prop) (contDiffOn_log_norm.continuousOn.mono
      fun q hq => hq.1.1) (fun q _ => Real.sqrt_nonneg _) fun q hq hu h0 => hq.2 (by
        show foldHole q = 0
        rw [hF, ← Complex.ofReal_pow, h0, hu]
        exact Complex.ext (by simp [sq]) (by simp [sq]))
  · refine IsSquareTimes.symm ((IsSquareTimes.const_mul _ _ (c := -1) (by norm_num)).trans ?_)
    convert h1 using 2 with q q
    · rw [hb, axisRing_zero]
      exact Complex.ext (by simp; ring) (by simp)
    · exact hF q
  · exact ((ContinuousOn.pow (by fun_prop) 2).add
      ((contDiffOn_ringBump.continuousOn.mono fun q hq => hq.1.1).div_const 2)).sqrt

/-- The joined sheets after the quarter turn. -/
def axisEnd (ε : ℝ) : RingHole :=
  .ofBall (fun v => axisHole ε 1 (tiltTurn (-1) v)) (((contDiff_axisHole ε).comp
    (contDiff_prodMk_right 1)).comp (isBallIsotopy_tiltTurn.contDiff_inverse.comp
      (contDiff_prodMk_right 1)))

/-- The coefficient of the third axis. -/
def axisCoeff (ε y : ℝ) : ℂ := ⟨-ε * Real.smoothTransition (2 - 16 * y ^ 2) / 2, 4 * y⟩

theorem axisEnd_eq_of_le {ε : ℝ} {q : ℂ × ℂ} (h : Real.log ‖q.1‖ ^ 2 ≤ 1) (h' : ‖q.2‖ ^ 2 ≤ 2) :
    axisEnd ε q = q.2 ^ 2 + ⟨-ε * (Real.smoothTransition (2 - 16 * Real.log ‖q.1‖ ^ 2) *
      Real.smoothTransition (8 - 4 * ‖q.2‖ ^ 2)) / 2, 4 * Real.log ‖q.1‖⟩ := by
  have h1 : ballHeight (ballPoint q) ≤ 3 := (add_le_add h h').trans (by norm_num)
  show axisHole ε 1 (tiltTurn (-1) (ballPoint q)) = _
  rw [tiltTurn_neg_one h1]
  have h2 := sq_norm_eq_add q.2
  refine Complex.ext ?_ ?_
  · simp only [axisHole, axisBump, ballPoint, h2, Complex.add_re, sq, Complex.mul_re]
    ring_nf
  · simp only [axisHole, ballPoint, neg_sq]
    rw [← h2, Real.smoothTransition.one_of_one_le (by linarith)]
    simp only [Complex.add_im, sq, Complex.mul_im]
    ring

theorem axisEnd_eq {ε : ℝ} {q : ℂ × ℂ} (h : Real.log ‖q.1‖ ^ 2 ≤ 1) (h' : ‖q.2‖ ^ 2 ≤ 7 / 4) :
    axisEnd ε q = q.2 ^ 2 + axisCoeff ε (Real.log ‖q.1‖) := by
  rw [axisEnd_eq_of_le h (by linarith), Real.smoothTransition.one_of_one_le (x := 8 - _)
    (by linarith), mul_one, axisCoeff]

theorem exists_isRingIsomorphism_axisEnd {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (m : ℕ) :
    ∃ α : (axisRing ε 0).piece m → (axisEnd ε).piece m,
      IsRingIsomorphism ((axisRing ε 0).base m) ((axisEnd ε).base m) α := by
  obtain ⟨α, hα⟩ := RingHole.exists_isRingIsomorphism_of_path (F := axisRing ε 0)
    (G := axisRing ε 1) m (contDiff_axisHole ε) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun t ht v => surjective_fderiv_axisHole hε ht)
    fun v hv s hs t _ h => axisHole_eq_zero hs hv h t
  have h1 {q : ℂ × ℂ} (hq : q ∈ ring 3) :
      axisEnd ε (ringLift (tiltTurn 1) q) = axisRing ε 1 q :=
    congrArg (axisHole ε 1) ((congrArg (tiltTurn (-1)) (ballPoint_ringLift _ hq.1)).trans
      (tiltTurn_neg_tiltTurn 1 _))
  obtain ⟨β, hβ, -⟩ := isBallIsotopy_tiltTurn.exists_isRingIsomorphism m (F := axisRing ε 1)
    (G := axisEnd ε) ⟨1, continuousOn_const, fun q hq => ⟨one_ne_zero, (h1 hq.1).trans (by simp)⟩⟩
    fun q hq h => (h1 hq).trans h
  exact ⟨_, hβ.comp hα⟩

theorem exists_isRingIsomorphism_smoothRing (m : ℕ) :
    ∃ α : smoothRing.piece m → (axisEnd (-1)).piece m,
      IsRingIsomorphism (smoothRing.base m) ((axisEnd (-1)).base m) α := by
  have h0 (q : ℂ × ℂ) (h : smoothHole q = 0) : axisRing (-1) 0 q = 0 := by
    have h1 : smoothHole q = ⟨q.2.re ^ 2 - q.2.im ^ 2 + Real.log ‖q.1‖ ^ 2 + ringBump q / 2,
        2 * q.2.re * q.2.im⟩ := by
      refine Complex.ext ?_ ?_ <;> simp [smoothHole, sq]
      ring
    obtain ⟨h2, h3⟩ := Complex.ext_iff.1 (h1.symm.trans h)
    simp only [Complex.zero_re, Complex.zero_im] at h2 h3
    have h4 : q.2.re = 0 := by
      by_contra h4
      have h5 : q.2.im = 0 := by simpa [h4] using h3
      nlinarith [ringBump_nonneg q, sq_nonneg (Real.log ‖q.1‖), pow_pos (abs_pos.2 h4) 2,
        sq_abs q.2.re]
    rw [axisRing_zero]
    refine Complex.ext ?_ (by simp [h4])
    simp only [Complex.zero_re]
    nlinarith
  obtain ⟨α, hα⟩ := RingHole.exists_isRingIsomorphism_of_isSquareTimes m isSquareTimes_smoothRing
    fun q _ => h0 q
  obtain ⟨β, hβ⟩ := exists_isRingIsomorphism_axisEnd (.inr rfl) m
  exact ⟨_, hβ.comp hα⟩

theorem exists_isRingIsomorphism_foldRing (m : ℕ) :
    ∃ α : foldRing.piece m → (axisEnd 1).piece m,
      IsRingIsomorphism (foldRing.base m) ((axisEnd 1).base m) α := by
  have h0 (q : ℂ × ℂ) (h : foldHole q = 0) : axisRing 1 0 q = 0 := by
    have h1 : foldHole q = ⟨q.2.re ^ 2 + q.2.im ^ 2 - Real.log ‖q.1‖ ^ 2 + ringBump q / 2,
        -(2 * q.2.re * Real.log ‖q.1‖)⟩ := by
      rw [← sq_norm_eq_add]
      refine Complex.ext ?_ ?_ <;> simp [foldHole, sq]
      ring
    obtain ⟨h2, h3⟩ := Complex.ext_iff.1 (h1.symm.trans h)
    simp only [Complex.zero_re, Complex.zero_im] at h2 h3
    have h4 : q.2.re = 0 := by
      by_contra h4
      have h5 : Real.log ‖q.1‖ = 0 := by
        rw [neg_eq_zero, mul_eq_zero] at h3
        exact h3.resolve_left (mul_ne_zero two_ne_zero h4)
      nlinarith [ringBump_nonneg q, sq_nonneg q.2.im, pow_pos (abs_pos.2 h4) 2, sq_abs q.2.re]
    rw [axisRing_zero]
    refine Complex.ext ?_ (by simp [h4])
    simp only [Complex.zero_re]
    nlinarith
  obtain ⟨α, hα⟩ := RingHole.exists_isRingIsomorphism_of_isSquareTimes m isSquareTimes_foldRing
    fun q _ => h0 q
  obtain ⟨β, hβ⟩ := exists_isRingIsomorphism_axisEnd (.inl rfl) m
  exact ⟨_, hβ.comp hα⟩

end FurtherProofs.PropertyP
