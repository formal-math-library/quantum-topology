/-
Squeezing the box of an arc towards the arc.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Squeezing a box

The box `[0, 1] × [0, 1] × [-1, 1]` may be squeezed into every neighbourhood of its middle line by a
diffeomorphism that keeps the levels.  Near a level that is in the neighbourhood the diffeomorphism
may be the identity.

## Main definitions and results

* `FurtherTheory.GraphHQFT.spine`: the middle line with some levels.
* `FurtherTheory.GraphHQFT.exists_squeeze`: the diffeomorphism.
-/

open Set Filter RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The middle line of the box, with the levels in `A`. -/
def spine (A : Set Bool) : Set (ℝ × ℝ × ℝ) :=
  {1 / 2} ×ˢ Icc 0 1 ×ˢ {0} ∪ ⋃ e ∈ A, Icc 0 1 ×ˢ {level e} ×ˢ Icc (-1) 1

/-- The squeeze of the line into the interval of length `2 / √m`. -/
def squeeze (m x : ℝ) : ℝ :=
  x / √(1 + m * x ^ 2)

variable {m x : ℝ}

theorem squeeze_zero_left (x : ℝ) : squeeze 0 x = x := by
  simp [squeeze]

theorem squeeze_zero_right (m : ℝ) : squeeze m 0 = 0 := by
  simp [squeeze]

theorem abs_squeeze_le (hm : 0 ≤ m) : |squeeze m x| ≤ |x| := by
  have h1 : 1 ≤ √(1 + m * x ^ 2) := Real.one_le_sqrt.2 (by nlinarith [mul_nonneg hm (sq_nonneg x)])
  rw [squeeze, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_self (abs_nonneg x) h1

theorem abs_squeeze_mul_sqrt_le (hm : 0 ≤ m) : |squeeze m x| * √m ≤ 1 := by
  have h1 : 0 < √(1 + m * x ^ 2) := Real.sqrt_pos.2 (by nlinarith [mul_nonneg hm (sq_nonneg x)])
  rw [squeeze, abs_div, abs_of_pos h1, div_mul_eq_mul_div, div_le_one h1, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (sq_nonneg x)]
  exact Real.sqrt_le_sqrt (by linarith)

theorem hasDerivAt_squeeze (hm : 0 ≤ m) :
    HasDerivAt (squeeze m) ((√(1 + m * x ^ 2))⁻¹ ^ 3) x := by
  have h0 : 0 < 1 + m * x ^ 2 := by nlinarith [mul_nonneg hm (sq_nonneg x)]
  have h1 : HasDerivAt (fun x => √(1 + m * x ^ 2)) (m * (2 * x) / (2 * √(1 + m * x ^ 2))) x := by
    simpa using ((((hasDerivAt_pow 2 x).const_mul m).const_add 1).sqrt h0.ne')
  refine ((hasDerivAt_id x).div h1 (Real.sqrt_ne_zero'.2 h0)).congr_deriv ?_
  have h2 := Real.sq_sqrt h0.le
  have h3 : √(1 + m * x ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 h0
  simp only [id]
  field_simp
  linear_combination h2

theorem injective_squeeze (hm : 0 ≤ m) : Function.Injective (squeeze m) :=
  (strictMono_of_hasDerivAt_pos (fun x => hasDerivAt_squeeze hm) fun x => by
    have : 0 < √(1 + m * x ^ 2) := Real.sqrt_pos.2 (by nlinarith [mul_nonneg hm (sq_nonneg x)])
    positivity).injective

theorem contDiff_squeeze {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) (h0 : ∀ t, 0 ≤ μ t) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => squeeze (μ p.1) p.2 := by
  have h1 : ∀ p : ℝ × ℝ, 0 < 1 + μ p.1 * p.2 ^ 2 := fun p => by
    nlinarith [mul_nonneg (h0 p.1) (sq_nonneg p.2)]
  exact contDiff_snd.div ((contDiff_const.add ((hμ.comp contDiff_fst).mul
    (contDiff_snd.pow 2))).sqrt fun p => (h1 p).ne') fun p => Real.sqrt_ne_zero'.2 (h1 p)

/-- The squeeze of space that keeps the levels, by `μ t` at the level `t`. -/
def squeezeBox (μ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + squeeze (μ p.2.1) (p.1 - 1 / 2), p.2.1, squeeze (μ p.2.1) p.2.2)

section squeezeBox

variable {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) (h0 : ∀ t, 0 ≤ μ t)

include hμ h0

theorem contDiff_squeezeBox : ContDiff ℝ ∞ (squeezeBox μ) :=
  (contDiff_const.add ((contDiff_squeeze hμ h0).comp
    (f := fun p : ℝ × ℝ × ℝ => (p.2.1, p.1 - 1 / 2)) (by fun_prop))).prodMk
      (contDiff_snd.fst.prodMk ((contDiff_squeeze hμ h0).comp (f := fun p : ℝ × ℝ × ℝ => p.2)
        contDiff_snd))

theorem det_fderiv_squeezeBox_pos (p : ℝ × ℝ × ℝ) : 0 < (fderiv ℝ (squeezeBox μ) p).det := by
  have hd : HasFDerivAt (squeezeBox μ) (fderiv ℝ (squeezeBox μ) p) p :=
    ((contDiff_squeezeBox hμ h0).differentiable (by simp) p).hasFDerivAt
  have hpos : ∀ x : ℝ, 0 < (√(1 + μ p.2.1 * x ^ 2))⁻¹ ^ 3 := fun x => by
    have : 0 < √(1 + μ p.2.1 * x ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith [mul_nonneg (h0 p.2.1) (sq_nonneg x)])
    positivity
  have h1 : fderiv ℝ (squeezeBox μ) p (1, 0, 0) =
      ((√(1 + μ p.2.1 * (p.1 - 1 / 2) ^ 2))⁻¹ ^ 3, 0, 0) := by
    have h4 : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ × ℝ)) p.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h5 := hd.comp_hasDerivAt p.1 h4
    exact h5.unique ((((hasDerivAt_squeeze (x := p.1 - 1 / 2) (h0 p.2.1)).comp_sub_const p.1
      (1 / 2)).const_add (1 / 2)).prodMk (hasDerivAt_const p.1 (p.2.1, squeeze (μ p.2.1) p.2.2)))
  have h2 : (fderiv ℝ (squeezeBox μ) p (0, 1, 0)).2.1 = 1 := by
    have h4 : HasDerivAt (fun t : ℝ => (p.1, t, p.2.2)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) p.2.1 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    have h5 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt p.2.1
        (hd.comp_hasDerivAt p.2.1 h4)
    exact h5.unique (hasDerivAt_id _)
  have h3 : fderiv ℝ (squeezeBox μ) p (0, 0, 1) = (0, 0, (√(1 + μ p.2.1 * p.2.2 ^ 2))⁻¹ ^ 3) := by
    have h4 : HasDerivAt (fun z : ℝ => (p.1, p.2.1, z)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) p.2.2 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    have h5 := hd.comp_hasDerivAt p.2.2 h4
    exact h5.unique ((hasDerivAt_const p.2.2 (1 / 2 + squeeze (μ p.2.1) (p.1 - 1 / 2))).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_squeeze (x := p.2.2) (h0 p.2.1))))
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord),
    Matrix.det_fin_three]
  simpa [LinearMap.toMatrix_apply, spaceCoord, h1, h2, h3] using
    mul_pos (hpos (p.1 - 1 / 2)) (hpos p.2.2)

omit hμ in
theorem injective_squeezeBox : Function.Injective (squeezeBox μ) := by
  rintro ⟨s, t, z⟩ ⟨s', t', z'⟩ h
  obtain rfl : t = t' := congrArg (fun p => p.2.1) h
  have h1 := injective_squeeze (h0 t) (add_left_cancel (congrArg Prod.fst h))
  have h2 := injective_squeeze (h0 t) (congrArg (fun p => p.2.2) h)
  exact Prod.ext (sub_left_injective h1) (Prod.ext rfl h2)

end squeezeBox

/-- **Squeezing a box.**  A neighbourhood of the middle line of the box and of the levels in `A`
contains the image of the box under a diffeomorphism that keeps the levels and is the identity near
those in `A`. -/
theorem exists_squeeze (A : Set Bool) {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (h : spine A ⊆ N) :
    ∃ Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Φ ∧ Function.Injective Φ ∧
      (∀ p, 0 < (fderiv ℝ Φ p).det) ∧ (∀ p, (Φ p).2.1 = p.2.1) ∧ MapsTo Φ box (N ∩ box) ∧
      (∀ t, Φ (1 / 2, t, 0) = (1 / 2, t, 0)) ∧
      (∀ t, HasDerivAt (fun z => Φ (1 / 2, t, z)) (0, 0, 1) 0) ∧
      ∃ δ > 0, ∀ e ∈ A, ∀ p : ℝ × ℝ × ℝ, |p.2.1 - level e| < δ → Φ p = p := by
  have hK : IsCompact (spine A) := (isCompact_singleton.prod (isCompact_Icc.prod
    isCompact_singleton)).union (A.toFinite.isCompact_biUnion fun e _ =>
      isCompact_Icc.prod (isCompact_singleton.prod isCompact_Icc))
  obtain ⟨δ, hδ, hδN⟩ := hK.exists_cthickening_subset_open hN h
  have hline : ∀ s t z : ℝ, t ∈ Icc (0 : ℝ) 1 → |s - 1 / 2| ≤ δ → |z| ≤ δ → (s, t, z) ∈ N :=
    fun s t z ht hs hz => hδN (Metric.mem_cthickening_of_dist_le _ (1 / 2, t, 0) _ _
      (.inl ⟨rfl, ht, rfl⟩) (by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_zero_right]
        exact max_le hs (max_le hδ.le hz)))
  have hslab : ∀ e ∈ A, ∀ s t z : ℝ, s ∈ Icc (0 : ℝ) 1 → |t - level e| < δ →
      z ∈ Icc (-1 : ℝ) 1 → (s, t, z) ∈ N :=
    fun e he s t z hs ht hz => hδN (Metric.mem_cthickening_of_dist_le _ (s, level e, z) _ _
      (.inr (mem_biUnion he ⟨hs, rfl, hz⟩)) (by
        simpa [Prod.dist_eq, Real.dist_eq, hδ.le] using ht.le))
  -- the strength of the squeeze
  obtain ⟨μ, hμ, h0, hlarge, hnear⟩ : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ t, 0 ≤ μ t) ∧
      (∀ t, (∀ e ∈ A, δ ≤ |t - level e|) → 1 ≤ δ * √(μ t)) ∧
      ∀ e ∈ A, ∀ t, |t - level e| < δ / 2 → μ t = 0 := by
    classical
    let b : ∀ e, ContDiffBump (level e) := fun e => ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
    refine ⟨fun t => (δ ^ 2)⁻¹ * ∏ e, if e ∈ A then 1 - b e t else 1, contDiff_const.mul
      (contDiff_prod fun e _ => ?_), fun t => mul_nonneg (by positivity)
        (Finset.prod_nonneg fun e _ => ?_), fun t ht => ?_, fun e he t ht => ?_⟩
    · split_ifs
      exacts [contDiff_const.sub (b e).contDiff, contDiff_const]
    · split_ifs
      exacts [sub_nonneg.2 (b e).le_one, zero_le_one]
    · beta_reduce
      rw [Finset.prod_eq_one fun e _ => ?_, mul_one, Real.sqrt_inv, Real.sqrt_sq hδ.le,
        mul_inv_cancel₀ hδ.ne']
      split_ifs with he
      · rw [(b e).zero_of_le_dist (ht e he), sub_zero]
      · rfl
    · beta_reduce
      rw [Finset.prod_eq_zero (Finset.mem_univ e), mul_zero]
      rw [if_pos he, (b e).one_of_mem_closedBall (Metric.mem_closedBall.2 ht.le), sub_self]
  refine ⟨squeezeBox μ, contDiff_squeezeBox hμ h0, injective_squeezeBox h0,
    det_fderiv_squeezeBox_pos hμ h0, fun p => rfl, fun p hp => ?_, fun t => ?_, fun t => ?_,
    δ / 2, half_pos hδ, fun e he p hp => ?_⟩
  · have hs : |squeeze (μ p.2.1) (p.1 - 1 / 2)| ≤ 1 / 2 := (abs_squeeze_le (h0 _)).trans
      (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    have hz : |squeeze (μ p.2.1) p.2.2| ≤ 1 := (abs_squeeze_le (h0 _)).trans (abs_le.2 hp.2.2)
    have hb : squeezeBox μ p ∈ box := by
      rw [abs_le] at hs hz
      exact ⟨⟨neg_le_iff_add_nonneg'.1 hs.1, by
        change 1 / 2 + squeeze _ _ ≤ 1
        linarith [hs.2]⟩, hp.2.1, hz⟩
    refine ⟨?_, hb⟩
    by_cases hA : ∀ e ∈ A, δ ≤ |p.2.1 - level e|
    · have h1 : ∀ x, |squeeze (μ p.2.1) x| ≤ δ := fun x => by
        have h2 := abs_squeeze_mul_sqrt_le (x := x) (h0 p.2.1)
        have h3 := hlarge _ hA
        have h4 : 0 < √(μ p.2.1) := pos_of_mul_pos_right (one_pos.trans_le h3) hδ.le
        exact le_of_mul_le_mul_right (h2.trans h3) h4
      exact hline _ _ _ hp.2.1 (by simpa [squeezeBox] using h1 _) (h1 _)
    · push Not at hA
      obtain ⟨e, he, hlt⟩ := hA
      exact hslab e he _ _ _ hb.1 hlt hb.2.2
  · simp [squeezeBox, squeeze_zero_right]
  · have h1 : HasDerivAt (squeeze (μ t)) 1 0 := by
      simpa using hasDerivAt_squeeze (x := 0) (h0 t)
    exact (hasDerivAt_const (0 : ℝ) (1 / 2 + squeeze (μ t) (1 / 2 - 1 / 2))).prodMk
      ((hasDerivAt_const (0 : ℝ) t).prodMk h1)
  · simp [squeezeBox, hnear e he _ hp, squeeze_zero_left]

end FurtherTheory.GraphHQFT
