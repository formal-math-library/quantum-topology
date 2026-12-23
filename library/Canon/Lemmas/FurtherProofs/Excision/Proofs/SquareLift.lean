/-
A stretching of the plane onto a half plane and its lift to the branched coverings.
-/
import Canon.Lemmas.FurtherProofs.Excision.Double
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.HalfPlanes

/-!
# The half planes of times

The plane of times and heights is stretched onto the half plane of negative times, so that the
stretching is a translation near the branch point.  It lifts from the double covering `z ↦ z ^ 2`
to the covering `u ↦ (u + u⁻¹) / 2`.

## Main results

* `FarTopology.Excision.exists_halfClock`: the change of time.
* `FarTopology.Excision.exists_squareLift`: the stretching and its lift.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter FurtherProofs.InstantonKnot.Join

noncomputable section

namespace FarTopology.Excision

open TorusExcision

/-! ### The covering -/

/-- The covering in terms of the one of joins. -/
theorem fold_I_mul (u : ℂ) : fold (Complex.I * u) = Complex.I * doublePlane u := by
  rw [fold, doublePlane, mul_inv, Complex.inv_I]
  ring

/-- The covering and complex conjugation. -/
theorem doublePlane_conj (u : ℂ) : doublePlane (conj u) = conj (doublePlane u) := by
  rw [doublePlane, doublePlane, map_div₀, map_add, map_inv₀, Complex.conj_ofNat]

/-- The covering is odd. -/
theorem doublePlane_neg (u : ℂ) : doublePlane (-u) = -doublePlane u := by
  rw [doublePlane, doublePlane, inv_neg]
  ring

/-- The time below a point. -/
theorem re_doublePlane (u : ℂ) :
    (doublePlane u).re = u.re * (1 + (Complex.normSq u)⁻¹) / 2 := by
  have h := im_fold (Complex.I * u)
  rw [fold_I_mul] at h
  simpa using h

/-- The fibres of the covering. -/
theorem doublePlane_eq_iff {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    doublePlane u = doublePlane v ↔ u = v ∨ u = v⁻¹ := by
  have h := fold_eq_fold_iff (mul_ne_zero Complex.I_ne_zero hu) (mul_ne_zero Complex.I_ne_zero hv)
  rwa [fold_I_mul, fold_I_mul, mul_right_inj' Complex.I_ne_zero,
    mul_right_inj' Complex.I_ne_zero, mul_inv, Complex.inv_I, neg_mul, neg_neg,
    mul_right_inj' Complex.I_ne_zero] at h

/-- Points over the half planes of times. -/
theorem re_doublePlane_neg_iff {u : ℂ} : (doublePlane u).re < 0 ↔ u.re < 0 := by
  have h : 0 < 1 + (Complex.normSq u)⁻¹ := by
    have := inv_nonneg.2 (Complex.normSq_nonneg u)
    positivity
  rw [re_doublePlane, div_lt_iff₀ two_pos, zero_mul, ← neg_pos, ← neg_mul,
    mul_pos_iff_of_pos_right h, neg_pos]

/-- The covering is holomorphic. -/
theorem analyticAt_doublePlane {u : ℂ} (hu : u ≠ 0) : AnalyticAt ℂ doublePlane u :=
  (analyticAt_id.add (analyticAt_id.inv hu)).div analyticAt_const two_ne_zero

/-- The covering is unbranched off the two branch points. -/
theorem isLocalDiffeomorphAt_doublePlane {u : ℂ} (hu : u ≠ 0) (h : u ^ 2 ≠ 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ doublePlane u := by
  refine Manifold.isLocalDiffeomorphAt_of_analyticAt (analyticAt_doublePlane hu) ?_
  have h1 : HasDerivAt doublePlane ((1 + -(u ^ 2)⁻¹) / 2) u :=
    ((hasDerivAt_id u).add (hasDerivAt_inv hu)).div_const 2
  rw [h1.deriv, ← sub_eq_add_neg]
  refine div_ne_zero (fun h2 => h ?_) two_ne_zero
  rw [← inv_inj, inv_one]
  linear_combination -h2

/-! ### The change of time -/

/-- An increasing function of the line onto the negative half line which is a translation up to a
time after zero and is given from the time one on. -/
theorem exists_halfClock : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ s, 0 < deriv τ s) ∧
    range τ = Iio 0 ∧ (∀ s ≤ 1 / 4, τ s = s - 1) ∧ ∀ s, 1 ≤ s → τ s = -(1 + s)⁻¹ := by
  have hl (b : ℝ) {m : ℝ} (hm : 0 < m) (a : ℝ) : 0 < deriv (fun a => m * a + b) a := by
    have h : HasDerivAt (fun a => m * a + b) m a := by
      simpa using ((hasDerivAt_id a).const_mul m).add_const b
    rwa [h.deriv]
  have hls (m b : ℝ) : ContDiff ℝ ∞ fun a => m * a + b := by fun_prop
  obtain ⟨f, hf, hfd, hf1, hf2⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 / 4) (b := 3 / 10) (by norm_num) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) (hls 1 (-1)).contDiffOn (hls (1 / 100) (-3 / 5)).contDiffOn
    (fun t _ => hl _ one_pos t) (fun t _ => hl _ (by norm_num) t)
    fun t ht => by linarith [ht.1, ht.2]
  have hg {a : ℝ} (ha : -1 < a) : HasDerivAt (fun a : ℝ => -(1 + a)⁻¹) (((1 + a) ^ 2)⁻¹) a := by
    refine (((hasDerivAt_id a).const_add 1).fun_inv (by simp; linarith)).fun_neg.congr_deriv ?_
    simp [neg_div]
  have hgs : ContDiffOn ℝ ∞ (fun a : ℝ => -(1 + a)⁻¹) (Ioi (-1)) := fun a (ha : -1 < a) =>
    ((contDiffAt_const.add contDiffAt_id).inv (by simp; linarith)).neg.contDiffWithinAt
  obtain ⟨τ, hτ, hτd, hτ1, hτ2⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 9 / 10) (b := 1) (by norm_num) isOpen_univ isOpen_Ioi (subset_univ _)
    (fun t (ht : 9 / 10 ≤ t) => by simp; linarith) hf.contDiffOn hgs (fun t _ => hfd t)
    (fun t (ht : -1 < t) => by
      rw [(hg ht).deriv]
      have : 0 < 1 + t := by linarith
      positivity) fun t ht => by
      rw [hf2 t (by linarith [ht.1])]
      have h1 : (1 + t)⁻¹ ≤ (19 / 10)⁻¹ := inv_anti₀ (by norm_num) (by linarith [ht.1])
      norm_num at h1
      linarith [ht.2]
  have h1 : ∀ s ≤ 1 / 4, τ s = s - 1 := fun s hs => by
    rw [hτ1 s (by linarith), hf1 s hs]
    ring
  have hm := strictMono_of_deriv_pos hτd
  refine ⟨τ, hτ, hτd, Subset.antisymm ?_ fun b (hb : b < 0) => ?_, h1, hτ2⟩
  · rintro _ ⟨s, rfl⟩
    have h2 := hm.monotone (le_max_left s 1)
    rw [hτ2 _ (le_max_right s 1)] at h2
    refine h2.trans_lt (neg_neg_iff_pos.2 (inv_pos.2 ?_))
    linarith [le_max_right s 1]
  · refine mem_range_of_exists_le_of_exists_ge hτ.continuous
      ⟨min b 0, ?_⟩ ⟨max 1 (-b⁻¹), ?_⟩
    · rw [h1 _ ((min_le_right b 0).trans (by norm_num))]
      linarith [min_le_left b 0]
    · rw [hτ2 _ (le_max_left _ _), le_neg, inv_le_comm₀ (by linarith [le_max_left 1 (-b⁻¹)])
        (neg_pos.2 hb), inv_neg]
      linarith [le_max_right 1 (-b⁻¹)]

/-! ### The lift -/

/-- The ratio of the distances to the branch points. -/
def branchRatio (τ : ℝ → ℝ) (w : ℂ) : ℂ := 1 + (τ w.re + 1 - w.re : ℝ) * w⁻¹

/-- The distance from the other branch point. -/
def farDistance (τ : ℝ → ℝ) (w : ℂ) : ℂ := ⟨1 - τ w.re, -w.im⟩

/-- A root of the quotient of the distances from the two branch points. -/
def squareRoot (τ : ℝ → ℝ) (z : ℂ) : ℂ :=
  -Complex.I * z * branchRatio τ (z ^ 2) ^ (2⁻¹ : ℂ) * (farDistance τ (z ^ 2) ^ (2⁻¹ : ℂ))⁻¹

/-- The lift. -/
def squareLift (τ : ℝ → ℝ) (z : ℂ) : ℂ := (squareRoot τ z + 1) / (squareRoot τ z - 1)

variable {τ : ℝ → ℝ}

/-- The ratio lies in the right half plane. -/
theorem branchRatio_re_pos (h : ∀ s ≠ 0, 0 < (τ s + 1) * s) (w : ℂ) :
    0 < (branchRatio τ w).re := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp [branchRatio]
  have h3 := Complex.normSq_pos.2 h0
  rw [branchRatio, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.inv_re]
  have h4 : 0 < Complex.normSq w + (τ w.re + 1 - w.re) * w.re := by
    rw [Complex.normSq_apply] at h3 ⊢
    rcases eq_or_ne w.re 0 with h5 | h5
    · rw [h5] at h3 ⊢
      nlinarith
    · nlinarith [h _ h5, mul_self_nonneg w.im]
  have h5 : 1 + (τ w.re + 1 - w.re) * (w.re / Complex.normSq w) =
      (Complex.normSq w + (τ w.re + 1 - w.re) * w.re) / Complex.normSq w := by field_simp
  rw [h5]
  exact div_pos h4 h3

/-- The ratio and the distance from the branch point. -/
theorem mul_branchRatio (h : τ 0 = -1) (w : ℂ) :
    w * branchRatio τ w = 2 - farDistance τ w := by
  rcases eq_or_ne w 0 with rfl | h0
  · apply Complex.ext <;> simp [farDistance, h]
    norm_num
  · rw [branchRatio, mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ h0, mul_one]
    apply Complex.ext <;> simp [farDistance]
    ring

/-- A root of a number in the right half plane. -/
theorem re_root_pos {a : ℂ} (ha : 0 < a.re) : 0 < (a ^ (2⁻¹ : ℂ)).re := by
  rw [Complex.cpow_inv_two_re]
  have := norm_nonneg a
  positivity

/-- The square of a root. -/
theorem root_sq (a : ℂ) : (a ^ (2⁻¹ : ℂ)) ^ 2 = a := Complex.cpow_nat_inv_pow _ two_ne_zero

/-- The square of the root. -/
theorem squareRoot_sq (h : τ 0 = -1) (z : ℂ) :
    squareRoot τ z ^ 2 = -(2 - farDistance τ (z ^ 2)) * (farDistance τ (z ^ 2))⁻¹ := by
  rw [squareRoot, mul_pow, mul_pow, mul_pow, inv_pow, root_sq, root_sq, neg_sq, Complex.I_sq,
    ← mul_branchRatio h]
  ring

/-- The root is odd. -/
theorem squareRoot_neg (z : ℂ) : squareRoot τ (-z) = -squareRoot τ z := by
  rw [squareRoot, squareRoot, neg_sq]
  ring

/-- The other branch point is far away. -/
theorem farDistance_re_pos (hneg : ∀ s, τ s < 0) (w : ℂ) : 0 < (farDistance τ w).re := by
  show 0 < 1 - τ w.re
  linarith [hneg w.re]

/-- The values of the root are neither one nor minus one. -/
theorem squareRoot_sq_sub_one (h : τ 0 = -1) (hneg : ∀ s, τ s < 0) (z : ℂ) :
    squareRoot τ z ^ 2 - 1 = -2 * (farDistance τ (z ^ 2))⁻¹ ∧ squareRoot τ z ^ 2 - 1 ≠ 0 := by
  have h0 : farDistance τ (z ^ 2) ≠ 0 := fun h0 => by
    have := farDistance_re_pos hneg (z ^ 2)
    rw [h0, Complex.zero_re] at this
    exact this.false
  have h1 : squareRoot τ z ^ 2 - 1 = -2 * (farDistance τ (z ^ 2))⁻¹ := by
    rw [squareRoot_sq h]
    field_simp
    ring
  exact ⟨h1, by rw [h1]; exact mul_ne_zero (by norm_num) (inv_ne_zero h0)⟩

/-- The root is not one. -/
theorem squareRoot_sub_one_ne_zero (h : τ 0 = -1) (hneg : ∀ s, τ s < 0) (z : ℂ) :
    squareRoot τ z - 1 ≠ 0 := fun h1 => (squareRoot_sq_sub_one h hneg z).2 (by
  rw [sub_eq_zero.1 h1]; norm_num)

/-- The root is not minus one. -/
theorem squareRoot_add_one_ne_zero (h : τ 0 = -1) (hneg : ∀ s, τ s < 0) (z : ℂ) :
    squareRoot τ z + 1 ≠ 0 := fun h1 => (squareRoot_sq_sub_one h hneg z).2 (by
  rw [eq_neg_of_add_eq_zero_left h1]; norm_num)

/-- The values of the lift are not zero. -/
theorem squareLift_ne_zero (h : τ 0 = -1) (hneg : ∀ s, τ s < 0) (z : ℂ) : squareLift τ z ≠ 0 :=
  div_ne_zero (squareRoot_add_one_ne_zero h hneg z) (squareRoot_sub_one_ne_zero h hneg z)

/-- The lift covers the stretched plane. -/
theorem doublePlane_squareLift (h : τ 0 = -1) (hneg : ∀ s, τ s < 0) (z : ℂ) :
    doublePlane (squareLift τ z) = ⟨τ (z ^ 2).re, (z ^ 2).im⟩ := by
  have h1 := squareRoot_sub_one_ne_zero h hneg z
  have h2 := squareRoot_add_one_ne_zero h hneg z
  obtain ⟨h3, h4⟩ := squareRoot_sq_sub_one h hneg z
  have h5 : doublePlane (squareLift τ z) = (squareRoot τ z ^ 2 + 1) / (squareRoot τ z ^ 2 - 1) := by
    rw [doublePlane, squareLift]
    have h6 : squareRoot τ z ^ 2 - 1 = (squareRoot τ z - 1) * (squareRoot τ z + 1) := by ring
    rw [h6]
    field_simp
    ring
  have h0 : farDistance τ (z ^ 2) ≠ 0 := fun h0 => h4 (by rw [h3, h0, inv_zero, mul_zero])
  have h6 : squareRoot τ z ^ 2 + 1 = 2 - 2 * (farDistance τ (z ^ 2))⁻¹ := by
    linear_combination h3
  have h7 : doublePlane (squareLift τ z) = 1 - farDistance τ (z ^ 2) := by
    rw [h5, h6, h3]
    field_simp
    ring
  rw [h7]
  apply Complex.ext <;> simp [farDistance]

/-- The lift exchanges the fibres. -/
theorem squareLift_neg (z : ℂ) : squareLift τ (-z) = (squareLift τ z)⁻¹ := by
  rw [squareLift, squareLift, squareRoot_neg, inv_div, ← neg_div_neg_eq]
  ring

/-- The side on which the root lies. -/
theorem squareRoot_re_pos (h : τ 0 = -1) (hneg : ∀ s, τ s < 0) (hs : ∀ s ≠ 0, 0 < (τ s + 1) * s)
    {z : ℂ} (hz : 0 < z.im) : 0 < (squareRoot τ z).re := by
  set A := branchRatio τ (z ^ 2) ^ (2⁻¹ : ℂ) with hA
  set t := farDistance τ (z ^ 2) ^ (2⁻¹ : ℂ) with ht
  have hA0 : 0 < A.re := re_root_pos (branchRatio_re_pos hs _)
  have ht0 : 0 < t.re := re_root_pos (farDistance_re_pos hneg _)
  set p := -Complex.I * z with hp
  have hp0 : 0 < p.re := by simpa [hp] using hz
  set q := p * A with hq
  have hq2 : q ^ 2 = farDistance τ (z ^ 2) - 2 := by
    rw [hq, hp, mul_pow, mul_pow, hA, root_sq, neg_sq, Complex.I_sq]
    linear_combination -mul_branchRatio h (z ^ 2)
  have him : 2 * (q.re * q.im) = -(z ^ 2).im := by
    have h1 := congrArg Complex.im hq2
    simp [sq, farDistance] at h1
    simp [sq]
    linarith
  have him' : 2 * (p.re * p.im) = -(z ^ 2).im := by
    simp [hp, sq]
    ring
  have htim : 2 * (t.re * t.im) = -(z ^ 2).im := by
    have h1 := congrArg Complex.im (root_sq (farDistance τ (z ^ 2)))
    rw [← ht] at h1
    simp [sq, farDistance] at h1
    simp [sq]
    linarith
  have hq0 : 0 < q.re := by
    have h1 := re_neg_of_re_neg (p := -p) (q := -q) (by simpa using hp0)
      (by simp only [Complex.neg_re, Complex.neg_im]; linarith) (by
        have h2 : 0 < Complex.normSq p * A.re :=
          mul_pos (Complex.normSq_pos.2 fun h => by simp [h] at hp0) hA0
        have h3 (p A : ℂ) : p.re * (p * A).re + p.im * (p * A).im = Complex.normSq p * A.re := by
          rw [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
          ring
        simp only [Complex.neg_re, Complex.neg_im, neg_mul_neg]
        rwa [hq, h3])
    simpa using h1
  show 0 < (q * t⁻¹).re
  have h1 : (q * t⁻¹).re = (q.re * t.re + q.im * t.im) / Complex.normSq t := by
    rw [Complex.mul_re, Complex.inv_re, Complex.inv_im]
    ring
  rw [h1]
  refine div_pos (add_pos_of_pos_of_nonneg (mul_pos hq0 ht0) ?_)
    (Complex.normSq_pos.2 fun h => by simp [h] at ht0)
  have h2 : q.re * t.re * (q.im * t.im) = (q.re * q.im) ^ 2 := by
    rw [sq]
    nth_rewrite 2 [show q.re * q.im = t.re * t.im by linarith]
    ring
  exact nonneg_of_mul_nonneg_right (h2 ▸ sq_nonneg _) (mul_pos hq0 ht0)

/-- The side of the unit circle on which the lift lies. -/
theorem one_lt_norm_squareLift (h : τ 0 = -1) (hneg : ∀ s, τ s < 0)
    (hs : ∀ s ≠ 0, 0 < (τ s + 1) * s) {z : ℂ} (hz : 0 < z.im) : 1 < ‖squareLift τ z‖ := by
  have h1 := squareRoot_re_pos h hneg hs hz
  have h2 := norm_pos_iff.2 (squareRoot_sub_one_ne_zero h hneg z)
  rw [squareLift, norm_div, one_lt_div h2, ← sq_lt_sq₀ h2.le (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp
  nlinarith

/-- The ratio is smooth. -/
theorem contDiffAt_branchRatio (hτ : ContDiff ℝ ∞ τ) (h : ∀ᶠ s in 𝓝 0, τ s = s - 1) (w : ℂ) :
    ContDiffAt ℝ ∞ (branchRatio τ) w := by
  rcases eq_or_ne w 0 with rfl | h0
  · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ y : ℂ in 𝓝 0, τ y.re = y.re - 1 :=
      (Complex.continuous_re.tendsto' 0 0 Complex.zero_re).eventually h
    filter_upwards [h2] with y hy
    rw [branchRatio, hy, sub_add_cancel, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
  · have h3 : ContDiff ℝ ∞ fun y : ℂ => y.re := Complex.reCLM.contDiff
    have h4 : ContDiff ℝ ∞ fun y : ℂ => ((τ y.re + 1 - y.re : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (((hτ.comp h3).add contDiff_const).sub h3)
    exact contDiffAt_const.add (h4.contDiffAt.mul (contDiffAt_id.inv h0))

/-- The lift is smooth. -/
theorem contDiffAt_squareLift (hτ : ContDiff ℝ ∞ τ) (h : ∀ᶠ s in 𝓝 0, τ s = s - 1)
    (hneg : ∀ s, τ s < 0) (hs : ∀ s ≠ 0, 0 < (τ s + 1) * s) (z : ℂ) :
    ContDiffAt ℝ ∞ (squareLift τ) z := by
  have h0 : τ 0 = -1 := by rw [h.self_of_nhds]; norm_num
  have h1 : ContDiff ℝ ∞ (farDistance τ) := Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.sub (hτ.comp Complex.reCLM.contDiff)).prodMk Complex.imCLM.contDiff.neg)
  have h2 : ContDiffAt ℝ ∞ (fun y : ℂ => y ^ 2) z := contDiffAt_id.pow 2
  have h3 : ContDiffAt ℝ ∞ (squareRoot τ) z :=
    ((contDiffAt_const.mul contDiffAt_id).mul (contDiffAt_root
      ((contDiffAt_branchRatio hτ h _).comp z h2) (branchRatio_re_pos hs _))).mul
      ((contDiffAt_root (h1.contDiffAt.comp z h2) (farDistance_re_pos hneg _)).inv fun h5 => by
        have h6 := re_root_pos (farDistance_re_pos hneg (z ^ 2))
        rw [show farDistance τ (z ^ 2) ^ (2⁻¹ : ℂ) = 0 from h5, Complex.zero_re] at h6
        exact h6.false)
  rw [show squareLift τ = fun y => (squareRoot τ y + 1) * (squareRoot τ y - 1)⁻¹ from
    funext fun _ => div_eq_mul_inv _ _]
  exact (h3.add contDiffAt_const).mul ((h3.sub contDiffAt_const).inv
    (squareRoot_sub_one_ne_zero h0 hneg z))

/-- The lift is unbranched at the branch point. -/
theorem isLocalDiffeomorphAt_squareLift_zero (h : ∀ᶠ s in 𝓝 0, τ s = s - 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (squareLift τ) 0 := by
  set t : ℂ → ℂ := fun z => (2 - z ^ 2) ^ (2⁻¹ : ℂ)
  set v : ℂ → ℂ := fun z => -Complex.I * z * (t z)⁻¹
  have hL : (fun z => (v z + 1) / (v z - 1)) =ᶠ[𝓝 0] squareLift τ := by
    have h2 : Tendsto (fun z : ℂ => (z ^ 2).re) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h2.eventually h] with z hz
    have h3 : branchRatio τ (z ^ 2) = 1 := by
      rw [branchRatio, hz, sub_add_cancel, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
    have h4 : farDistance τ (z ^ 2) = 2 - z ^ 2 := by
      rw [farDistance, hz]
      apply Complex.ext <;> simp
      ring
    rw [squareLift, squareRoot, h3, h4, Complex.one_cpow, mul_one]
  have h0 : (2 - (0 : ℂ) ^ 2) ∈ Complex.slitPlane := by simp
  have ht : AnalyticAt ℂ t 0 := AnalyticAt.cpow (by fun_prop) analyticAt_const h0
  have ht0 : t 0 ≠ 0 := fun h1 => by
    have h2 : t 0 ^ 2 = 2 - (0 : ℂ) ^ 2 := root_sq _
    rw [h1] at h2
    norm_num at h2
  have hv : AnalyticAt ℂ v 0 := (analyticAt_const.mul analyticAt_id).mul (ht.inv ht0)
  have hv0 : v 0 = 0 := by simp [v]
  have hv1 : v 0 - 1 ≠ 0 := by rw [hv0]; norm_num
  have hvd : HasDerivAt v (-Complex.I * (t 0)⁻¹) 0 := by
    refine (((hasDerivAt_id (0 : ℂ)).const_mul (-Complex.I)).mul
      (ht.inv ht0).differentiableAt.hasDerivAt).congr_deriv ?_
    simp
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (Manifold.isLocalDiffeomorphAt_of_analyticAt
      ((hv.add analyticAt_const).div (hv.sub analyticAt_const) hv1) ?_) hL
  have hd := ((hvd.add_const 1).fun_div (hvd.sub_const 1) hv1).deriv
  show deriv (fun z => (v z + 1) / (v z - 1)) 0 ≠ 0
  rw [hd, hv0]
  simpa using ht0

/-- The stretching of the plane is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_timeStretch (hτ : ContDiff ℝ ∞ τ) (hd : ∀ s, 0 < deriv τ s) (w : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : ℂ => (⟨τ y.re, y.im⟩ : ℂ)) w := by
  have h1 : ContDiff ℝ ∞ fun y : ℂ => (⟨τ y.re, y.im⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((hτ.comp Complex.reCLM.contDiff).prodMk Complex.imCLM.contDiff)
  have h2 : HasFDerivAt (fun y : ℂ => (⟨τ y.re, y.im⟩ : ℂ))
      ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        ((deriv τ w.re • Complex.reCLM).prod Complex.imCLM)) w :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp w
      (((hτ.differentiable (by simp) w.re).hasDerivAt.comp_hasFDerivAt w
        Complex.reCLM.hasFDerivAt).prodMk Complex.imCLM.hasFDerivAt)
  have h3 := (hd w.re).ne'
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Eventually.of_forall fun y => h1.contDiffAt) h2 ⟨fun a b hab => ?_, fun b => ?_⟩
  · have h4 : (⟨deriv τ w.re * a.re, a.im⟩ : ℂ) = ⟨deriv τ w.re * b.re, b.im⟩ := hab
    have h5 := congrArg Complex.im h4
    exact Complex.ext (mul_left_cancel₀ h3 (congrArg Complex.re h4)) h5
  · refine ⟨⟨b.re / deriv τ w.re, b.im⟩, ?_⟩
    show (⟨deriv τ w.re * (b.re / deriv τ w.re), b.im⟩ : ℂ) = b
    rw [mul_div_cancel₀ _ h3]

/-- **A stretching of the plane onto the half plane of negative times lifts to the double
coverings.** -/
theorem exists_squareLift (hτ : ContDiff ℝ ∞ τ) (hd : ∀ s, 0 < deriv τ s) (hr : range τ = Iio 0)
    (h : ∀ᶠ s in 𝓝 0, τ s = s - 1) : ∃ L : ℂ → ℂ, Function.Injective L ∧
      range L = {u | u.re < 0} ∧ ∀ z, doublePlane (L z) = ⟨τ (z ^ 2).re, (z ^ 2).im⟩ ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L z ∧ (0 < z.im → 1 < ‖L z‖) ∧
          (z.im < 0 → ‖L z‖ < 1) := by
  have h0 : τ 0 = -1 := by rw [h.self_of_nhds]; norm_num
  have hneg (s : ℝ) : τ s < 0 := hr.subset ⟨s, rfl⟩
  have hm := strictMono_of_deriv_pos hd
  have hs (s : ℝ) (hs : s ≠ 0) : 0 < (τ s + 1) * s := by
    rcases lt_or_gt_of_ne hs with h1 | h1
    · exact mul_pos_of_neg_of_neg (by linarith [hm h1]) h1
    · exact mul_pos (by linarith [hm h1]) h1
  have hre (z : ℂ) : (squareLift τ z).re < 0 := re_doublePlane_neg_iff.1 (by
    rw [doublePlane_squareLift h0 hneg]
    exact hneg _)
  have hne := squareLift_ne_zero h0 hneg
  -- the points over the branch point
  have hbranch {z : ℂ} (hz : squareLift τ z ^ 2 = 1) : z = 0 := by
    have h1 : squareLift τ z = -1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hz.trans (one_pow 2).symm) with h1 | h1
      · have h2 := hre z
        rw [h1, Complex.one_re] at h2
        linarith
      · exact h1
    have h2 := doublePlane_squareLift h0 hneg z
    rw [h1, doublePlane, inv_neg, inv_one] at h2
    have h3 := congrArg Complex.re h2
    have h4 := congrArg Complex.im h2
    norm_num at h3 h4
    have h5 : (z ^ 2).re = 0 := hm.injective (by rw [← h3, h0])
    exact pow_eq_zero_iff two_ne_zero |>.1 (Complex.ext h5 h4.symm)
  refine ⟨squareLift τ, fun z z' hz => ?_, Subset.antisymm ?_ fun u (hu : u.re < 0) => ?_,
    fun z => ⟨doublePlane_squareLift h0 hneg z, ?_,
      one_lt_norm_squareLift h0 hneg hs, fun hz => ?_⟩⟩
  · have h1 : z ^ 2 = z' ^ 2 := by
      have h2 := congrArg doublePlane hz
      rw [doublePlane_squareLift h0 hneg, doublePlane_squareLift h0 hneg] at h2
      have h3 := congrArg Complex.im h2
      exact Complex.ext (hm.injective (congrArg Complex.re h2)) h3
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | rfl
    · exact h2
    · rw [squareLift_neg] at hz
      have h3 : squareLift τ z' ^ 2 = 1 := by
        rw [sq]
        nth_rewrite 2 [← hz]
        exact mul_inv_cancel₀ (hne z')
      rw [hbranch h3, neg_zero]
  · rintro _ ⟨z, rfl⟩
    exact hre z
  · have hu0 : u ≠ 0 := fun h1 => by simp [h1] at hu
    obtain ⟨s, h1⟩ := hr.superset (re_doublePlane_neg_iff.2 hu)
    obtain ⟨z, h2⟩ : ∃ z : ℂ, z ^ 2 = ⟨s, (doublePlane u).im⟩ := ⟨_, root_sq _⟩
    have h3 : doublePlane (squareLift τ z) = doublePlane u := by
      rw [doublePlane_squareLift h0 hneg, h2, h1]
    rcases (doublePlane_eq_iff (hne z) hu0).1 h3 with h4 | h4
    · exact ⟨z, h4⟩
    · exact ⟨-z, by rw [squareLift_neg, h4, inv_inv]⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · exact isLocalDiffeomorphAt_squareLift_zero h
    · refine .of_comp_left (contDiffAt_squareLift hτ h hneg hs z).continuousAt
        (isLocalDiffeomorphAt_doublePlane (hne z) fun h1 => hz (hbranch h1)) ?_
      have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : ℂ => y ^ 2) z :=
        Manifold.isLocalDiffeomorphAt_of_analyticAt (analyticAt_id.pow 2) (by simpa)
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (h1.comp _ _ (isLocalDiffeomorphAt_timeStretch hτ hd (z ^ 2)))
        (Eventually.of_forall fun y => (doublePlane_squareLift h0 hneg y).symm)
  · have h1 := one_lt_norm_squareLift h0 hneg hs (z := -z) (by simpa using hz)
    rw [squareLift_neg, norm_inv] at h1
    exact (one_lt_inv₀ (norm_pos_iff.2 (hne z))).1 h1

/-- A multiple of complex conjugation is a local diffeomorphism. -/
theorem isLocalDiffeomorph_mul_conj {a : ℂ} (ha : a ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => a * conj z := fun z => by
  have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => a * w) (conj z) :=
    Manifold.isLocalDiffeomorphAt_of_analyticAt (analyticAt_const.mul analyticAt_id)
      (by simpa using ha)
  exact (Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph z).comp _ _ h

/-- **The lift over the half plane of positive times.** -/
theorem exists_squareLift_pos (hτ : ContDiff ℝ ∞ τ) (hd : ∀ s, 0 < deriv τ s)
    (hr : range τ = Iio 0) (h : ∀ᶠ s in 𝓝 0, τ s = s - 1) : ∃ L : ℂ → ℂ, Function.Injective L ∧
      range L = {u | 0 < u.re} ∧ ∀ z, doublePlane (L z) = ⟨-τ (-(z ^ 2).re), (z ^ 2).im⟩ ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L z ∧ (z.re < 0 → 1 < ‖L z‖) ∧
          (0 < z.re → ‖L z‖ < 1) := by
  obtain ⟨L, h1, h2, h3⟩ := exists_squareLift hτ hd hr h
  have him (z : ℂ) : (-Complex.I * conj z).im = -z.re := by simp
  have hinv (z : ℂ) : -Complex.I * conj (-Complex.I * conj z) = z := by
    rw [map_mul, Complex.conj_conj, map_neg, Complex.conj_I, neg_neg, neg_mul, ← mul_assoc,
      Complex.I_mul_I, neg_mul, one_mul, neg_neg]
  have hn (u : ℂ) : -1 * conj (-1 * conj u) = u := by simp
  refine ⟨fun z => -1 * conj (L (-Complex.I * conj z)), fun z z' hz => ?_,
    Subset.antisymm ?_ fun u (hu : 0 < u.re) => ?_, fun z => ⟨?_, ?_, fun hz => ?_, fun hz => ?_⟩⟩
  · have h4 := congrArg (fun u : ℂ => -1 * conj u) hz
    simp only [hn] at h4
    rw [← hinv z, h1 h4, hinv]
  · rintro _ ⟨z, rfl⟩
    have h4 : (L (-Complex.I * conj z)).re < 0 := h2.subset ⟨_, rfl⟩
    simpa using h4
  · obtain ⟨w, hw⟩ : -1 * conj u ∈ range L := h2.superset (by simpa using hu)
    refine ⟨-Complex.I * conj w, ?_⟩
    beta_reduce
    rw [hinv, hw, hn]
  · have h4 : (-Complex.I * conj z) ^ 2 = -conj (z ^ 2) := by
      rw [mul_pow, neg_sq, Complex.I_sq, map_pow, neg_one_mul]
    beta_reduce
    rw [neg_one_mul, doublePlane_neg, doublePlane_conj, (h3 _).1, h4]
    generalize z ^ 2 = w
    apply Complex.ext <;> simp
  · exact (isLocalDiffeomorph_mul_conj (neg_ne_zero.2 Complex.I_ne_zero) z).comp _ _
      ((h3 _).2.1.comp _ _ (isLocalDiffeomorph_mul_conj (neg_ne_zero.2 one_ne_zero) _))
  · rw [norm_mul, norm_neg, norm_one, one_mul, RCLike.norm_conj]
    exact (h3 _).2.2.1 (by rw [him]; linarith)
  · rw [norm_mul, norm_neg, norm_one, one_mul, RCLike.norm_conj]
    exact (h3 _).2.2.2 (by rw [him]; linarith)

end FarTopology.Excision
