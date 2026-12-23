/-
Nested bowls that bound concentric circles.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Implant
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Inclusion
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Pictures

/-!
# Nested bowls

In the thickened plane the circles of radii `1, …, n` bound disjoint discs below them, nested
bowls, which meet the axis in one point each.

## Main definitions

* `FurtherNotions.AnnularCobordism.DottedSurface.reverse`: a dotted surface upside down.
* `FurtherNotions.AnnularCobordism.bowls n E`: the bowls below the circles of radii `1, …, n`, with dots
  at those of their points on the axis that lie in `E`.
-/

open Set TopologicalSpace Function Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

variable {M : Opens ℂ} {C D : Curve M}

/-- The composite of two affine maps of the height is the affine map with the composed coefficients.
-/
theorem squeeze_squeeze (a b c d : ℝ) (q : ℂ × ℝ) :
    squeeze a b (squeeze c d q) = squeeze (a * c) (a * d + b) q :=
  Prod.ext rfl (by simp only [squeeze]; ring)

/-- A dotted surface upside down. -/
def DottedSurface.reverse (W : DottedSurface C D) : DottedSurface D C where
  carrier := squeeze (-1) 1 ⁻¹' W.carrier
  dots := squeeze (-1) 1 ⁻¹' W.dots
  isClosed := W.isClosed.preimage (contDiff_squeeze _ _).continuous
  isSurfaceAt p hp := (W.isSurfaceAt _ hp).preimage isOpen_univ (mem_univ p)
    (contDiff_squeeze _ _).contDiffOn (bijective_fderiv_squeeze (by norm_num) _ _).2
  exists_isCompact := by
    obtain ⟨K, hK, hKM, h⟩ := W.exists_isCompact
    exact ⟨K, hK, hKM, fun q hq => ⟨(h hq).1, mem_univ _⟩⟩
  exists_collar := by
    obtain ⟨ε, hε, h⟩ := W.exists_collar
    exact ⟨ε, hε, fun z t => ⟨fun ht => (h z _).2 (by show _ < -1 * t + 1; linarith),
      fun ht => (h z _).1 (by show -1 * t + 1 < _; linarith)⟩⟩
  finite_dots := W.finite_dots.preimage (injective_squeeze (by norm_num) _).injOn
  dots_subset q hq := by
    obtain ⟨h1, -, h2, h3⟩ := W.dots_subset hq
    have h2 : 0 < -1 * q.2 + 1 := h2
    have h3 : -1 * q.2 + 1 < 1 := h3
    exact ⟨h1, mem_univ _, by linarith, by linarith⟩

/-! ### The depth of the bowls -/

variable {n : ℕ} {t : ℝ}

/-- What the square of the radius of the bowls below `n` circles loses at the level `t`. -/
def depth (n : ℕ) (t : ℝ) : ℝ :=
  (n ^ 2 + 1) * (expNegInvGlue (3 / 4 - t) / expNegInvGlue (1 / 2))

/-- The depth of the bowls is a smooth function of the level. -/
theorem contDiff_depth : ContDiff ℝ ∞ (depth n) :=
  contDiff_const.mul ((expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).div_const _)

/-- The depth of the bowls does not increase with the level. -/
theorem antitone_depth : Antitone (depth n) := fun s t h =>
  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (expNegInvGlue.monotone (by linarith))
    (expNegInvGlue.nonneg _)) (by positivity)

/-- Near the rims the bowls are vertical. -/
theorem depth_of_ge (h : 3 / 4 ≤ t) : depth n t = 0 := by
  rw [depth, expNegInvGlue.zero_of_nonpos (by linarith), zero_div, mul_zero]

/-- At the level `1 / 4` the depth of the bowls is `n ^ 2 + 1`. -/
theorem depth_quarter : depth n (1 / 4) = n ^ 2 + 1 := by
  rw [depth, show (3 / 4 - 1 / 4 : ℝ) = 1 / 2 by norm_num,
    div_self (expNegInvGlue.pos_of_pos (by norm_num)).ne', mul_one]

/-- The depth of the bowls is not negative. -/
theorem depth_nonneg : 0 ≤ depth n t := by
  rcases le_total t (3 / 4) with h | h
  · exact (depth_of_ge le_rfl).ge.trans (antitone_depth h)
  · exact (depth_of_ge h).ge

/-- Where the bowls are not vertical their depth has no critical points. -/
theorem deriv_depth_ne_zero (h : depth n t ≠ 0) : deriv (depth n) t ≠ 0 := by
  have ht : 0 < 3 / 4 - t := by
    by_contra! h'
    exact h (depth_of_ge (by linarith))
  have h1 := ((hasDerivAt_inv ht.ne').neg).exp
  rw [neg_neg] at h1
  have h2 : HasDerivAt expNegInvGlue (Real.exp (-(3 / 4 - t)⁻¹) * ((3 / 4 - t) ^ 2)⁻¹)
      (3 / 4 - t) :=
    h1.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun y hy => if_neg (not_le.2 hy))
  have h3 : HasDerivAt (depth n) _ t := ((h2.comp t ((hasDerivAt_id t).const_sub (3 / 4))).div_const
    (expNegInvGlue (1 / 2))).const_mul ((n : ℝ) ^ 2 + 1)
  rw [h3.deriv]
  have h5 : (0 : ℝ) < n ^ 2 + 1 := by positivity
  simp [h5.ne', ht.ne']

/-- The bowls reach each depth at one level only. -/
theorem eq_of_depth_eq {s : ℝ} (h : depth n s = depth n t) (h0 : depth n t ≠ 0) : s = t := by
  have key : ∀ {s : ℝ}, depth n s ≠ 0 → 0 < 3 / 4 - s := fun h => by
    by_contra! h'
    exact h (depth_of_ge (by linarith))
  have hs := key (h ▸ h0)
  have ht := key h0
  have h5 : (0 : ℝ) < n ^ 2 + 1 := by positivity
  have h4 := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have h6 := mul_left_cancel₀ h5.ne' h
  rw [div_left_inj' h4.ne'] at h6
  simp only [expNegInvGlue, not_le.2 hs, not_le.2 ht, if_false, Real.exp_eq_exp, neg_inj, inv_inj]
    at h6
  linarith

/-- The levels at which the bowls have a given depth. -/
theorem mem_Ioo_of_depth_eq {c : ℝ} (hc : 0 < c) (hcn : c < n ^ 2 + 1) (h : depth n t = c) :
    t ∈ Ioo (1 / 4) (3 / 4) := by
  constructor
  · by_contra! h'
    have := antitone_depth (n := n) h'
    rw [depth_quarter] at this
    linarith
  · by_contra! h'
    exact hc.ne' (h.symm.trans (depth_of_ge h'))

/-- The depth of the bowls takes every value strictly between `0` and `n ^ 2 + 1`. -/
theorem exists_depth_eq {c : ℝ} (hc : 0 < c) (hcn : c < n ^ 2 + 1) : ∃ t, depth n t = c :=
  mem_range_of_exists_le_of_exists_ge contDiff_depth.continuous
    ⟨3 / 4, (depth_of_ge le_rfl).le.trans hc.le⟩
    ⟨1 / 4, hcn.le.trans depth_quarter.ge⟩

/-! ### The bowls -/

/-- The bowl below the circle of radius `i + 1`, with a half-infinite cylinder above it. -/
def bowl (n i : ℕ) : Set (ℂ × ℝ) := {q | ‖q.1‖ ^ 2 + depth n q.2 = (i + 1) ^ 2}

variable {i : ℕ}

/-- For `i < n` the square of the radius `i + 1` is less than `n ^ 2 + 1`. -/
theorem sq_lt (h : i < n) : ((i : ℝ) + 1) ^ 2 < n ^ 2 + 1 := by
  have : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

/-- A bowl meets the axis. -/
theorem exists_mem_bowl (h : i < n) : ∃ t : ℝ, ((0 : ℂ), t) ∈ bowl n i := by
  obtain ⟨t, ht⟩ := exists_depth_eq (by positivity : (0 : ℝ) < (i + 1) ^ 2) (sq_lt h)
  exact ⟨t, by simp [bowl, ht]⟩

/-- A bowl is a smooth surface. -/
theorem isSurfaceAt_bowl {p : ℂ × ℝ} (hp : p ∈ bowl n i) : IsSurfaceAt (bowl n i) p := by
  have e : bowl n i = {q | ‖q.1‖ ^ 2 = (i + 1) ^ 2 - depth n q.2} := by
    ext q
    exact eq_sub_iff_add_eq.symm
  rw [e] at hp ⊢
  refine isSurfaceAt_revolution (f := fun t => (i + 1) ^ 2 - depth n t)
    (contDiff_const.sub contDiff_depth) (fun t ht => ?_) hp
  rw [deriv_const_sub, neg_ne_zero]
  exact deriv_depth_ne_zero ((sub_eq_zero.1 ht).symm.trans_ne (by positivity))

/-- A bowl is connected. -/
theorem isPreconnected_bowl (n i : ℕ) : IsPreconnected (bowl n i) := by
  have hT : IsPreconnected {t : ℝ | depth n t ≤ (i + 1) ^ 2} :=
    (OrdConnected.mk fun s hs t _ r hr => (antitone_depth hr.1).trans hs).isPreconnected
  have hS : IsPreconnected (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1
  have e : bowl n i = (fun q : ℂ × ℝ => (√((i + 1) ^ 2 - depth n q.2) • q.1, q.2)) ''
      (Metric.sphere (0 : ℂ) 1 ×ˢ {t | depth n t ≤ (i + 1) ^ 2}) := by
    ext ⟨z, t⟩
    constructor
    · intro h
      have h : ‖z‖ ^ 2 + depth n t = (i + 1) ^ 2 := h
      have h1 : √((i + 1) ^ 2 - depth n t) = ‖z‖ := by
        rw [← h, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg z)]
      have h2 : depth n t ≤ (i + 1) ^ 2 := by
        rw [← h]
        linarith [sq_nonneg ‖z‖]
      rcases eq_or_ne z 0 with rfl | hz
      · exact ⟨(1, t), ⟨by simp, h2⟩, by simp [h1]⟩
      · refine ⟨(‖z‖⁻¹ • z, t), ⟨?_, h2⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
        · dsimp only
          rw [h1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]
    · rintro ⟨⟨w, s⟩, ⟨hw, hs⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hs : depth n s ≤ (i + 1) ^ 2 := hs
      show ‖√((i + 1) ^ 2 - depth n s) • w‖ ^ 2 + depth n s = (i + 1) ^ 2
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hw, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
      ring
  rw [e]
  refine (hS.prod hT).image _ (Continuous.continuousOn ?_)
  exact ((Real.continuous_sqrt.comp (continuous_const.sub
    (contDiff_depth.continuous.comp continuous_snd))).smul continuous_fst).prodMk continuous_snd

/-- **The bowls** below the circles of radii `1, …, n`, with dots at those of their points on the
axis that lie in `E`. -/
def bowls (n : ℕ) (E : Set (ℂ × ℝ)) : DottedSurface ((roundCurve 0).incl (le_top : annulus ≤ ⊤))
    ((roundCurve n).incl (le_top : annulus ≤ ⊤)) where
  carrier := {q | ∃ i < n, q ∈ bowl n i}
  dots := {q | q ∈ E ∧ q.1 = 0 ∧ ∃ i < n, q ∈ bowl n i}
  isClosed := by
    have : {q : ℂ × ℝ | ∃ i < n, q ∈ bowl n i} = ⋃ i ∈ Finset.range n, bowl n i := by
      ext q
      simp
    rw [this]
    exact isClosed_biUnion_finset fun i _ => isClosed_eq (by
      have := (contDiff_depth (n := n)).continuous
      fun_prop) continuous_const
  isSurfaceAt := by
    rintro p ⟨i, hi, hp⟩
    refine (isSurfaceAt_bowl hp).congr (V := {q | |‖q.1‖ ^ 2 + depth n q.2 - (i + 1) ^ 2| < 1})
      (isOpen_lt (by
        have := (contDiff_depth (n := n)).continuous
        fun_prop) continuous_const) ?_ fun q hq => ⟨?_, fun h => ⟨i, hi, h⟩⟩
    · have hp : ‖p.1‖ ^ 2 + depth n p.2 = (i + 1) ^ 2 := hp
      simp [hp]
    · rintro ⟨j, -, hj⟩
      have h1 : ‖q.1‖ ^ 2 + depth n q.2 = (j + 1) ^ 2 := hj
      have h2 : |(((j + 1) ^ 2 : ℤ) : ℝ) - ((i + 1) ^ 2 : ℤ)| < 1 := by
        push_cast
        rwa [← h1]
      have h3 : |((j + 1) ^ 2 - (i + 1) ^ 2 : ℤ)| < 1 := by exact_mod_cast h2
      rw [Int.abs_lt_one_iff, sub_eq_zero, sq_eq_sq₀ (by positivity) (by positivity)] at h3
      have h4 : j = i := by omega
      rwa [← h4]
  exists_isCompact := by
    refine ⟨Metric.closedBall 0 n, isCompact_closedBall _ _, subset_univ _, ?_⟩
    rintro q ⟨i, hi, hq⟩
    have hq : ‖q.1‖ ^ 2 + depth n q.2 = (i + 1) ^ 2 := hq
    have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    refine ⟨mem_closedBall_zero_iff.2 ((abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans h1),
      mem_univ _⟩
    linarith [depth_nonneg (n := n) (t := q.2)]
  exists_collar := by
    refine ⟨1 / 4, by norm_num, fun z t => ⟨fun ht => iff_of_false ?_ ?_, fun ht => ?_⟩⟩
    · rintro ⟨i, hi, hq⟩
      have hq : ‖z‖ ^ 2 + depth n t = (i + 1) ^ 2 := hq
      have h1 := antitone_depth (n := n) ht.le
      rw [depth_quarter] at h1
      linarith [sq_lt hi, sq_nonneg ‖z‖]
    · rintro ⟨i, hi, -⟩
      exact hi.not_ge (Nat.zero_le i)
    · refine exists_congr fun i => and_congr_right fun _ => ?_
      show ‖z‖ ^ 2 + depth n t = (i + 1) ^ 2 ↔ ‖z‖ = i + 1
      rw [depth_of_ge (by linarith), add_zero, sq_eq_sq₀ (norm_nonneg z) (by positivity)]
  finite_dots := by
    refine ((Finset.range n).finite_toSet.biUnion
      (t := fun i => {q : ℂ × ℝ | q.1 = 0 ∧ q ∈ bowl n i})
      fun i _ => Subsingleton.finite ?_).subset ?_
    · rintro ⟨z, s⟩ ⟨hz, hs⟩ ⟨w, t⟩ ⟨hw, ht⟩
      obtain rfl : z = 0 := hz
      obtain rfl : w = 0 := hw
      simp only [bowl, mem_ofPred_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add] at hs ht
      rw [eq_of_depth_eq (hs.trans ht.symm) (ht.trans_ne (by positivity))]
    · rintro q ⟨-, hq, i, hi, hqi⟩
      exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ⟨hq, hqi⟩
  dots_subset := by
    rintro ⟨z, t⟩ ⟨-, hz, i, hi, hq⟩
    obtain rfl : z = 0 := hz
    refine ⟨⟨i, hi, hq⟩, mem_univ _, ?_⟩
    simp only [bowl, mem_ofPred_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add] at hq
    have := mem_Ioo_of_depth_eq (by positivity) (sq_lt hi) hq
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

end FurtherNotions.AnnularCobordism
