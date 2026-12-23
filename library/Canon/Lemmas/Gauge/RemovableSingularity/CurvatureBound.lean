/-
The curvature and all its covariant derivatives are bounded at a puncture.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.EpsilonRegularity
import Canon.Lemmas.Gauge.RemovableSingularity.Comparison
import Canon.Lemmas.Gauge.RemovableSingularity.Subsolution

/-!
# Bounds on the curvature at a puncture

A connection on a punctured ball of `ℝ⁴` with finite energy has curvature `o(‖x‖⁻²)` by
epsilon-regularity.  If it is anti-self-dual for a metric close to the standard one, comparison of
the subsolution `(|F|² + 1) ^ (3 / 8)` with `‖x‖ ^ (-1 / 4)` and then with a bounded barrier
bounds the curvature, and by induction on the order the same comparison for
`(|D^(k+1) F|² + 1) ^ (5 / 8)`, which is `O(‖x‖ ^ (-5 / 4))` by Bernstein's estimate, bounds all
covariant derivatives.

## Main results

* `Gauge.RemovableSingularity.eventually_sq_mul_le_of_integrableOn`
* `Gauge.RemovableSingularity.exists_covNormSq_le_punctured`
-/

open Set Filter Metric Topology MeasureTheory Gauge.CurvatureEstimates
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Gauge.RemovableSingularity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} {R μ : ℝ} {G : ι → Fin 4 → Fin 4 → Space 4 → ℝ}
  {b : ι → Fin 4 → Fin 4 → Fin 4 → Space 4 → ℝ} {β : InvariantBracket V}
  {a : ι → Fin 4 → Space 4 → V}

/-- Finite energy makes the curvature `o(‖x‖⁻²)` at the puncture. -/
theorem eventually_sq_mul_le_of_integrableOn
    (hs : IsSystem β (ball 0 R \ {0}) G b a μ) (c : ι) (hR : 0 < R)
    (hint : IntegrableOn (covNormSq β (a c) 0) (ball 0 R \ {0})) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ x : Space 4, x ≠ 0 → ‖x‖ < ρ → ‖x‖ ^ 2 * √(covNormSq β (a c) 0 x) ≤ δ := by
  obtain ⟨ε, hε, hε'⟩ := hs.exists_energy_threshold (δ := δ / 4) (by positivity)
  set s : ℕ → Set (Space 4) := fun m => ball 0 (R / (m + 1)) \ {0}
  have hmeas : ∀ m, MeasurableSet (s m) := fun m =>
    measurableSet_ball.diff (measurableSet_singleton 0)
  have hanti : Antitone s := fun i j hij =>
    sdiff_subset_sdiff_left (ball_subset_ball (div_le_div_of_nonneg_left hR.le (by positivity)
      (by gcongr)))
  have hint' : IntegrableOn (covNormSq β (a c) 0) (s 0) := by simpa [s] using hint
  have hlim := tendsto_setIntegral_of_antitone hmeas hanti ⟨0, hint'⟩
  have hinter : ⋂ m, s m = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    rw [mem_iInter] at hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (hx 0).2
    obtain ⟨m, hm⟩ := exists_nat_gt (R / ‖x‖)
    have hxm : ‖x‖ < R / (m + 1) := mem_ball_zero_iff.1 (hx m).1
    rw [lt_div_iff₀ (by positivity)] at hxm
    rw [div_lt_iff₀ hx0] at hm
    nlinarith
  rw [hinter, setIntegral_empty] at hlim
  obtain ⟨m, hm⟩ := (hlim.eventually (ge_mem_nhds hε)).exists
  refine ⟨min (R / (m + 1) / 2) 1, lt_min (by positivity) one_pos, fun x hx hxρ => ?_⟩
  have hxr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hx1 : ‖x‖ < R / (m + 1) / 2 := hxρ.trans_le (min_le_left _ _)
  have hx2 : ‖x‖ < 1 := hxρ.trans_le (min_le_right _ _)
  have hsub : closedBall x (‖x‖ / 2) ⊆ s m := fun y hy => by
    rw [mem_closedBall, dist_eq_norm] at hy
    refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
    · linarith [norm_le_insert' y x]
    · rw [mem_singleton_iff.1 h, zero_sub, norm_neg] at hy
      linarith
  have hball : (∫ y in ball x (‖x‖ / 2), covNormSq β (a c) 0 y) ≤ ε :=
    (setIntegral_mono_set (hint'.mono_set (hanti (Nat.zero_le m)))
      (Eventually.of_forall fun y => covNormSq_nonneg 0 y)
      (ball_subset_closedBall.trans hsub).eventuallyLE).trans hm
  have hle := hε' c x (‖x‖ / 2) (by positivity) (by linarith)
    (hsub.trans (sdiff_subset_sdiff_left (ball_subset_ball (div_le_self hR.le (by simp)))))
    hball x (mem_closedBall_self (by positivity))
  rw [dist_self, sub_zero] at hle
  linarith

/-- A continuous function on a punctured ball is bounded on an annulus in it. -/
theorem exists_bound_on_annulus {φ : Space 4 → ℝ} (hφ : ContinuousOn φ (ball 0 R \ {0}))
    {r s : ℝ} (hr : 0 < r) (hs : s < R) :
    ∃ M, 0 ≤ M ∧ ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ s → φ x ≤ M := by
  set K : Set (Space 4) := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ s}
  have hK : IsCompact K := (isCompact_closedBall (0 : Space 4) s).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun y hy => mem_closedBall_zero_iff.2 hy.2
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hφ.mono fun y hy =>
    ⟨mem_ball_zero_iff.2 (hy.2.trans_lt hs),
      fun h => hr.not_ge (by simpa [mem_singleton_iff.1 h] using hy.1)⟩)
  refine ⟨max M 0, le_max_right _ _, fun x h1 h2 => ?_⟩
  exact ((le_abs_self _).trans (hM x ⟨h1, h2⟩)).trans (le_max_left _ _)

omit [FiniteDimensional ℝ V] in
/-- The powers of the curvature norms are twice continuously differentiable. -/
theorem contDiffAt_rpow_covNormSq (hs : IsSystem β (ball 0 R \ {0}) G b a μ) (c : ι) (k : ℕ)
    (q : ℝ) {x : Space 4} (hx : x ≠ 0) (hxR : ‖x‖ < R) :
    ContDiffAt ℝ 2 (fun y => (covNormSq β (a c) k y + 1) ^ q) x := by
  have hmem : x ∈ ball (0 : Space 4) R \ {0} := ⟨mem_ball_zero_iff.2 hxR, hx⟩
  exact ((((contDiffOn_covNormSq hs.isOpen (hs.smooth c) k).contDiffAt
    (hs.isOpen.mem_nhds hmem)).of_le (WithTop.coe_le_coe.2 le_top)).add
      contDiffAt_const).rpow_const_of_ne
    (by linarith [covNormSq_nonneg (β := β) (a := a c) k x] : covNormSq β (a c) k x + 1 ≠ 0)

omit [FiniteDimensional ℝ V] in
/-- The coefficient matrices of a system are positive semidefinite. -/
theorem posSemidef_of_isSystem (hs : IsSystem β (ball 0 R \ {0}) G b a μ) (c : ι) {x : Space 4}
    (hx : x ≠ 0) (hxR : ‖x‖ < R) : (Matrix.of fun i l => G c i l x).PosSemidef := by
  have hmem : x ∈ ball (0 : Space 4) R \ {0} := ⟨mem_ball_zero_iff.2 hxR, hx⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i l => by simpa using (hs.symm c i l x hmem).symm) fun ξ => ?_
  refine le_of_le_of_eq (hs.quadratic_nonneg c hmem ξ) ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- **Boundedness of the curvature at a puncture.**  For a nearly anti-self-dual solution of
the system on a punctured ball whose curvature is `o(‖x‖⁻²)`. -/
theorem exists_covNormSq_zero_le (hs : IsSystem β (ball 0 R \ {0}) G b a μ) (c : ι) (hR : 0 < R)
    {ν C₀ : ℝ} (hν : ν ≤ 1 / 100000)
    (hG : ∀ x ∈ ball (0 : Space 4) R \ {0}, ∀ i l,
      |G c i l x - (1 : Matrix (Fin 4) (Fin 4) ℝ) i l| ≤ ν)
    (hasd : IsNearlyAsd β (ball 0 R \ {0}) (a c) ν C₀)
    (hgrowth : ∀ ε > 0, ∃ ρ > 0, ∀ x : Space 4, x ≠ 0 → ‖x‖ < ρ →
      ‖x‖ ^ 2 * √(covNormSq β (a c) 0 x) ≤ ε) :
    ∃ r M, 0 < r ∧ r < R ∧ r ≤ 1 ∧
      ∀ x : Space 4, x ≠ 0 → ‖x‖ ≤ r → covNormSq β (a c) 0 x ≤ M := by
  obtain ⟨C, hC0, hC⟩ := exists_lap_rpow_curvature_ge hs c hν hG hasd
  set S : Space 4 → ℝ := covNormSq β (a c) 0
  set φ : Space 4 → ℝ := fun y => (S y + 1) ^ (3 / 8 : ℝ)
  have hS0 : ∀ y, 0 ≤ S y := fun y => covNormSq_nonneg 0 y
  have hf1 : ∀ y, 1 ≤ S y + 1 := fun y => le_add_of_nonneg_left (hS0 y)
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => Real.rpow_nonneg (by linarith [hS0 y]) _
  have hGp : ∀ {s : ℝ}, s ≤ R → ∀ x : Space 4, x ≠ 0 → ‖x‖ < s →
      (Matrix.of fun i l => G c i l x).PosSemidef ∧
        ∀ i l, |G c i l x - (1 : Matrix (Fin 4) (Fin 4) ℝ) i l| ≤ ν := fun hsR x hx hxs =>
    ⟨posSemidef_of_isSystem hs c hx (hxs.trans_le hsR),
      hG x ⟨mem_ball_zero_iff.2 (hxs.trans_le hsR), hx⟩⟩
  -- the growth of `φ`
  have hφg : ∀ ε > 0, ∃ r > 0, ∀ x : Space 4, x ≠ 0 → ‖x‖ < r →
      φ x ≤ ε * (‖x‖ ^ 2) ^ (-(3 / 4) : ℝ) := by
    intro ε hε
    set η : ℝ := √(ε ^ (8 / 3 : ℝ) / 2)
    have hη : 0 < η := Real.sqrt_pos.2 (half_pos (Real.rpow_pos_of_pos hε _))
    obtain ⟨ρ, hρ, hρS⟩ := hgrowth η hη
    refine ⟨min ρ (√η), lt_min hρ (Real.sqrt_pos.2 hη), fun x hx hxr => ?_⟩
    have hr2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
    have h1 : ‖x‖ ^ 2 * √(S x) ≤ η := hρS x hx (hxr.trans_le (min_le_left _ _))
    have h2 : ‖x‖ ^ 2 ≤ η := by
      rw [← Real.sq_sqrt hη.le]
      exact pow_le_pow_left₀ (norm_nonneg _) (hxr.le.trans (min_le_right _ _)) 2
    have hη2 : η ^ 2 = ε ^ (8 / 3 : ℝ) / 2 := Real.sq_sqrt (by positivity)
    have h3 : (S x + 1) * (‖x‖ ^ 2) ^ 2 ≤ ε ^ (8 / 3 : ℝ) := by
      have a1 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt (hS0 x)] at a1
      have a2 := pow_le_pow_left₀ hr2.le h2 2
      linarith
    have h4 := Real.rpow_le_rpow (by have := hS0 x; positivity) h3 (by norm_num : (0 : ℝ) ≤ 3 / 8)
    rw [Real.mul_rpow (by linarith [hS0 x]) (sq_nonneg _), ← Real.rpow_mul hε.le,
      ← Real.rpow_natCast (‖x‖ ^ 2) 2, ← Real.rpow_mul hr2.le] at h4
    norm_num at h4
    rw [Real.rpow_neg hr2.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr2 _)]
    exact h4
  -- the first comparison
  obtain ⟨ρ, hρ, hρS⟩ := hgrowth (1 / (40 * (C + 1))) (by positivity)
  set R₁ : ℝ := min (min (ρ / 2) (R / 2)) (1 / (40 * (C + 1)))
  have hR₁ : 0 < R₁ := lt_min (lt_min (half_pos hρ) (half_pos hR)) (by positivity)
  have hR₁ρ : R₁ < ρ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ)
  have hR₁R : R₁ < R := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hR)
  have hR₁s : R₁ ≤ 1 / (40 * (C + 1)) := min_le_right _ _
  have hR₁1 : R₁ ≤ 1 := hR₁s.trans ((div_le_one (by positivity)).2 (by linarith))
  have hsub1 : ∀ x : Space 4, x ≠ 0 → ‖x‖ < R₁ → -(1 / 20 / ‖x‖ ^ 2) * φ x ≤ lap (G c) φ x := by
    intro x hx hxR
    refine le_trans ?_ (hC x ⟨mem_ball_zero_iff.2 (hxR.trans hR₁R), hx⟩)
    refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) (hφ0 x)
    rw [le_div_iff₀ (pow_pos (norm_pos_iff.2 hx) 2)]
    have h1 := hρS x hx (hxR.trans hR₁ρ)
    have h2 : ‖x‖ ^ 2 ≤ 1 / (40 * (C + 1)) := by
      refine le_trans ?_ (hxR.le.trans hR₁s)
      exact pow_le_of_le_one (norm_nonneg _) (hxR.le.trans hR₁1) two_ne_zero
    calc C * (√(S x) + 1) * ‖x‖ ^ 2 = C * (‖x‖ ^ 2 * √(S x) + ‖x‖ ^ 2) := by ring
      _ ≤ C * (1 / (40 * (C + 1)) + 1 / (40 * (C + 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC0
      _ ≤ (C + 1) * (1 / (40 * (C + 1)) + 1 / (40 * (C + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 20 := by field_simp; ring
  have hcont : ContinuousOn φ (ball 0 R \ {0}) := fun y hy =>
    (contDiffAt_rpow_covNormSq hs c 0 _ hy.2 (mem_ball_zero_iff.1 hy.1)).continuousAt.continuousWithinAt
  obtain ⟨K, hK0, hK⟩ := exists_bound_on_annulus hcont hR₁ hR₁R
  have h1 : ∀ x : Space 4, x ≠ 0 → ‖x‖ ≤ R₁ →
      φ x ≤ K * (‖x‖ ^ 2 / R₁ ^ 2) ^ (-(1 / 8) : ℝ) := fun x hx hxR =>
    le_mul_rpow_of_subsolution (δ := 1 / 20) (ν := ν) (q := 1 / 8) hR₁ hK0 (by norm_num)
      (by norm_num) (by linarith) (hGp hR₁R.le)
      (fun y hy hyR => contDiffAt_rpow_covNormSq hs c 0 _ hy (hyR.trans_lt hR₁R)) hsub1 hφg
      (fun y hy => hK y hy.ge hy.le) hx hxR
  -- the second comparison
  set K' : ℝ := (K / (R₁ ^ 2) ^ (-(1 / 8) : ℝ)) ^ (8 / 3 : ℝ)
  have hK'0 : 0 ≤ K' := Real.rpow_nonneg (div_nonneg hK0 (Real.rpow_nonneg (sq_nonneg _) _)) _
  have h2 : ∀ x : Space 4, x ≠ 0 → ‖x‖ ≤ R₁ →
      C * (√(S x) + 1) ≤ 2 * C * K' * (‖x‖ ^ 2) ^ (-(3 / 4) : ℝ) := by
    intro x hx hxR
    have hr2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
    have h := h1 x hx hxR
    rw [Real.div_rpow hr2.le (sq_nonneg _), ← mul_div_assoc, mul_div_right_comm] at h
    have hf := Real.rpow_le_rpow (hφ0 x) h (by norm_num : (0 : ℝ) ≤ 8 / 3)
    rw [Real.mul_rpow (div_nonneg hK0 (Real.rpow_nonneg (sq_nonneg _) _))
      (Real.rpow_nonneg hr2.le _), ← Real.rpow_mul (by linarith [hS0 x]),
      ← Real.rpow_mul hr2.le] at hf
    norm_num at hf
    have hle : (‖x‖ ^ 2) ^ (-(1 / 3) : ℝ) ≤ (‖x‖ ^ 2) ^ (-(3 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr2
        (pow_le_one₀ (norm_nonneg _) (hxR.trans hR₁1)) (by norm_num)
    have hf' : S x + 1 ≤ K' * (‖x‖ ^ 2) ^ (-(3 / 4) : ℝ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hle hK'0)
      simp only [K']
      norm_num
      exact hf
    have hsq : √(S x) + 1 ≤ 2 * (S x + 1) := by
      nlinarith [Real.sq_sqrt (hS0 x), sq_nonneg (√(S x) - 1), hS0 x]
    have := mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left hf' two_pos.le)) hC0
    linarith
  set R₂ : ℝ := min R₁ ((1 / (8 * C * K' + 1)) ^ 2)
  have hR₂ : 0 < R₂ := lt_min hR₁ (by positivity)
  have hCR : 2 * (2 * C * K') * R₂ ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
    have hCK : 0 ≤ C * K' := mul_nonneg hC0 hK'0
    rw [← Real.sqrt_eq_rpow]
    have h : √R₂ ≤ 1 / (8 * C * K' + 1) :=
      (Real.sqrt_le_iff.2 ⟨by positivity, min_le_right _ _⟩)
    calc 2 * (2 * C * K') * √R₂ ≤ 2 * (2 * C * K') * (1 / (8 * C * K' + 1)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
          linarith
  have hR₂R : R₂ < R := (min_le_left _ _).trans_lt hR₁R
  have hsub2 : ∀ x : Space 4, x ≠ 0 → ‖x‖ < R₂ →
      -(2 * C * K' * (‖x‖ ^ 2) ^ (-(3 / 4) : ℝ)) * φ x ≤ lap (G c) φ x := by
    intro x hx hxR
    refine le_trans ?_ (hC x ⟨mem_ball_zero_iff.2 (hxR.trans hR₂R), hx⟩)
    exact mul_le_mul_of_nonneg_right
      (neg_le_neg (h2 x hx (hxR.le.trans (min_le_left _ _)))) (hφ0 x)
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_bound_on_annulus hcont hR₂ hR₂R
  refine ⟨R₂, (2 * K₂) ^ (8 / 3 : ℝ), hR₂, hR₂R, (min_le_left _ _).trans hR₁1, fun x hx hxR => ?_⟩
  have hφb : φ x ≤ 2 * K₂ := le_of_subsolution (ν := ν) hR₂ hK₂0 (by positivity) (by linarith) hCR
    (hGp hR₂R.le) (fun y hy hyR => contDiffAt_rpow_covNormSq hs c 0 _ hy (hyR.trans_lt hR₂R))
    hsub2 hφg (fun y hy => hK₂ y hy.ge hy.le) hx hxR
  have hf := Real.rpow_le_rpow (hφ0 x) hφb (by norm_num : (0 : ℝ) ≤ 8 / 3)
  rw [← Real.rpow_mul (by linarith [hS0 x])] at hf
  norm_num at hf
  linarith

/-- **All covariant derivatives of the curvature are bounded at a puncture.**  For a finite
energy solution of the system on a punctured ball, nearly anti-self-dual and with coefficients
close to the identity, one radius serves every order. -/
theorem exists_covNormSq_le_punctured (hs : IsSystem β (ball 0 R \ {0}) G b a μ) (c : ι)
    (hR : 0 < R) {ν C₀ : ℝ} (hν : ν ≤ 1 / 100000) (hμ : 99 / 100 ≤ μ)
    (hG : ∀ x ∈ ball (0 : Space 4) R \ {0}, ∀ i l,
      |G c i l x - (1 : Matrix (Fin 4) (Fin 4) ℝ) i l| ≤ ν)
    (hasd : IsNearlyAsd β (ball 0 R \ {0}) (a c) ν C₀)
    (hint : IntegrableOn (covNormSq β (a c) 0) (ball 0 R \ {0})) :
    ∃ r, 0 < r ∧ r < R ∧ ∀ k, ∃ M, ∀ x : Space 4, x ≠ 0 → ‖x‖ ≤ r →
      covNormSq β (a c) k x ≤ M := by
  obtain ⟨r, M₀, hr, hrR, hr1, hM₀⟩ := exists_covNormSq_zero_le hs c hR hν hG hasd
    fun ε hε => eventually_sq_mul_le_of_integrableOn hs c hR hint hε
  suffices ∀ k, ∃ M, ∀ j ≤ k, ∀ x : Space 4, x ≠ 0 → ‖x‖ ≤ r → covNormSq β (a c) j x ≤ M from
    ⟨r, hr, hrR, fun k => (this k).imp fun M hM => hM k le_rfl⟩
  intro k
  induction k with
  | zero => exact ⟨M₀, fun j hj => Nat.le_zero.1 hj ▸ hM₀⟩
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨C', hC'0, hC'⟩ := hs.exists_covNormSq_succ_le k M
    obtain ⟨C, hC0, hC⟩ := exists_lap_rpow_covNormSq_ge hs c (by linarith) hμ hG k M
    set S : Space 4 → ℝ := covNormSq β (a c) (k + 1)
    set φ : Space 4 → ℝ := fun y => (S y + 1) ^ (5 / 8 : ℝ)
    have hS0 : ∀ y, 0 ≤ S y := fun y => covNormSq_nonneg _ y
    have hφ0 : ∀ y, 0 ≤ φ y := fun y => Real.rpow_nonneg (by linarith [hS0 y]) _
    have hbern : ∀ x : Space 4, x ≠ 0 → ‖x‖ ≤ r / 2 → S x + 1 ≤ (4 * C' + 1) / ‖x‖ ^ 2 := by
      intro x hx hxr
      have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hball : ∀ y ∈ closedBall x (‖x‖ / 2), y ≠ 0 ∧ ‖y‖ ≤ r := fun y hy => by
        rw [mem_closedBall, dist_eq_norm] at hy
        refine ⟨fun h => ?_, by linarith [norm_le_insert' y x]⟩
        rw [h, zero_sub, norm_neg] at hy
        linarith
      have h := hC' c x (‖x‖ / 2) (by positivity) (by linarith)
        (fun y hy => ⟨mem_ball_zero_iff.2 ((hball y hy).2.trans_lt hrR), (hball y hy).1⟩)
        (fun j hj y hy => hM j hj y (hball y hy).1 (hball y hy).2) x
        (mem_closedBall_self (by positivity))
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at h
      have : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      nlinarith
    set A : ℝ := (4 * C' + 1) ^ (5 / 8 : ℝ)
    have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
    have hφg : ∀ ε > 0, ∃ s > 0, ∀ x : Space 4, x ≠ 0 → ‖x‖ < s →
        φ x ≤ ε * (‖x‖ ^ 2) ^ (-(3 / 4) : ℝ) := by
      intro ε hε
      refine ⟨min (r / 2) ((ε / A) ^ 4), lt_min (half_pos hr) (by positivity), fun x hx hxs => ?_⟩
      have hr2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
      refine (Real.rpow_le_rpow (by linarith [hS0 x]) (hbern x hx (hxs.le.trans (min_le_left _ _)))
        (by norm_num)).trans ?_
      have he : ((4 * C' + 1) / ‖x‖ ^ 2) ^ (5 / 8 : ℝ) =
          A * (‖x‖ ^ 2) ^ (1 / 8 : ℝ) * (‖x‖ ^ 2) ^ (-(3 / 4) : ℝ) := by
        rw [Real.div_rpow (by positivity) hr2.le, mul_assoc, ← Real.rpow_add hr2,
          div_eq_mul_inv, ← Real.rpow_neg hr2.le]
        norm_num [A]
      rw [he]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr2.le _)
      rw [← le_div_iff₀' hA, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      have h := Real.rpow_le_rpow (norm_nonneg x) (hxs.le.trans (min_le_right _ _))
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (ε / A) 4, ← Real.rpow_mul (div_pos hε hA).le] at h
      norm_num at h ⊢
      exact h
    set R₃ : ℝ := min (r / 2) ((1 / (4 * C + 1)) ^ 2)
    have hR₃ : 0 < R₃ := lt_min (half_pos hr) (by positivity)
    have hR₃r : R₃ ≤ r := (min_le_left _ _).trans (by linarith)
    have hR₃R : R₃ < R := hR₃r.trans_lt hrR
    have hCR : 2 * C * R₃ ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have h : √R₃ ≤ 1 / (4 * C + 1) := Real.sqrt_le_iff.2 ⟨by positivity, min_le_right _ _⟩
      calc 2 * C * √R₃ ≤ 2 * C * (1 / (4 * C + 1)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
    have hsub : ∀ x : Space 4, x ≠ 0 → ‖x‖ < R₃ →
        -(C * (‖x‖ ^ 2) ^ (-(3 / 4) : ℝ)) * φ x ≤ lap (G c) φ x := by
      intro x hx hxR
      refine le_trans ?_ (hC x ⟨mem_ball_zero_iff.2 (hxR.trans hR₃R), hx⟩
        fun j hj => hM j hj x hx (hxR.le.trans hR₃r))
      refine mul_le_mul_of_nonneg_right (neg_le_neg (le_mul_of_one_le_right hC0 ?_)) (hφ0 x)
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (pow_pos (norm_pos_iff.2 hx) 2)
        (pow_le_one₀ (norm_nonneg _) (hxR.le.trans (hR₃r.trans hr1))) (by norm_num)
    have hcont : ContinuousOn φ (ball 0 R \ {0}) := fun y hy =>
      (contDiffAt_rpow_covNormSq hs c (k + 1) _ hy.2
        (mem_ball_zero_iff.1 hy.1)).continuousAt.continuousWithinAt
    obtain ⟨K, hK0, hK⟩ := exists_bound_on_annulus hcont hR₃ hrR
    refine ⟨max M (max ((2 * K) ^ (8 / 5 : ℝ)) (K ^ (8 / 5 : ℝ))), fun j hj x hx hxr => ?_⟩
    rcases Nat.le_succ_iff.1 hj with hj | rfl
    · exact (hM j hj x hx hxr).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have key : ∀ {B : ℝ}, φ x ≤ B → S x ≤ B ^ (8 / 5 : ℝ) := fun {B} hB => by
      have hf := Real.rpow_le_rpow (hφ0 x) hB (by norm_num : (0 : ℝ) ≤ 8 / 5)
      rw [← Real.rpow_mul (by linarith [hS0 x])] at hf
      norm_num at hf
      linarith
    rcases le_total ‖x‖ R₃ with hx3 | hx3
    · refine (key ?_).trans (le_max_left _ _)
      exact le_of_subsolution (ν := ν) hR₃ hK0 hC0 (by linarith) hCR
        (fun y hy hyR => ⟨posSemidef_of_isSystem hs c hy (hyR.trans hR₃R),
          hG y ⟨mem_ball_zero_iff.2 (hyR.trans hR₃R), hy⟩⟩)
        (fun y hy hyR => contDiffAt_rpow_covNormSq hs c (k + 1) _ hy (hyR.trans_lt hR₃R))
        hsub hφg (fun y hy => hK y hy.ge (hy.le.trans hR₃r)) hx hx3
    · exact (key (hK x hx3 hxr)).trans (le_max_right _ _)

end Gauge.RemovableSingularity
