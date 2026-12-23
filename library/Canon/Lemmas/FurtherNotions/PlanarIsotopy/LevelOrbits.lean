/-
Regular levels in the plane as smooth curves.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Topology.OrbitPieces
import Canon.Skein.Planar.Tangle
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-!
# Regular levels in the plane as smooth curves

A compact set which is locally a regular level of smooth functions is the union of finitely many
disjoint smooth curves.

## Main definitions

* `FurtherNotions.PlanarIsotopy.turnedGradient`: the gradient turned by a right angle.

## Main results

* `FurtherNotions.PlanarIsotopy.exists_levelFunction`: local equations of a compact set give one
  equation.
* `FurtherNotions.PlanarIsotopy.exists_box`: near a regular point a level is an orbit.
* `FurtherNotions.PlanarIsotopy.exists_isLocallyOrbit`: the flow.
* `FurtherNotions.PlanarIsotopy.exists_curveSystem_of_isLocallyOrbit`: a compact set which is locally an
  orbit is a union of curves.
-/

open Set Filter Topology Complex PlanarAlgebra
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Functions with a given zero set

Let a subset of the plane be near each of its points in a compact set the regular zero set of a
smooth function, which is positive on the same side everywhere. Then it is the regular zero set of
one function near the compact set. -/

section LevelFunction

variable {K S P : Set ℂ}

/-- The function `f` vanishes at `q` exactly on `S` and is positive there exactly on `P`. -/
def HasSide (S P : Set ℂ) (f : ℂ → ℝ) (q : ℂ) : Prop :=
  (q ∈ S ↔ f q = 0) ∧ (q ∉ S → (q ∈ P ↔ 0 < f q))

/-- **A function with a given regular zero set.** -/
theorem exists_levelFunction (hK : IsCompact K) (hKS : K ⊆ S)
    (h : ∀ p ∈ K, ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ fderiv ℝ f p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, HasSide S P f q) :
    ∃ F : ℂ → ℝ, ContDiff ℝ ∞ F ∧ ∀ p ∈ K, fderiv ℝ F p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, HasSide S P F q := by
  classical
  have h₁ : ∀ p, ∃ (f : ℂ → ℝ) (χ : ContDiffBump p), p ∈ K → ContDiff ℝ ∞ f ∧
      ∀ q ∈ Metric.ball p χ.rOut, fderiv ℝ f q ≠ 0 ∧ HasSide S P f q := fun p => by
    by_cases hp : p ∈ K
    · obtain ⟨f, hf, hfp, hfS⟩ := h p hp
      have h₂ : ∀ᶠ q in 𝓝 p, fderiv ℝ f q ≠ 0 :=
        (hf.continuous_fderiv (by simp)).continuousAt.eventually_ne hfp
      obtain ⟨r, hr, h₃⟩ := Metric.eventually_nhds_iff_ball.1 (h₂.and hfS)
      exact ⟨f, ⟨r / 2, r, half_pos hr, half_lt_self hr⟩, fun _ => ⟨hf, h₃⟩⟩
    · exact ⟨0, ⟨1, 2, one_pos, one_lt_two⟩, fun h => absurd h hp⟩
  choose f χ hfχ using h₁
  obtain ⟨t, ht, htK⟩ := hK.elim_nhds_subcover (fun p => Metric.ball p (χ p).rIn)
    fun p _ => Metric.ball_mem_nhds p (χ p).rIn_pos
  have hf : ∀ p ∈ t, ContDiff ℝ ∞ fun q => χ p q * f p q := fun p hp =>
    (χ p).contDiff.mul (hfχ p (ht p hp)).1
  -- the signs of the terms
  have hside : ∀ p ∈ t, ∀ q, (q ∈ S → χ p q * f p q = 0) ∧ (q ∉ S → q ∈ P → 0 ≤ χ p q * f p q) ∧
      (q ∉ S → q ∉ P → χ p q * f p q ≤ 0) := fun p hp q => by
    by_cases hq : q ∈ Metric.ball p (χ p).rOut
    · obtain ⟨-, h₂, h₃⟩ := (hfχ p (ht p hp)).2 q hq
      refine ⟨fun hS => ?_, fun hS hP => mul_nonneg (χ p).nonneg ((h₃ hS).1 hP).le, fun hS hP =>
        mul_nonpos_of_nonneg_of_nonpos (χ p).nonneg (not_lt.1 fun h => hP ((h₃ hS).2 h))⟩
      rw [h₂.1 hS, mul_zero]
    · have h₂ : χ p q = 0 := (χ p).zero_of_le_dist (not_lt.1 hq)
      simp [h₂]
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℝ, F = fun q => ∑ p ∈ t, χ p q * f p q := ⟨_, rfl⟩
  have hFs : ContDiff ℝ ∞ F := hF ▸ ContDiff.sum hf
  refine ⟨F, hFs, fun w hw => ?_⟩
  obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 (htK hw)
  obtain ⟨hfp, hfpS⟩ := hfχ p (ht p hp)
  -- near `w` the function is at least as large as one of the terms
  have hnear : ∀ q ∈ Metric.ball p (χ p).rIn, HasSide S P (f p) q ∧ (q ∈ S → F q = 0) ∧
      (q ∉ S → q ∈ P → f p q ≤ F q) ∧ (q ∉ S → q ∉ P → F q ≤ f p q) := fun q hq => by
    have h₂ : f p q = χ p q * f p q := by
      rw [(χ p).one_of_mem_closedBall (Metric.ball_subset_closedBall hq), one_mul]
    refine ⟨(hfpS q (Metric.ball_subset_ball (χ p).rIn_lt_rOut.le hq)).2, fun hS => ?_,
      fun hS hP => ?_, fun hS hP => ?_⟩
    · rw [hF]
      exact Finset.sum_eq_zero fun p hp => (hside p hp q).1 hS
    · rw [h₂, hF]
      exact Finset.single_le_sum (f := fun p => χ p q * f p q)
        (fun p hp => (hside p hp q).2.1 hS hP) hp
    · have h₃ := Finset.single_le_sum (f := fun p => -(χ p q * f p q))
        (fun p hp => neg_nonneg.2 ((hside p hp q).2.2 hS hP)) hp
      rw [Finset.sum_neg_distrib, neg_le_neg_iff] at h₃
      rw [h₂, hF]
      exact h₃
  have hball := Metric.isOpen_ball.mem_nhds hwp
  refine ⟨fun h₀ => ?_, ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, 0 < fderiv ℝ (f p) w u := by
      by_contra! h₂
      refine (hfpS w (Metric.ball_subset_ball (χ p).rIn_lt_rOut.le hwp)).1
        (ContinuousLinearMap.ext fun u => le_antisymm (h₂ u) ?_)
      have h₃ := h₂ (-u)
      rw [map_neg, neg_nonpos] at h₃
      exact h₃
    have h₂ : HasDerivAt (fun s : ℝ => w + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
    have h₃ : ∀ {g : ℂ → ℝ}, ContDiff ℝ ∞ g →
        HasDerivAt (fun s : ℝ => g (w + s • u)) (fderiv ℝ g w u) 0 := fun {g} hg => by
      have h₄ : HasFDerivAt g (fderiv ℝ g w) (w + (0 : ℝ) • u) := by
        rw [zero_smul, add_zero]
        exact (hg.differentiable (by simp) w).hasFDerivAt
      exact h₄.comp_hasDerivAt 0 h₂
    have h₄ := (h₃ hfp).tendsto_slope.eventually (lt_mem_nhds hu)
    have hneg : fderiv ℝ F w u - fderiv ℝ (f p) w u < 0 := by
      rw [h₀]
      simpa using hu
    have h₅ := ((h₃ hFs).sub (h₃ hfp)).tendsto_slope.eventually (gt_mem_nhds hneg)
    have h₆ : ∀ᶠ s in 𝓝 (0 : ℝ), w + s • u ∈ Metric.ball p (χ p).rIn :=
      h₂.continuousAt.eventually (by simp only [zero_smul, add_zero]; exact hball)
    have h₇ : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun s hs => ne_of_gt hs
    obtain ⟨s, h₈, h₉, h₁₀, hs⟩ := ((h₄.filter_mono h₇).and ((h₅.filter_mono h₇).and
      ((h₆.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
    have hs : 0 < s := hs
    have hfw : f p w = 0 := (hnear w hwp).1.1.1 (hKS hw)
    have hFw : F w = 0 := (hnear w hwp).2.1 (hKS hw)
    simp only [slope_def_field, Pi.sub_apply, zero_smul, add_zero, hfw, hFw, sub_zero] at h₈ h₉
    have h₁₁ := (div_pos_iff_of_pos_right hs).1 h₈
    have h₁₂ := not_le.1 fun h => h₉.not_ge (div_nonneg h hs.le)
    obtain ⟨⟨h₁₃, h₁₄⟩, -, h₁₅, -⟩ := hnear _ h₁₀
    have hS : w + s • u ∉ S := fun h => h₁₁.ne' (h₁₃.1 h)
    linarith [h₁₅ hS ((h₁₄ hS).2 h₁₁)]
  · filter_upwards [hball] with q hq
    obtain ⟨⟨h₂, h₃⟩, h₄, h₅, h₆⟩ := hnear q hq
    have h₇ : q ∉ S → q ∉ P → F q < 0 := fun hS hP => (h₆ hS hP).trans_lt
      (lt_of_le_of_ne (not_lt.1 fun h => hP ((h₃ hS).2 h)) fun h => hS (h₂.2 h))
    have h₈ : q ∉ S → q ∈ P → 0 < F q := fun hS hP => ((h₃ hS).1 hP).trans_le (h₅ hS hP)
    refine ⟨⟨h₄, fun h₉ => ?_⟩, fun hS => ⟨h₈ hS, fun h₉ => ?_⟩⟩
    · by_contra hS
      by_cases hP : q ∈ P
      exacts [(h₈ hS hP).ne' h₉, (h₇ hS hP).ne h₉]
    · by_contra hP
      exact (h₇ hS hP).not_gt h₉

end LevelFunction

/-! ### Levels in the plane as orbits

A compact piece of a regular level of a smooth function on the plane, with ends where a second
function cuts it off transversally, is locally a piece of an orbit of a smooth flow. -/

section LevelOrbits

variable {F : ℂ → ℝ} {K E : Set ℂ}

/-- A linear function on the plane that vanishes on two perpendicular vectors is zero. -/
theorem eq_zero_of_apply_I_mul {L : ℂ →L[ℝ] ℝ} {u : ℂ} (hu : u ≠ 0) (h₁ : L u = 0)
    (h₂ : L (I * u) = 0) : L = 0 := by
  refine ContinuousLinearMap.ext fun w => ?_
  have h₃ : w = (w / u).re • u + (w / u).im • (I * u) := by
    rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ w hu]
  rw [h₃, map_add, map_smul, map_smul, h₁, h₂, smul_zero, smul_zero, add_zero]
  rfl

/-- **Flow box.** Near a regular point a level of a function is an orbit of any field along which
the function does not change. -/
theorem exists_box (hF : ContDiff ℝ 1 F) {W : ℂ → ℂ} (hW : Continuous W) {x : ℝ → ℂ}
    (hx : ∀ t, HasDerivAt x (W (x t)) t) (hFW : ∀ z, fderiv ℝ F z (W z) = 0)
    (hp : fderiv ℝ F (x 0) ≠ 0) (hWp : W (x 0) ≠ 0) {N : Set ℂ} (hN : N ∈ 𝓝 (x 0)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε > 0, ε ≤ δ ∧ ∃ U ⊆ N, IsOpen U ∧ x 0 ∈ U ∧ InjOn x (Ioo (-ε) ε) ∧
      ∀ q, q ∈ U ∧ F q = F (x 0) ↔ ∃ t ∈ Ioo (-ε) ε, x t = q := by
  set u := W (x 0) with hu
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hFd : ∀ z, HasFDerivAt F (fderiv ℝ F z) z := fun z =>
    (hF.differentiable one_ne_zero z).hasFDerivAt
  -- the function is constant along the orbit
  have hconst : ∀ t, F (x t) = F (x 0) := fun t => by
    have h₁ : ∀ s, HasDerivAt (fun s => F (x s)) 0 s := fun s => by
      have h₂ := (hFd (x s)).comp_hasDerivAt s (hx s)
      rwa [hFW] at h₂
    exact is_const_of_deriv_eq_zero (fun s => (h₁ s).differentiableAt) (fun s => (h₁ s).deriv) t 0
  -- the coordinate along the orbit
  let ℓ : ℂ →L[ℝ] ℝ := reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj u))
  have hℓ (w : ℂ) : ℓ w = (conj u * w).re := rfl
  have hn : fderiv ℝ F (x 0) (I * u) ≠ 0 := fun h => hp (eq_zero_of_apply_I_mul hWp (hFW _) h)
  have h₁ : ∀ᶠ z in 𝓝 (x 0), fderiv ℝ F z (I * u) ≠ 0 ∧ z ∈ N :=
    ((((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt).eventually_ne
      hn).and hN
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h₁
  have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), x t ∈ Metric.ball (x 0) r ∧ 0 < ℓ (W (x t)) := by
    refine (hxc.continuousAt.eventually (Metric.ball_mem_nhds _ hr)).and ?_
    refine ((ℓ.continuous.comp (hW.comp hxc)).continuousAt).eventually (lt_mem_nhds ?_)
    change 0 < (conj u * u).re
    rw [mul_comm, mul_conj, ofReal_re]
    exact normSq_pos.2 hWp
  obtain ⟨ε₀, hε₀, h₃⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h₂
  obtain ⟨ε, hε, hεδ, h₄⟩ : ∃ ε > 0, ε ≤ δ ∧ ∀ t ∈ Icc (-ε) ε, x t ∈ Metric.ball (x 0) r ∧
      0 < ℓ (W (x t)) := by
    refine ⟨min ε₀ δ, lt_min hε₀ hδ, min_le_right _ _, fun t ht => h₃ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.2 ht).trans (min_le_left _ _)
  have hℓx : ∀ t, HasDerivAt (fun t => ℓ (x t)) (ℓ (W (x t))) t := fun t =>
    ℓ.hasFDerivAt.comp_hasDerivAt t (hx t)
  have hcont : ContinuousOn (fun t => ℓ (x t)) (Icc (-ε) ε) := (ℓ.continuous.comp hxc).continuousOn
  have hmono : StrictMonoOn (fun t => ℓ (x t)) (Icc (-ε) ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun t ht => ?_
    rw [(hℓx t).deriv]
    exact (h₄ t (interior_subset ht)).2
  have hend : -ε ∈ Icc (-ε) ε ∧ ε ∈ Icc (-ε) ε := ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩
  refine ⟨ε, hε, hεδ, Metric.ball (x 0) r ∩ ℓ ⁻¹' Ioo (ℓ (x (-ε))) (ℓ (x ε)),
    fun q hq => (hball q hq.1).2, Metric.isOpen_ball.inter (isOpen_Ioo.preimage ℓ.continuous),
    ⟨Metric.mem_ball_self hr, hmono hend.1 ⟨by linarith, hε.le⟩ (by linarith),
      hmono ⟨by linarith, hε.le⟩ hend.2 hε⟩, ?_, fun q => ⟨?_, ?_⟩⟩
  · exact fun s hs t ht h => hmono.injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
      (congrArg ℓ h)
  · rintro ⟨⟨hqr, hqℓ⟩, hqF⟩
    obtain ⟨t, ht, htq⟩ := intermediate_value_Ioo (by linarith : -ε ≤ ε) hcont hqℓ
    refine ⟨t, ht, ?_⟩
    by_contra hne
    -- the function has a critical point between the two points
    obtain ⟨w, rfl⟩ : ∃ w, q = x t + w := ⟨q - x t, (add_sub_cancel _ _).symm⟩
    have hw : ℓ w = 0 := by simpa using htq
    obtain ⟨a, ha⟩ : ∃ a : ℝ, w = a • (I * u) := by
      refine ⟨(w / u).im, ?_⟩
      have h₅ : (w / u).re = 0 := by
        rw [div_eq_mul_inv, inv_def, mul_left_comm, ← mul_assoc, re_mul_ofReal, ← hℓ, hw, zero_mul]
      calc w = (w / u) * u := (div_mul_cancel₀ w hWp).symm
        _ = _ := by
          conv_lhs => rw [← re_add_im (w / u), h₅, ofReal_zero, zero_add, mul_assoc]
          rw [real_smul]
    have h₅ : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => F (x t + τ • w)) (fderiv ℝ F (x t + τ • w) w) τ :=
      fun τ => by
        have h₆ : HasDerivAt (fun τ : ℝ => x t + τ • w) w τ := by
          simpa using ((hasDerivAt_id τ).smul_const w).const_add (x t)
        exact (hFd _).comp_hasDerivAt τ h₆
    obtain ⟨τ, hτ, h₆⟩ := exists_hasDerivAt_eq_zero zero_lt_one
      (fun τ _ => (h₅ τ).continuousAt.continuousWithinAt) (by simp [hqF, hconst]) fun τ _ => h₅ τ
    have h₇ : x t + τ • w ∈ Metric.ball (x 0) r := by
      have h₈ := (convex_ball (x 0) r) (h₄ t (Ioo_subset_Icc_self ht)).1 hqr
        (sub_nonneg.2 hτ.2.le) hτ.1.le (sub_add_cancel _ _)
      convert h₈ using 1
      module
    rw [ha, map_smul, smul_eq_mul, ← ha] at h₆
    rcases mul_eq_zero.1 h₆ with h₈ | h₈
    · exact hne (by rw [ha, h₈, zero_smul, add_zero])
    · exact (hball _ h₇).1 h₈
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨(h₄ t (Ioo_subset_Icc_self ht)).1, hmono hend.1 (Ioo_subset_Icc_self ht) ht.1,
      hmono (Ioo_subset_Icc_self ht) hend.2 ht.2⟩, hconst t⟩

/-- The gradient of a function on the plane, turned by a right angle. -/
def turnedGradient (F : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨-fderiv ℝ F z I, fderiv ℝ F z 1⟩

/-- The turned gradient is tangent to the levels of the function. -/
theorem fderiv_turnedGradient (F : ℂ → ℝ) (z : ℂ) : fderiv ℝ F z (turnedGradient F z) = 0 := by
  have h (w : ℂ) : fderiv ℝ F z w = w.re * fderiv ℝ F z 1 + w.im * fderiv ℝ F z I := by
    conv_lhs => rw [← re_add_im w, ← mul_one (w.re : ℂ), ← real_smul, ← real_smul, map_add,
      map_smul, map_smul]
    rfl
  rw [h, turnedGradient]
  ring

/-- The turned gradient does not vanish where the derivative of the function does not. -/
theorem turnedGradient_ne_zero {z : ℂ} (h : fderiv ℝ F z ≠ 0) : turnedGradient F z ≠ 0 := by
  intro h₁
  refine h (eq_zero_of_apply_I_mul one_ne_zero (congrArg im h₁) ?_)
  rw [mul_one]
  exact neg_eq_zero.1 (congrArg re h₁)

/-- The turned gradient of a smooth function is smooth. -/
theorem contDiff_turnedGradient (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (turnedGradient F) := by
  have h (w : ℂ) : ContDiff ℝ ∞ fun z => fderiv ℝ F z w :=
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  exact equivRealProdCLM.symm.contDiff.comp ((h I).neg.prodMk (h 1))

/-- **A piece of a regular level is locally an orbit of a flow.** The compact set `K` is near its
points a level of `F`, cut off at the points of `E` where another function changes its sign. -/
theorem exists_isLocallyOrbit (hF : ContDiff ℝ ∞ F) (hK : IsCompact K) (hEK : E ⊆ K)
    (hreg : ∀ p ∈ K, fderiv ℝ F p ≠ 0) (hint : ∀ p ∈ K \ E, ∀ᶠ q in 𝓝 p, q ∈ K ↔ F q = F p)
    (hedge : ∀ p ∈ E, ∃ g : ℂ → ℝ, DifferentiableAt ℝ g p ∧ g p = 0 ∧
      fderiv ℝ g p (turnedGradient F p) ≠ 0 ∧ ∀ᶠ q in 𝓝 p, q ∈ K ↔ F q = F p ∧ 0 ≤ g q) :
    ∃ (ϕ : Flow ℝ ℂ) (W : ℂ → ℂ), ϕ.IsLocallyOrbit K E ∧ (∀ z, ContDiff ℝ ∞ fun t => ϕ t z) ∧
      (∀ z t, HasDerivAt (fun t => ϕ t z) (W (ϕ t z)) t) ∧ (∀ z ∈ K, ∀ t, W (ϕ t z) ≠ 0) ∧
        ∀ z ∈ K, W z = turnedGradient F z := by
  obtain ⟨W, hW, hWc, hWK, hWF⟩ : ∃ W : ℂ → ℂ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      (∀ p ∈ K, W p = turnedGradient F p) ∧ ∀ z, fderiv ℝ F z (W z) = 0 := by
    obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
    let χ : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
    refine ⟨fun z => χ z • turnedGradient F z, χ.contDiff.smul (contDiff_turnedGradient hF),
      χ.hasCompactSupport.smul_right, fun p hp => ?_, fun z => ?_⟩
    · simp only [χ.one_of_mem_closedBall (hKR hp), one_smul]
    · rw [map_smul, fderiv_turnedGradient, smul_zero]
  obtain ⟨Θ, hΘ, hΘ₀, hΘd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hW hWc
  let ϕ : Flow ℝ ℂ := ⟨Θ, hΘ.continuous, hadd, hΘ₀⟩
  have hW₀ : ∀ p ∈ K, W p ≠ 0 := fun p hp => by
    rw [hWK p hp]
    exact turnedGradient_ne_zero (hreg p hp)
  have hbox : ∀ p ∈ K, ∀ N ∈ 𝓝 p, ∀ δ > 0, ∃ ε > 0, ε ≤ δ ∧ ∃ U ⊆ N, IsOpen U ∧ p ∈ U ∧
      InjOn (fun t => ϕ t p) (Ioo (-ε) ε) ∧
        ∀ q, q ∈ U ∧ F q = F p ↔ ∃ t ∈ Ioo (-ε) ε, ϕ t p = q := fun p hp N hN δ hδ => by
    have h := exists_box (hF.of_le (by simp)) hW.continuous (hΘd · p) hWF (N := N) (δ := δ)
    rw [hΘ₀] at h
    exact h (hreg p hp) (hW₀ p hp) hN hδ
  refine ⟨ϕ, W, ⟨hK, fun p hp => ?_, fun p hp => ?_⟩, fun z => hΘ.comp (contDiff_id.prodMk
    contDiff_const), fun z t => hΘd t z, fun z hz t h₁ => ?_, hWK⟩
  · obtain ⟨ε, hε, -, U, hUN, hU, hpU, hinj, h⟩ := hbox p hp.1 _ (hint p hp) 1 one_pos
    refine ⟨ε, hε, U, hU, hpU, Set.ext fun q => ?_, hinj⟩
    rw [mem_image, ← h, mem_inter_iff, and_comm]
    exact and_congr_right fun hq => hUN hq
  · obtain ⟨g, hg, hg₀, hgd, hgK⟩ := hedge p hp
    rw [← hWK p (hEK hp)] at hgd
    have h₁ : HasDerivAt (fun t => g (ϕ t p)) (fderiv ℝ g p (W p)) 0 := by
      have h₂ := hΘd 0 p
      rw [hΘ₀] at h₂
      have h₃ : HasFDerivAt g (fderiv ℝ g p) (Θ 0 p) := by
        rw [hΘ₀]
        exact hg.hasFDerivAt
      exact h₃.comp_hasDerivAt 0 h₂
    obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * fderiv ℝ g p (W p) := by
      rcases lt_or_gt_of_ne hgd with h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ g (ϕ t p) ↔ 0 ≤ σ * t := by
      have h₃ := (h₁.tendsto_slope.const_mul σ).eventually (lt_mem_nhds hσd)
      filter_upwards [eventually_nhdsWithin_iff.1 h₃] with t ht
      rcases eq_or_ne t 0 with rfl | ht₀
      · rw [ϕ.map_zero_apply, hg₀, mul_zero]
      · have h₄ := ht ht₀
        rw [slope_def_field, ϕ.map_zero_apply, hg₀, sub_zero, sub_zero] at h₄
        have h₅ : 0 < σ * t * g (ϕ t p) := by
          have h₆ := mul_pos h₄ (sq_pos_of_ne_zero ht₀)
          have h₇ : σ * (g (ϕ t p) / t) * t ^ 2 = σ * t * g (ϕ t p) := by field_simp
          rwa [h₇] at h₆
        exact ⟨fun h => (pos_of_mul_pos_left h₅ h).le, fun h => (pos_of_mul_pos_right h₅ h).le⟩
    obtain ⟨δ, hδ, h₃⟩ := Metric.eventually_nhds_iff_ball.1 h₂
    obtain ⟨ε, hε, hεδ, U, hUN, hU, hpU, hinj, h⟩ := hbox p (hEK hp) _ hgK δ hδ
    refine ⟨σ, hσ, ε, hε, U, hU, hpU, Set.ext fun q => ?_, hinj⟩
    have h₄ : q ∈ K ∩ U ↔ (∃ t ∈ Ioo (-ε) ε, ϕ t p = q) ∧ 0 ≤ g q := by
      rw [← h, mem_inter_iff, and_comm, and_assoc]
      exact and_congr_right fun hq => hUN hq
    have hσσ : ∀ t : ℝ, σ * (σ * t) = t := fun t => by rcases hσ with rfl | rfl <;> ring
    have hσε : ∀ t : ℝ, t ∈ Ioo (-ε) ε → σ * t ∈ Ioo (-ε) ε := fun t ht => by
      rcases hσ with rfl | rfl
      · rwa [one_mul]
      · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h₅ : ∀ t ∈ Ioo (-ε) ε, 0 ≤ g (ϕ t p) ↔ 0 ≤ σ * t := fun t ht => h₃ t (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact (abs_lt.2 ht).trans_le hεδ)
    rw [h₄]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h₆⟩
      exact ⟨σ * t, ⟨(h₅ t ht).1 h₆, (hσε t ht).2⟩, by simp only [hσσ]⟩
    · rintro ⟨t, ht, rfl⟩
      have h₆ := hσε t ⟨by linarith [ht.1], ht.2⟩
      exact ⟨⟨_, h₆, rfl⟩, (h₅ _ h₆).2 (by rw [hσσ]; exact ht.1)⟩
  · have h₂ := hfix (-t) _ h₁
    change Θ (-t) (Θ t z) = Θ t z at h₂
    rw [← hadd, neg_add_cancel, hΘ₀] at h₂
    exact hW₀ z hz ((congrArg W h₂).trans h₁)

end LevelOrbits

/-! ### Curves from orbits

A compact subset of the plane which is locally an orbit of a smooth flow is the union of a system of
disjoint smooth curves, finitely many arcs between its end points and finitely many closed curves.
-/

section OrbitCurves

variable {K E : Set ℂ} {ϕ : Flow ℝ ℂ} {W : ℂ → ℂ} {c : Set ℂ}

/-- A compact set which is locally an orbit has finitely many components. -/
theorem finite_components (h : ϕ.IsLocallyOrbit K E) : (connectedComponentIn K '' K).Finite := by
  choose! U hU hxU hUK using fun x hx => h.exists_isOpen_inter_subset_orbitPiece (x := x) hx
  obtain ⟨t, ht, htK⟩ := h.isCompact.elim_nhds_subcover U fun x hx => (hU x hx).mem_nhds (hxU x hx)
  refine (t.finite_toSet.image (connectedComponentIn K)).subset ?_
  rintro - ⟨q, hq, rfl⟩
  obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (htK hq)
  have h₁ := hUK x (ht x hx) ⟨hq, hqx⟩
  rw [h.orbitPiece_eq_connectedComponentIn (ht x hx)] at h₁
  exact ⟨x, hx, connectedComponentIn_eq h₁⟩

/-- The parametrised arc of a component with an end point. -/
theorem exists_arc (h : ϕ.IsLocallyOrbit K E) (hc : c ∈ connectedComponentIn K '' K)
    (hcE : (c ∩ E).Nonempty) : ∃ q ∈ K, ∃ a : ℝ, 0 < a ∧ InjOn (fun t => ϕ (a * t) q) (Icc 0 1) ∧
      (fun t => ϕ (a * t) q) '' Icc 0 1 = c ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ϕ (a * t) q ∈ E ↔ t = 0 ∨ t = 1 := by
  obtain ⟨q, hqK, a, ha, hinj, himage, hE⟩ : ∃ q ∈ K, ∃ a : ℝ, a ≠ 0 ∧
      InjOn (fun t => ϕ (a * t) q) (Icc 0 1) ∧ (fun t => ϕ (a * t) q) '' Icc 0 1 = c ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ϕ (a * t) q ∈ E ↔ t = 0 ∨ t = 1 := by
    obtain ⟨x, hx, rfl⟩ := hc
    obtain ⟨q, hqx, hq⟩ := hcE
    obtain ⟨σ, hσ, T, hT, hTE, hinj, hE, himage⟩ := h.exists_arc hq
    have hmem : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → T * t ∈ Icc 0 T := fun t ht =>
      ⟨mul_nonneg hT.le ht.1, mul_le_of_le_one_right hT.le ht.2⟩
    refine ⟨q, h.subset hq, σ * T, mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hT.ne',
      fun s hs t ht hst => ?_, ?_, fun t ht => ⟨fun h₁ => ?_, ?_⟩⟩
    · simp only [mul_assoc] at hst
      exact mul_left_cancel₀ hT.ne' (hinj (hmem s hs) (hmem t ht) hst)
    · rw [connectedComponentIn_eq hqx, ← himage]
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨T * t, hmem t ht, by simp only [mul_assoc]⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t / T, ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩, ?_⟩
        simp only [mul_assoc, mul_div_cancel₀ t hT.ne']
    · by_contra h₂
      rw [not_or] at h₂
      have h₃ : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h₂.1)
      have h₄ : t < 1 := lt_of_le_of_ne ht.2 h₂.2
      rw [mul_assoc] at h₁
      exact hE (T * t) ⟨mul_pos hT h₃, mul_lt_of_lt_one_right hT h₄⟩ h₁
    · rintro (rfl | rfl)
      · rwa [mul_zero, ϕ.map_zero_apply]
      · rwa [mul_one]
  rcases ha.lt_or_gt with ha | ha
  swap
  · exact ⟨q, hqK, a, ha, hinj, himage, hE⟩
  -- the arc is run from its other end
  have h₁ : ∀ t, ϕ (-a * t) (ϕ a q) = ϕ (a * (1 - t)) q := fun t => by
    rw [← ϕ.map_add]
    ring_nf
  have h₂ : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have h₃ : ϕ a q ∈ K := h.subset (by simpa using (hE 1 ⟨zero_le_one, le_rfl⟩).2 (Or.inr rfl))
  refine ⟨ϕ a q, h₃, -a, neg_pos.2 ha, fun s hs t ht hst => ?_, ?_, fun t ht => ?_⟩
  · simp only [h₁] at hst
    exact sub_right_injective (hinj (h₂ s hs) (h₂ t ht) hst)
  · rw [← himage]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, h₂ t ht, (h₁ t).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, h₂ t ht, by simp only [h₁, sub_sub_cancel]⟩
  · rw [h₁, hE _ (h₂ t ht), sub_eq_zero, sub_eq_self, or_comm, eq_comm (a := 1)]

/-- The parametrised closed curve of a component without end points. -/
theorem exists_loop (h : ϕ.IsLocallyOrbit K E) (hc : c ∈ connectedComponentIn K '' K)
    (hcE : Disjoint c E) : ∃ q ∈ K, ∃ a : ℝ, 0 < a ∧ InjOn (fun t => ϕ (a * t) q) (Ico 0 1) ∧
      (fun t => ϕ (a * t) q) '' Icc 0 1 = c ∧ Function.Periodic (fun t => ϕ (a * t) q) 1 := by
  obtain ⟨q, hq, rfl⟩ := hc
  obtain ⟨T, hT, hTq, hinj, hrange⟩ := h.exists_period hq hcE
  have hper : Function.Periodic (fun t => ϕ (T * t) q) 1 := fun t => by
    simp only [mul_add, mul_one, ϕ.map_add, hTq]
  refine ⟨q, hq, T, hT, fun s hs t ht hst => ?_, ?_, hper⟩
  · obtain ⟨m, hm⟩ := hinj _ _ hst
    have h₁ : s - t = m := mul_left_cancel₀ hT.ne' (by linarith)
    have h₂ : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h₃ : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
    have h₄ : m < 1 := by exact_mod_cast h₂
    have h₅ : -1 < m := by exact_mod_cast h₃
    obtain rfl : m = 0 := by omega
    simpa [sub_eq_zero] using h₁
  · rw [← hrange]
    refine Subset.antisymm (image_subset_iff.2 fun t _ => mem_range_self _) ?_
    rintro - ⟨t, rfl⟩
    obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico₀ one_pos (t / T)
    refine ⟨s, Ico_subset_Icc_self hs, ?_⟩
    simpa only [mul_div_cancel₀ t hT.ne'] using hst.symm

/-- **Curves from orbits.** A compact set which is locally an orbit of the flow of a field is
covered by a system of smooth curves, which run in the direction of the field. -/
theorem exists_curveSystem_of_isLocallyOrbit (h : ϕ.IsLocallyOrbit K E)
    (hs : ∀ z, ContDiff ℝ ∞ fun t => ϕ t z) (hd : ∀ z t, HasDerivAt (fun t => ϕ t z) (W (ϕ t z)) t)
    (hW : ∀ z ∈ K, ∀ t, W (ϕ t z) ≠ 0) :
    ∃ C : CurveSystem, C.support = K ∧ BijOn C.endpoint univ E ∧
      ∀ s t, ∃ a : ℝ, 0 < a ∧ deriv (C.curve s) t = a • W (C.curve s t) := by
  have hfin := finite_components h
  let A : Set (Set ℂ) := {c ∈ connectedComponentIn K '' K | (c ∩ E).Nonempty}
  let L : Set (Set ℂ) := {c ∈ connectedComponentIn K '' K | Disjoint c E}
  have hA : Finite A := hfin.subset (sep_subset _ _)
  have hL : Finite L := hfin.subset (sep_subset _ _)
  let eA := (Finite.equivFin A).symm
  let eL := (Finite.equivFin L).symm
  -- the components of the curves
  let P : Fin (Nat.card A) ⊕ Fin (Nat.card L) → Set ℂ := Sum.elim (fun i => eA i) fun j => eL j
  have hP : ∀ s, P s ∈ connectedComponentIn K '' K := by
    rintro (i | j)
    exacts [(eA i).2.1, (eL j).2.1]
  have hPinj : Function.Injective P := by
    have h₁ : ∀ i j, (eA i : Set ℂ) ≠ eL j := fun i j hij => by
      obtain ⟨z, hz, hzE⟩ := (eA i).2.2
      exact disjoint_left.1 (eL j).2.2 (hij ▸ hz) hzE
    rintro (i | i) (j | j) hij
    · exact congrArg _ (eA.injective (Subtype.ext hij))
    · exact absurd hij (h₁ i j)
    · exact absurd hij.symm (h₁ j i)
    · exact congrArg _ (eL.injective (Subtype.ext hij))
  have hPdisj : ∀ s s', s ≠ s' → Disjoint (P s) (P s') := fun s s' hss => by
    refine disjoint_left.2 fun z hz hz' => hss (hPinj ?_)
    obtain ⟨x, -, hx⟩ := hP s
    obtain ⟨x', -, hx'⟩ := hP s'
    rw [← hx] at hz ⊢
    rw [← hx'] at hz' ⊢
    rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']
  -- the curves
  choose q hqK a ha hinj himage hqE using fun c : A => exists_arc h c.2.1 c.2.2
  choose q' hqK' a' ha' hinj' himage' hper using fun c : L => exists_loop h c.2.1 c.2.2
  let γ : Fin (Nat.card A) ⊕ Fin (Nat.card L) → ℝ → ℂ :=
    Sum.elim (fun i t => ϕ (a (eA i) * t) (q (eA i))) fun j t => ϕ (a' (eL j) * t) (q' (eL j))
  have hγ : ∀ s, γ s '' Icc 0 1 = P s := by
    rintro (i | j)
    exacts [himage _, himage' _]
  have hγd : ∀ s t, ∃ a : ℝ, 0 < a ∧ deriv (γ s) t = a • W (γ s t) := by
    have h₁ : ∀ (a : ℝ) (z : ℂ) (t : ℝ), deriv (fun t => ϕ (a * t) z) t = a • W (ϕ (a * t) z) :=
      fun a z t => (deriv_comp_mul_left a (fun t => ϕ t z) t).trans (by rw [(hd z _).deriv])
    rintro (i | j) t
    exacts [⟨_, ha _, h₁ _ _ _⟩, ⟨_, ha' _, h₁ _ _ _⟩]
  let C : CurveSystem :=
    { m := Nat.card A
      l := Nat.card L
      curve := γ
      smooth := by
        rintro (i | j)
        exacts [(hs _).comp (contDiff_const.mul contDiff_id),
          (hs _).comp (contDiff_const.mul contDiff_id)]
      regular := fun s t => by
        obtain ⟨b, hb, h₁⟩ := hγd s t
        rw [h₁]
        refine smul_ne_zero hb.ne' ?_
        rcases s with i | j
        exacts [hW _ (hqK _) _, hW _ (hqK' _) _]
      injOn_arc := fun i => hinj _
      periodic := fun j => hper _
      injOn_loop := fun j => hinj' _
      disjoint := fun s s' hss => by
        change Disjoint (γ s '' Icc 0 1) (γ s' '' Icc 0 1)
        rw [hγ, hγ]
        exact hPdisj s s' hss }
  have hmem : ∀ b : Bool, (bif b then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    rintro (_ | _)
    exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩]
  have hend : ∀ x, C.endpoint x ∈ P (.inl x.1) := fun x => by
    rw [← hγ]
    exact mem_image_of_mem _ (hmem x.2)
  refine ⟨C, ?_, ⟨fun x _ => ?_, fun x _ y _ hxy => ?_, fun e he => ?_⟩, hγd⟩
  · refine Subset.antisymm (iUnion_subset fun s => ?_) fun z hz => ?_
    · change γ s '' Icc 0 1 ⊆ K
      rw [hγ]
      obtain ⟨x, -, hx⟩ := hP s
      exact hx ▸ connectedComponentIn_subset K x
    · obtain ⟨s, hs⟩ : ∃ s, P s = connectedComponentIn K z := by
        by_cases hE : (connectedComponentIn K z ∩ E).Nonempty
        · exact ⟨.inl (eA.symm ⟨_, ⟨z, hz, rfl⟩, hE⟩),
            congrArg Subtype.val (eA.apply_symm_apply _)⟩
        · exact ⟨.inr (eL.symm ⟨_, ⟨z, hz, rfl⟩, disjoint_iff_inter_eq_empty.2
            (not_nonempty_iff_eq_empty.1 hE)⟩), congrArg Subtype.val (eL.apply_symm_apply _)⟩
      refine mem_iUnion.2 ⟨s, ?_⟩
      change z ∈ γ s '' Icc 0 1
      rw [hγ, hs]
      exact mem_connectedComponentIn hz
  · refine (hqE (eA x.1) _ (hmem x.2)).2 ?_
    rcases x with ⟨i, _ | _⟩
    exacts [Or.inl rfl, Or.inr rfl]
  · obtain ⟨i, b⟩ := x
    obtain ⟨j, b'⟩ := y
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hPdisj (.inl i) (.inl j) fun h => hij (Sum.inl_injective h))
        (hend (i, b)) (hxy ▸ hend (j, b'))
    have h₁ := hinj (eA i) (hmem b) (hmem b') hxy
    cases b <;> cases b' <;> simp_all
  · have hz := mem_connectedComponentIn (h.subset he)
    obtain ⟨i, hi⟩ := eA.surjective ⟨_, ⟨e, h.subset he, rfl⟩, e, hz, he⟩
    have hi' : (eA i : Set ℂ) = connectedComponentIn K e := congrArg Subtype.val hi
    rw [← hi', ← himage] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rcases (hqE (eA i) t ht).1 he with rfl | rfl
    · exact ⟨(i, false), trivial, rfl⟩
    · exact ⟨(i, true), trivial, rfl⟩

end OrbitCurves

end FurtherNotions.PlanarIsotopy
