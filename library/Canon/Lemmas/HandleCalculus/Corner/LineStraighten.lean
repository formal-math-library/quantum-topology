/-
A falling change of one coordinate straightened inside a ball of four-space.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.Blocks
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening a change of the third coordinate

A falling function between `-u / 2` and `-u` on `|u| < E` becomes the negation after a
diffeomorphism of four-space supported in the ball of radius `E` which moves only the third
coordinate.

## Main results

* `HandleCalculus.exists_lineStraighten`.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace HandleCalculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A falling change of the third coordinate is straightened in a ball. -/
theorem exists_lineStraighten {lam : ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) {E R : ℝ} (hR : 0 < R)
    (hRE : 8 * R < E) (hd : ∀ u, |u| < E → deriv lam u ≠ 0)
    (hsign : ∀ u, |u| < E → (lam u ≤ 0 ↔ 0 ≤ u))
    (hbound : ∀ u, |u| < E → |u| / 2 ≤ |lam u| ∧ |lam u| ≤ |u|) :
    ∃ Γ : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4, (∀ y, 8 * R < ‖y‖ → Γ y = y) ∧
      (∀ y, Γ y 0 = y 0 ∧ Γ y 1 = y 1 ∧ Γ y 3 = y 3) ∧
      (∀ y, (0 ≤ Γ y 2 ↔ 0 ≤ y 2) ∧ |y 2| / 2 ≤ |Γ y 2|) ∧
      ∀ y : E4, y 0 ^ 2 + y 1 ^ 2 + y 3 ^ 2 ≤ 9 * R ^ 2 → |y 2| ≤ 3 * R → Γ y 2 = -lam (y 2) := by
  -- the derivative is negative
  have hneg : ∀ u, |u| < E → deriv lam u < 0 := fun u hu => by
    have hE0 : 0 < E := by linarith
    have hpos : |E / 2| < E := by rw [abs_of_pos (half_pos hE0)]; linarith
    have h0 : lam 0 = 0 := by
      have := (hbound 0 (by simpa using hE0)).2
      simpa using this
    obtain ⟨t, ht, hte⟩ := exists_deriv_eq_slope lam (half_pos hE0) hlam.continuous.continuousOn
      ((hlam.differentiable (by simp)).differentiableOn)
    have hlt : deriv lam t < 0 := by
      rw [hte, h0, sub_zero, sub_zero]
      refine div_neg_of_neg_of_pos (lt_of_le_of_ne ((hsign _ hpos).2 (half_pos hE0).le) fun e => ?_)
        (half_pos hE0)
      have := (hbound _ hpos).1
      rw [e, abs_zero, abs_of_pos (half_pos hE0)] at this
      linarith
    by_contra! hge
    obtain ⟨v, hv, hv0⟩ := isPreconnected_Ioo.intermediate_value (a := t) (b := u) (s := Ioo (-E) E)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (abs_lt.1 hu)
      (hlam.continuous_deriv (by simp)).continuousOn ⟨hlt.le, hge⟩
    exact hd v (abs_lt.2 hv) hv0
  set b : ℝ → ℝ := fun u => Real.smoothTransition ((16 * R ^ 2 - u ^ 2) / (7 * R ^ 2)) with hb
  set χ : E4 → ℝ := fun y =>
    Real.smoothTransition ((16 * R ^ 2 - (y 0 ^ 2 + y 1 ^ 2 + y 3 ^ 2)) / (7 * R ^ 2)) with hχ
  have hbzero : ∀ u, 4 * R ≤ |u| → b u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [sq_abs u]) (by positivity))
  have hbs : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  set P : ℝ → ℝ := fun u => b u * (-lam u - u)
  have hPs : ContDiff ℝ ∞ P := hbs.mul (hlam.neg.sub contDiff_id)
  have hPzero : ∀ u, 4 * R ≤ |u| → P u = 0 := fun u hu => by simp [P, hbzero u hu]
  -- the change lies between the identity and the negation
  have hPsign : ∀ c ∈ Icc (0 : ℝ) 1, ∀ u, 0 < deriv (fun v => v + c * P v) u ∧
      (0 ≤ u + c * P u ↔ 0 ≤ u) ∧ |u| / 2 ≤ |u + c * P u| := fun c hc u => by
    have hdiff : HasDerivAt (fun v => v + c * P v)
        (1 + c * (deriv b u * (-lam u - u) + b u * (-deriv lam u - 1))) u :=
      (hasDerivAt_id u).add ((((hbs.differentiable (by simp) u).hasDerivAt).mul
        (((hlam.differentiable (by simp) u).hasDerivAt.neg).sub (hasDerivAt_id u))).const_mul c)
    rw [hdiff.deriv]
    have hcb : ∀ v, 0 ≤ c * b v ∧ c * b v ≤ 1 := fun v =>
      ⟨mul_nonneg hc.1 (Real.smoothTransition.nonneg _),
        mul_le_one₀ hc.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
    rcases le_or_gt (4 * R) |u| with hu | hu
    · have hb' : deriv b u = 0 := IsLocalMin.deriv_eq_zero <| Eventually.of_forall fun v => by
        rw [hbzero u hu]; exact Real.smoothTransition.nonneg _
      simp only [P, hbzero u hu, hb', zero_mul, mul_zero, add_zero, true_and, iff_self]
      exact ⟨one_pos, by linarith [abs_nonneg u]⟩
    have huE : |u| < E := by linarith
    obtain ⟨h1, h2⟩ := hbound u huE
    have hmix : 0 ≤ deriv b u * (-lam u - u) := by
      have hτ' : 0 ≤ deriv Real.smoothTransition ((16 * R ^ 2 - u ^ 2) / (7 * R ^ 2)) :=
        Monotone.deriv_nonneg Real.smoothTransition.monotone
      have hin : HasDerivAt (fun v => (16 * R ^ 2 - v ^ 2) / (7 * R ^ 2))
          (-(2 * u) / (7 * R ^ 2)) u := by
        refine (((hasDerivAt_pow 2 u).const_sub _).div_const _).congr_deriv ?_
        simp
      have hd' : deriv b u = deriv Real.smoothTransition ((16 * R ^ 2 - u ^ 2) / (7 * R ^ 2)) *
          (-(2 * u) / (7 * R ^ 2)) := by
        have hst : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
        exact ((hst.differentiable one_ne_zero _).hasDerivAt.comp u hin).deriv
      have huu : 0 ≤ -u * (-lam u - u) := by
        rcases le_or_gt 0 u with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonpos ((hsign u huE).2 h0)] at h2
          nlinarith
        · have hl : 0 < lam u := not_le.1 fun hh => h0.not_ge ((hsign u huE).1 hh)
          rw [abs_of_neg h0, abs_of_pos hl] at h2
          nlinarith
      rw [hd', show deriv Real.smoothTransition ((16 * R ^ 2 - u ^ 2) / (7 * R ^ 2)) *
        (-(2 * u) / (7 * R ^ 2)) * (-lam u - u) =
        deriv Real.smoothTransition ((16 * R ^ 2 - u ^ 2) / (7 * R ^ 2)) * 2 / (7 * R ^ 2) *
          (-u * (-lam u - u)) by ring]
      positivity
    refine ⟨?_, ?_⟩
    · rw [mul_add, ← mul_assoc c (b u)]
      rcases (hcb u).1.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith [mul_nonneg hc.1 hmix]
      · nlinarith [mul_pos h0 (neg_pos.2 (hneg u huE)), (hcb u).2, mul_nonneg hc.1 hmix]
    rw [show u + c * P u = (1 - c * b u) * u + c * b u * -lam u by simp [P]; ring]
    obtain ⟨hc0, hc1⟩ := hcb u
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonpos ((hsign u huE).2 h0)] at h1
      have h3 : u / 2 ≤ (1 - c * b u) * u + c * b u * -lam u := by nlinarith
      exact ⟨iff_of_true (by linarith) h0,
        by rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; exact h3⟩
    · have hl : 0 < lam u := not_le.1 fun hh => h0.not_ge ((hsign u huE).1 hh)
      rw [abs_of_neg h0, abs_of_pos hl] at h1
      have h3 : (1 - c * b u) * u + c * b u * -lam u ≤ u / 2 := by nlinarith
      exact ⟨iff_of_false (by linarith) h0.not_ge,
        by rw [abs_of_neg h0, abs_of_neg (by linarith)]; linarith⟩
  have hχI : ∀ y, χ y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- the change
  set F : E4 → E4 := fun y => y + (χ y * P (y 2)) • EuclideanSpace.single 2 1
  have hF2 : ∀ y, F y 2 = y 2 + χ y * P (y 2) := fun y => by simp [F]
  have hFo : ∀ (y : E4) (i : Fin 4), i ≠ 2 → F y i = y i := fun y i hi => by simp [F, hi]
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ fun y : E4 => y i := fun i =>
    (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 3).pow 2))).div_const _)
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_id.add ((hχs.mul (hPs.comp (hp 2))).smul contDiff_const)
  have hχline : ∀ (y : E4) (t : ℝ), χ (y + t • EuclideanSpace.single 2 1) = χ y :=
    fun y t => by simp [χ]
  have hbij : Bijective F := by
    refine ⟨fun y z e => ?_, fun z => ?_⟩
    · have e' : ∀ i, i ≠ 2 → y i = z i := fun i hi => by rw [← hFo y i hi, e, hFo z i hi]
      have hχe : χ y = χ z := by simp [χ, e' 0 (by decide), e' 1 (by decide), e' 3 (by decide)]
      have e2 := congrArg (fun v : E4 => v 2) e
      simp only [hF2, hχe] at e2
      have h2 := (strictMono_of_deriv_pos fun u => (hPsign _ (hχI z) u).1).injective e2
      ext i
      rcases eq_or_ne i 2 with rfl | hi
      exacts [h2, e' i hi]
    · obtain ⟨u, hu⟩ := (show Continuous fun u => u + χ z * P u from
          continuous_id.add (continuous_const.mul hPs.continuous)).surjective
        (tendsto_id.congr' (eventually_atTop.2 ⟨4 * R, fun u hu => by
          simp [hPzero u (hu.trans (le_abs_self u))]⟩))
        (tendsto_id.congr' (eventually_atBot.2 ⟨-(4 * R), fun u hu => by
          simp [hPzero u ((le_neg.1 hu).trans (neg_le_abs u))]⟩)) (z 2)
      refine ⟨z + (u - z 2) • EuclideanSpace.single 2 1, ?_⟩
      ext i
      rcases eq_or_ne i 2 with rfl | hi
      · rw [hF2, hχline]
        simpa using hu
      · rw [hFo _ i hi]
        simp [hi]
  have hloc : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ F := fun y => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := y))
      (Eventually.of_forall fun z => hFs.contMDiff z) ?_
    rw [mfderiv_eq_fderiv]
    set D := fderiv ℝ F y
    have hD : HasFDerivAt F D y := (hFs.differentiable (by simp) y).hasFDerivAt
    have hDo : ∀ v i, i ≠ 2 → D v i = v i := fun v i hi => DFunLike.congr_fun
      (((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt.comp y hD).unique
        ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall fun z => hFo z i hi))) v
    have hD2 : D (EuclideanSpace.single 2 1) 2 = deriv (fun v => v + χ y * P v) (y 2) := by
      have hl : HasDerivAt (fun t : ℝ => y + (t - y 2) • EuclideanSpace.single 2 (1 : ℝ))
          (EuclideanSpace.single 2 1) (y 2) := by
        simpa using (((hasDerivAt_id (y 2)).sub_const (y 2)).smul_const
          (EuclideanSpace.single 2 (1 : ℝ))).const_add y
      have := ((EuclideanSpace.proj 2 : E4 →L[ℝ] ℝ).hasFDerivAt.comp y hD).comp_hasDerivAt_of_eq
        (y 2) hl (by simp)
      refine (this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).deriv.symm
      show t + χ y * P t = F _ 2
      rw [hF2, hχline]
      simp
    have hinj : Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
      have hv' : v = v 2 • EuclideanSpace.single 2 1 := by
        ext i
        rcases eq_or_ne i 2 with rfl | hi
        · simp
        · rw [← hDo v i hi, hv]; simp [hi]
      have := congrArg (fun w : E4 => w 2) hv
      simp only [PiLp.zero_apply] at this
      rw [hv', map_smul, PiLp.smul_apply, hD2, smul_eq_mul,
        mul_eq_zero, or_iff_left (hPsign _ (hχI y) _).1.ne'] at this
      rw [hv', this, zero_smul]
    exact ⟨hinj, LinearMap.surjective_of_injective (f := D.toLinearMap) hinj⟩
  refine ⟨hloc.diffeomorphOfBijective hbij, fun y hy => ?_,
    fun y => ⟨hFo y 0 (by decide), hFo y 1 (by decide), hFo y 3 (by decide)⟩, fun y => ?_,
    fun y hy hy2 => ?_⟩
  · show F y = y
    rcases le_or_gt (4 * R) |y 2| with h2 | h2
    · simp [F, hPzero _ h2]
    · have h3 : χ y = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by
          have hy' := pow_lt_pow_left₀ hy (by positivity) two_ne_zero
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at hy'
          nlinarith [sq_abs (y 2), abs_nonneg (y 2)]) (by positivity))
      simp [F, h3]
  · show (0 ≤ F y 2 ↔ 0 ≤ y 2) ∧ |y 2| / 2 ≤ |F y 2|
    rw [hF2]
    exact (hPsign _ (hχI y) _).2
  · show F y 2 = -lam (y 2)
    have hone : ∀ t, t ≤ 9 * R ^ 2 →
        Real.smoothTransition ((16 * R ^ 2 - t) / (7 * R ^ 2)) = 1 := fun t ht =>
      Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
    rw [hF2, show χ y = 1 from hone _ hy, show P (y 2) = b (y 2) * (-lam (y 2) - y 2) from rfl,
      show b (y 2) = 1 from hone _ (by nlinarith [sq_abs (y 2), abs_nonneg (y 2)])]
    ring

end HandleCalculus

end
