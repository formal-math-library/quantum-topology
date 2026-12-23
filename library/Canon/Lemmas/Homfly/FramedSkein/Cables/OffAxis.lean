/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.Cables.Meridian
import Canon.Lemmas.Homfly.FramedSkein.Cables.TorusWord

/-!
# The cables next to the axis

The cable of slope `(m, e)`, `e = ± 1`, of the boundary torus is the closed braid with `m - 1`
crossings of the sign `- e`, with `e` turns of the framing.

## Main results

* `Homfly.Cables.shellMap_decorate_offAxis_one`, `Homfly.Cables.shellMap_decorate_offAxis_neg_one`.
-/

open Skein Function Matrix Real Set
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.Cables

open TorusPlacement TorusAlgebra FramedAnnulus
open Skein.Lens (solidCover solidCover_apply)
open Braid.ClosedBraid (torusRadius torusHeight torusAngle isConfLoop_torus trackRadius trackHeight
  trackU_zero trackV_zero sameCycle_finRotate_pow minimalPeriod_finRotate_pow numCycles)

/-- A matrix with first column `(m, e)`. -/
def offAxisMatrix (m : ℤ) (e : ℤˣ) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![m, -(e : ℤ); (e : ℤ), 0], by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp [Matrix.det_fin_two]⟩

/-- The angle in the meridian disc during the move. -/
def offAxisAngle (v t : ℝ) : ℝ :=
  2 * π * t - (1 - smoothTransition v) * (π / 2)

/-- The denominator of the curve in the meridian disc during the move. -/
def offAxisDen (v t : ℝ) : ℝ :=
  1 - smoothTransition v / √2 * sin (offAxisAngle v t)

/-- The first coordinate in the meridian disc during the move. -/
def offAxisY (v t : ℝ) : ℝ :=
  (-((1 - smoothTransition v) * exp 2) * sin (offAxisAngle v t) - smoothTransition v / √2) /
    offAxisDen v t

/-- The second coordinate in the meridian disc during the move. -/
def offAxisG (e : ℝ) (v t : ℝ) : ℝ :=
  -e * ((((1 - smoothTransition v) * exp 2 + smoothTransition v / √2) *
    cos (offAxisAngle v t)) / offAxisDen v t)

/-- The denominator is positive. -/
theorem offAxisDen_pos (v t : ℝ) : 0 < offAxisDen v t := by
  have h1 : smoothTransition v / √2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact (smoothTransition.le_one v).trans_lt (lt_sqrt_of_sq_lt (by norm_num))
  have h0 : 0 ≤ smoothTransition v / √2 :=
    div_nonneg (smoothTransition.nonneg v) (sqrt_nonneg 2)
  have hs := sin_le_one (offAxisAngle v t)
  rw [offAxisDen]
  nlinarith

/-- The curve which leads from the cable of slope `(m, e)` to the loop on the circle around
the core. -/
def offAxisPath (m e : ℤ) (v : ℝ) (_ : Fin 1) (t : ℝ) : (Circle × ℝ) × ℝ :=
  solidCover (2 * π) !₂[(m : ℝ) * t + (1 - smoothTransition v) * ((e : ℝ) / 8), offAxisY v t,
    offAxisG (e : ℝ) v t]

/-- The curves on the circles form a family of cores. -/
theorem isCoreFamily_offAxisPath {m e : ℤ} (hm : m ≠ 0) (he : e ≠ 0) :
    Fibred.IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (offAxisPath m e) := by
  have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothTransition q.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hψ : ContDiff ℝ ∞ fun q : ℝ × ℝ => offAxisAngle q.1 q.2 :=
    (contDiff_const.mul contDiff_snd).sub ((contDiff_const.sub hσ).mul contDiff_const)
  have hD : ContDiff ℝ ∞ fun q : ℝ × ℝ => offAxisDen q.1 q.2 :=
    contDiff_const.sub ((hσ.div_const _).mul hψ.sin)
  have hperD : ∀ v t, sin (offAxisAngle v (t + 1)) = sin (offAxisAngle v t) ∧
      cos (offAxisAngle v (t + 1)) = cos (offAxisAngle v t) := fun v t => by
    rw [show offAxisAngle v (t + 1) = offAxisAngle v t + 2 * π by simp only [offAxisAngle]; ring,
      sin_add_two_pi, cos_add_two_pi]
    exact ⟨rfl, rfl⟩
  refine isCoreFamily_solidCover (k := m)
    (U := fun v t => (m : ℝ) * t + (1 - smoothTransition v) * ((e : ℝ) / 8)) (Y := offAxisY)
    (G := offAxisG (e : ℝ))
    ((contDiff_const.mul contDiff_snd).add ((contDiff_const.sub hσ).mul contDiff_const))
    (((((contDiff_const.sub hσ).mul contDiff_const).neg.mul hψ.sin).sub (hσ.div_const _)).div hD
      fun q => (offAxisDen_pos _ _).ne')
    (contDiff_const.mul (((((contDiff_const.sub hσ).mul contDiff_const).add (hσ.div_const _)).mul
      hψ.cos).div hD fun q => (offAxisDen_pos _ _).ne'))
    (fun v t => by ring) (fun v t => by simp only [offAxisY, offAxisDen, hperD])
    (fun v t => by simp only [offAxisG, offAxisDen, hperD])
    (fun v _ t => Or.inl (by simp [hm])) fun v _ t t' _ _ hy hg => ?_
  have hR := exp_pos (2 : ℝ)
  have hq : 0 < √(2 : ℝ) := by positivity
  have hD0 := offAxisDen_pos v t
  have hD1 := offAxisDen_pos v t'
  have hB : 0 ≤ smoothTransition v := smoothTransition.nonneg v
  have hB1 : smoothTransition v ≤ 1 := smoothTransition.le_one v
  have hC : 0 < (1 - smoothTransition v) * exp 2 + smoothTransition v / √2 := by
    rcases hB1.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hR) (div_nonneg hB hq.le)
    · rw [h, sub_self, zero_mul, zero_add]
      positivity
  have hAB : (1 - smoothTransition v) * exp 2 +
      smoothTransition v / √2 * (smoothTransition v / √2) ≠ 0 := by
    rcases hB1.lt_or_eq with h | h
    · exact (add_pos_of_pos_of_nonneg (mul_pos (by linarith) hR) (mul_self_nonneg _)).ne'
    · rw [h, sub_self, zero_mul, zero_add]
      positivity
  simp only [offAxisY, offAxisG] at hy hg
  replace hg := mul_left_cancel₀ (neg_ne_zero.2 (Int.cast_ne_zero.2 he)) hg
  rw [div_eq_div_iff hD0.ne' hD1.ne'] at hy hg
  have hs : sin (offAxisAngle v t) = sin (offAxisAngle v t') := by
    refine mul_left_cancel₀ hAB ?_
    simp only [offAxisDen] at hy
    linear_combination -hy
  have hden : offAxisDen v t = offAxisDen v t' := by rw [offAxisDen, offAxisDen, hs]
  rw [hden] at hg
  have hc := mul_left_cancel₀ hC.ne' (mul_right_cancel₀ hD1.ne' hg)
  obtain ⟨q, hq'⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  refine ⟨-q, ?_⟩
  simp only [offAxisAngle] at hq'
  have hpi := two_pi_pos
  push_cast
  refine mul_left_cancel₀ hpi.ne' ?_
  linarith

variable {R : Type*} [CommRing R] (a : Rˣ) (z δ : R)

/-- The cable of slope `(m, e)` and the closed braid of the loop on the circle with the heights
times `- e`. -/
theorem shellMap_decorate_offAxis_aux {m : ℕ} (hm : 0 < m) (e : ℤˣ)
    {w : List (Fin (m - 1) × Bool)} (hw : numCycles (Braid.strandPerm w) = 1)
    (hW : Multiplicative.toAdd (Braid.BraidGroup.exponentSum m
      (Braid.BraidGroup.mk m (FreeGroup.mk w))) = -(e : ℤ) * ((m - 1 : ℕ) : ℤ))
    (h : Braid.IsConfLoop (finRotate m ^ 1) (torusRadius m 1 0 0)
      fun k θ => -((e : ℤ) : ℝ) * torusHeight m 1 0 0 k θ)
    (hcl : LoopBands.loopClass h = LoopBands.wordClass w) :
    shellMap (a : R) z δ (decorate (a : R) z δ (offAxisMatrix m e)
      (FramedAnnulus.closure (a : R) z δ (n := 1) ([] : List (Fin (1 - 1) × Bool)))) =
      ((a ^ (-(e : ℤ)) : Rˣ) : R) • FramedAnnulus.closure (a : R) z δ w := by
  obtain ⟨ε, hε⟩ := LoopBands.exists_width h
  set f : Fin 1 → Fin m := fun _ => ⟨0, hm⟩
  have hf : LoopBands.IsBase (finRotate m ^ 1) f := fun k =>
    ⟨0, sameCycle_finRotate_pow hm (Nat.coprime_one_left m) _ k, fun c _ => Subsingleton.elim _ _⟩
  obtain ⟨hb, eq⟩ := exists_shellMap_decorate_core (a : R) z δ (offAxisMatrix m e)
  have hcable : totalLinkingIntegral (fun i p => unknotTube (cable (offAxisMatrix m e) i p)) =
      4 * π * ((-(m * (e : ℤ)) : ℤ) : ℝ) := by
    rw [totalLinkingIntegral_cable]
    simp [offAxisMatrix]
  have hloop := LoopBands.totalLinkingIntegral_band h hε hf hcl hw
  rw [hW] at hloop
  have key := FramedSkein.mk_eq_zpow_smul_of_isCoreFamily (T := unknotTube) (by simp) a z δ
    contMDiff_unknotTube injective_unknotTube preserves_unknotTube
    (isCoreFamily_offAxisPath (m := m) (e := e) (by simp [hm.ne']) (Units.ne_zero e)) hb
    (LoopBands.isBandFamily h hε hf) (fun i t => ?_) (fun i t => ?_) hcable hloop
  · rw [LoopBands.mk_band_of_loopClass_eq _ z δ h hε hf hcl,
      show -(e : ℤ) * ((m - 1 : ℕ) : ℤ) - -(m * (e : ℤ)) = (e : ℤ) by
        rw [Nat.cast_sub hm]; ring] at key
    rw [eq, key, smul_smul, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul]
  · rw [cable_core]
    simp only [offAxisPath, offAxisY, offAxisG, offAxisDen, smoothTransition.zero, offAxisAngle,
      sub_zero, one_mul, zero_div, zero_mul, div_one, sin_sub_pi_div_two, cos_sub_pi_div_two,
      add_zero]
    rcases Int.units_eq_one_or e with rfl | rfl <;>
      simp [offAxisMatrix, cos_neg, sin_neg, sub_eq_add_neg, neg_div]
  · have hper : (Function.minimalPeriod (finRotate m ^ 1 : Equiv.Perm (Fin m)) (f i) : ℝ) = m :=
      congrArg Nat.cast (minimalPeriod_finRotate_pow (Nat.coprime_one_left m) _)
    have hψ : torusAngle m 1 0 (f i) (2 * π * m * t) = 2 * π * t := by
      have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      simp only [torusAngle, f]
      field_simp
      simp
    simp only [LoopBands.band, LoopBands.angle, hper, torusRadius, torusHeight, hψ, trackRadius,
      trackHeight, trackU_zero, trackV_zero, offAxisPath, offAxisY, offAxisG, offAxisDen,
      smoothTransition.one, offAxisAngle, sub_self, zero_mul, sub_zero, add_zero, neg_zero,
      zero_sub, zero_add, mul_zero, solidCover_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [mul_assoc]
    · simp only
      field_simp
    · simp
      field_simp

/-- The cable of slope `(m, 1)` is the closed braid with negative crossings only. -/
theorem shellMap_decorate_offAxis_one {m : ℕ} (hm : 0 < m) :
    shellMap (a : R) z δ (decorate (a : R) z δ (offAxisMatrix m 1)
      (FramedAnnulus.closure (a : R) z δ (n := 1) ([] : List (Fin (1 - 1) × Bool)))) =
      ((a⁻¹ : Rˣ) : R) • FramedAnnulus.closure (a : R) z δ (crossingWord m 0) := by
  rcases (Nat.one_le_iff_ne_zero.2 hm.ne').eq_or_lt with rfl | hm2
  · rw [decorate_congr (γ := twistMatrix 1) (by simp [offAxisMatrix, twistMatrix])
      (by simp [offAxisMatrix, twistMatrix]), shellMap_decorate_twist, _root_.zpow_neg_one]
    rfl
  have h := LoopBands.isConfLoop_neg (isConfLoop_torus hm one_pos le_rfl zero_lt_one 0)
  have e : (fun k θ => -(((1 : ℤˣ) : ℤ) : ℝ) * torusHeight m 1 0 0 k θ) = -torusHeight m 1 0 0 := by
    funext k θ
    simp
  have := shellMap_decorate_offAxis_aux a z δ hm 1 (w := crossingWord m 0)
    (LoopBands.numCycles_crossingWord hm)
    (by rw [LoopBands.exponentSum_crossingWord_zero]; simp) (by rw [e]; exact h)
    (by simp only [e]; exact LoopBands.loopClass_torus_neg hm2 h)
  simpa [_root_.zpow_neg_one] using this

/-- The cable of slope `(m, -1)` is the closed braid with positive crossings only. -/
theorem shellMap_decorate_offAxis_neg_one {m : ℕ} (hm : 0 < m) :
    shellMap (a : R) z δ (decorate (a : R) z δ (offAxisMatrix m (-1))
      (FramedAnnulus.closure (a : R) z δ (n := 1) ([] : List (Fin (1 - 1) × Bool)))) =
      (a : R) • FramedAnnulus.closure (a : R) z δ (crossingWord m (m - 1)) := by
  rcases (Nat.one_le_iff_ne_zero.2 hm.ne').eq_or_lt with rfl | hm2
  · rw [decorate_congr (γ := twistMatrix (-1)) (by simp [offAxisMatrix, twistMatrix])
      (by simp [offAxisMatrix, twistMatrix]), shellMap_decorate_twist, neg_neg, zpow_one]
    rfl
  have h := isConfLoop_torus hm one_pos le_rfl zero_lt_one 0
  have e : (fun k θ => -(((-1 : ℤˣ) : ℤ) : ℝ) * torusHeight m 1 0 0 k θ) =
      torusHeight m 1 0 0 := by
    funext k θ
    simp
  have := shellMap_decorate_offAxis_aux a z δ hm (-1) (w := crossingWord m (m - 1))
    (LoopBands.numCycles_crossingWord hm)
    (by rw [LoopBands.exponentSum_crossingWord_pred]; simp) (by rw [e]; exact h)
    (by simp only [e]; exact LoopBands.loopClass_torus hm2 h)
  simpa using this

end Homfly.Cables
