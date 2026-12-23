/-
Horoballs at the parabolic fixed points of a complete structure.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.NullVector
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Horoballs avoid the lifts of compact sets

The pairing with a null vector is small on the horoballs at its point.  A translation at that
point in a freely acting properly discontinuous group moves the points of a small horoball by
little, so that horoball misses the translates of a compact set.  Horoballs are convex in the
hyperboloid model, so loops in them contract inside them.

## Main results

* `Hyperbolic.exists_horoball_avoids`: the horoball.
* `Hyperbolic.exists_horoball_contraction`: the contraction of a loop.
-/

noncomputable section

open Set Topology Complex
open scoped MatrixGroups OnePoint unitInterval

namespace Hyperbolic

open Hyperbolic.UpperHalfSpace
open _root_.UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_smul_left
  minkowskiPairing_smul_right minkowskiPairing_add_left minkowskiPairing_add_right)

variable {X : Type*} [TopologicalSpace X]

/-- The points of a compact set are moved a definite distance by the group. -/
theorem exists_displacement_bound (S : CompleteStructure X) {K : Set UpperHalfSpace}
    (hK : IsCompact K) :
    ∃ δ > 0, ∀ q ∈ K, ∀ g ∈ S.Γ, dist q (g q) < δ → g = 1 := by
  have hcov := S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph
  choose e he heq using fun q => hcov q
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hK (c := fun q => (e q).source)
    (fun q => (e q).open_source) fun q _ => mem_iUnion.2 ⟨q, he q⟩
  refine ⟨δ, hδ, fun q hq g hg hd => ?_⟩
  obtain ⟨i, hi⟩ := hball q hq
  have h := hi (Metric.mem_ball_self hδ)
  have h' := hi (show g q ∈ Metric.ball q δ by rwa [Metric.mem_ball, dist_comm])
  refine S.free g hg q ((e i).injOn h' h ?_)
  rw [← congrFun (heq i) q, ← congrFun (heq i) (g q), S.proj_apply_of_mem hg]

/-- The pairing of a point with the null vector of `∞`. -/
theorem pairing_sheetVector_infty (p : UpperHalfSpace) :
    minkowskiPairing (sheetVector p) (nullVector ∞) = 1 / (2 * p.t) := by
  have h : sheetVector p = ![(p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 + 1) / (2 * p.t), p.z.re / p.t,
      p.z.im / p.t, (p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 - 1) / (2 * p.t)] := rfl
  have := p.t_pos
  rw [h, nullVector_infty]
  simp [minkowskiPairing]
  field_simp
  ring

/-- A unipotent matrix at `∞` moves a point by little where the pairing with `∞` is small. -/
theorem cosh_dist_translation {P : SL(2, ℂ)} (h10 : P 1 0 = 0) (h00 : P 0 0 = P 1 1)
    (p : UpperHalfSpace) :
    Real.cosh (dist p (P • p)) =
      1 + 2 * normSq (P 0 1) * minkowskiPairing (sheetVector p) (nullVector ∞) ^ 2 := by
  have hd : P 1 1 * P 1 1 = 1 := by
    have := P.det_coe
    rwa [Matrix.det_fin_two, h10, mul_zero, sub_zero, h00] at this
  have hn : normSq (P 1 1) = 1 := by
    have := congrArg normSq hd
    rw [map_mul, map_one] at this
    nlinarith [normSq_nonneg (P 1 1)]
  have ht : (P • p).t = p.t := by rw [smul_t_eq, h10]; simp [hn]
  have hz : (P • p).z - p.z = P 0 1 * (starRingEnd ℂ) (P 1 1) := by
    have e : P 1 1 * (starRingEnd ℂ) (P 1 1) = 1 := by rw [mul_conj, hn]; simp
    rw [smul_z_eq, h10, h00]
    simp [hn]
    linear_combination p.z * e
  have hs : ∀ q : UpperHalfSpace, sheetVector q =
      ![(q.z.re ^ 2 + q.z.im ^ 2 + q.t ^ 2 + 1) / (2 * q.t), q.z.re / q.t,
        q.z.im / q.t, (q.z.re ^ 2 + q.z.im ^ 2 + q.t ^ 2 - 1) / (2 * q.t)] := fun q => rfl
  have hnorm : normSq (P 0 1) = ((P • p).z.re - p.z.re) ^ 2 + ((P • p).z.im - p.z.im) ^ 2 := by
    rw [← sub_re, ← sub_im, hz, ← show normSq (P 0 1 * (starRingEnd ℂ) (P 1 1)) = normSq (P 0 1) by
      rw [map_mul, normSq_conj, hn, mul_one], normSq_apply]
    ring
  have := p.t_pos
  rw [cosh_dist_eq_pairing, pairing_sheetVector_infty, hs, hs, ht, hnorm]
  simp [minkowskiPairing]
  field_simp
  ring

/-- **A horoball at a parabolic fixed point misses the lifts of a compact set.** -/
theorem exists_horoball_avoids (S : CompleteStructure X) {K : Set UpperHalfSpace}
    (hK : IsCompact K) (Q P : SL(2, ℂ)) (hP : moebius (Q * P * Q⁻¹) ∈ S.Γ) (h10 : P 1 0 = 0)
    (h00 : P 0 0 = P 1 1) (h01 : P 0 1 ≠ 0) :
    ∃ r > 0, ∀ Y : UpperHalfSpace,
      minkowskiPairing (sheetVector Y) (moebiusLinear Q (nullVector ∞)) < r →
        S.proj Y ∉ S.proj '' K := by
  obtain ⟨δ, hδ, hbd⟩ := exists_displacement_bound S hK
  have hN : 0 < normSq (P 0 1) := normSq_pos.2 h01
  refine ⟨Real.sqrt ((Real.cosh δ - 1) / (2 * normSq (P 0 1))), Real.sqrt_pos.2 (div_pos
    (sub_pos.2 (Real.one_lt_cosh.2 hδ.ne')) (by positivity)), fun Y hY ⟨q, hq, hqY⟩ => ?_⟩
  set p := Q⁻¹ • Y with hp
  have hQp : Q • p = Y := smul_inv_smul Q Y
  have hpair : minkowskiPairing (sheetVector p) (nullVector ∞) =
      minkowskiPairing (sheetVector Y) (moebiusLinear Q (nullVector ∞)) := by
    conv_rhs => rw [← hQp, ← moebiusLinear_sheetVector, minkowskiPairing_moebiusLinear]
  have h0 : 0 ≤ minkowskiPairing (sheetVector p) (nullVector ∞) := by
    rw [pairing_sheetVector_infty]
    have := p.t_pos
    positivity
  rw [← hpair, Real.lt_sqrt h0, lt_div_iff₀ (by positivity)] at hY
  obtain ⟨γ, hγ⟩ := S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 hqY
  have hγY : γ.1 Y = q := hγ
  set τ := moebius (Q * P * Q⁻¹)
  have hτY : τ Y = Q • (P • p) := by
    show (Q * P * Q⁻¹) • Y = _
    rw [mul_smul, mul_smul]
  have hd : dist Y (τ Y) < δ := by
    rw [hτY, ← hQp, show Q • p = moebius Q p from rfl, show Q • (P • p) =
        moebius Q (P • p) from rfl,
      (moebius Q).dist_eq, ← abs_of_nonneg dist_nonneg, ← abs_of_pos hδ, ← Real.cosh_lt_cosh,
      cosh_dist_translation h10 h00]
    linarith
  have h1 := hbd q hq (γ.1 * τ * γ.1⁻¹) (S.Γ.mul_mem (S.Γ.mul_mem γ.2 hP) (S.Γ.inv_mem γ.2)) (by
    rw [← hγY, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self,
      γ.1.dist_eq]
    exact hd)
  have hτ1 : τ = 1 := by simpa using h1
  have hPp : P • p = p := MulAction.injective Q (by
    show Q • (P • p) = Q • p
    rw [← hτY, hτ1, hQp]
    rfl)
  have h2 := cosh_dist_translation h10 h00 p
  rw [hPp, dist_self, Real.cosh_zero, pairing_sheetVector_infty] at h2
  have := p.t_pos
  have : (0 : ℝ) < 2 * normSq (P 0 1) * (1 / (2 * p.t)) ^ 2 := by positivity
  linarith

/-- **Loops in a horoball contract inside it.** -/
theorem exists_horoball_contraction {v : Fin 4 → ℝ} {r : ℝ} (Y : C(I, UpperHalfSpace))
    (hloop : Y 1 = Y 0) (hY : ∀ s, minkowskiPairing (sheetVector (Y s)) v < r)
    (hv : ∀ p, 0 ≤ minkowskiPairing (sheetVector p) v) :
    ∃ H : C(I × I, UpperHalfSpace), (∀ s, H (0, s) = Y s) ∧ (∀ s, H (1, s) = Y 0) ∧
      (∀ u, H (u, 0) = Y 0 ∧ H (u, 1) = Y 0) ∧
      ∀ x, minkowskiPairing (sheetVector (H x)) v < r := by
  let c : I × I → Fin 4 → ℝ := fun x =>
    (1 - (x.1 : ℝ)) • sheetVector (Y x.2) + (x.1 : ℝ) • sheetVector (Y 0)
  have hcc : ∀ x, 1 ≤ minkowskiPairing (c x) (c x) := fun x => by
    have h1 := Real.one_le_cosh (dist (Y x.2) (Y 0))
    rw [cosh_dist_eq_pairing] at h1
    have hs := mul_nonneg x.1.2.1 (sub_nonneg.2 x.1.2.2)
    simp only [c, minkowskiPairing_add_left, minkowskiPairing_add_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, sheetVector_self,
      minkowskiPairing_comm (sheetVector (Y 0)) (sheetVector (Y x.2))]
    nlinarith
  have hc0 : ∀ x, 0 < c x 0 := fun x => by
    have hu := x.1.2.1
    have hu' : 0 ≤ 1 - (x.1 : ℝ) := sub_nonneg.2 x.1.2.2
    have h₁ := sheetVector_zero_pos (Y x.2)
    have h₀ := sheetVector_zero_pos (Y 0)
    simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hu with h | h
    · simpa [← h] using h₁
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu' h₁.le) (mul_pos h h₀)
  let N : I × I → ℝ := fun x => Real.sqrt (minkowskiPairing (c x) (c x))
  have hN1 : ∀ x, 1 ≤ N x := fun x => Real.one_le_sqrt.2 (hcc x)
  have hN0 : ∀ x, 0 < N x := fun x => one_pos.trans_le (hN1 x)
  have hex : ∀ x, ∃ p, sheetVector p = (N x)⁻¹ • c x := fun x => by
    refine exists_sheetVector_eq ?_ (mul_pos (inv_pos.2 (hN0 x)) (hc0 x))
    rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, ← mul_assoc, ← mul_inv, ← sq,
      Real.sq_sqrt (zero_le_one.trans (hcc x)),
      inv_mul_cancel₀ (one_pos.trans_le (hcc x)).ne']
  choose p hp using hex
  have hcont : Continuous p := by
    refine continuous_of_continuous_sheetVector ?_
    simp only [hp]
    have hc : Continuous c :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_sheetVector.comp (Y.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    have hN : Continuous N := by
      refine Real.continuous_sqrt.comp ?_
      simp only [minkowskiPairing]
      fun_prop
    exact (hN.inv₀ fun x => (hN0 x).ne').smul hc
  have hfix : ∀ x q, c x = sheetVector q → p x = q := fun x q h => sheetVector_injective (by
    rw [hp x, show N x = 1 by simp only [N, h, sheetVector_self, Real.sqrt_one], inv_one, one_smul,
      h])
  refine ⟨⟨p, hcont⟩, fun s => hfix _ _ (by simp [c]), fun s => hfix _ _ (by simp [c]),
    fun u => ⟨hfix _ _ ?_, hfix _ _ ?_⟩, fun x => ?_⟩
  · simp only [c, ← add_smul, sub_add_cancel, one_smul]
  · simp only [c, hloop, ← add_smul, sub_add_cancel, one_smul]
  · show minkowskiPairing (sheetVector (p x)) v < r
    rw [hp, minkowskiPairing_smul_left]
    have hu : (x.1 : ℝ) ∈ Icc (0 : ℝ) 1 := x.1.2
    have hcv : minkowskiPairing (c x) v < r := by
      simp only [c, minkowskiPairing_add_left, minkowskiPairing_smul_left]
      rcases eq_or_lt_of_le hu.1 with h | h
      · simpa [← h] using hY x.2
      · calc _ < (1 - (x.1 : ℝ)) * r + x.1 * r :=
            add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hY x.2).le (sub_nonneg.2 hu.2))
              (mul_lt_mul_of_pos_left (hY 0) h)
          _ = r := by ring
    have hcv0 : 0 ≤ minkowskiPairing (c x) v := by
      simp only [c, minkowskiPairing_add_left, minkowskiPairing_smul_left]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hu.2) (hv _)) (mul_nonneg hu.1 (hv _))
    exact (mul_le_of_le_one_left hcv0 (inv_le_one_of_one_le₀ (hN1 x))).trans_lt hcv

end Hyperbolic

end
