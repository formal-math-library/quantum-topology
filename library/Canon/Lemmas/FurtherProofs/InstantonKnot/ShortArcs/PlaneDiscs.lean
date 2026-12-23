/-
Discs in the projective plane about a vertex.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Monomial
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Discs in the projective plane

The plane less a torus is cut along a level.  The part which is left contains discs about two
vertices of the plane, in a line which meets the level in a circle.  Near the boundary of the disc
the solid tori run along this circle.

## Main result

* `FurtherProofs.InstantonKnot.Circuit.exists_planeDiscs`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

/-- **Coordinates about a vertex** of the plane, in which the discs `‖u‖ < 1`, `w` constant, do not
meet the level, and those with `w = 0` end at the core.  They lie in the line through two vertices,
on the side of this one. -/
theorem exists_planeDiscs (k : Fin 3) {j : Fin 3} (hj : j ≠ 2) :
    ∃ P : ℂ × ℂ → ProjectivePlane, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ P ∧
      Function.Injective P ∧ (∀ x, share (k + 2 - j) (P x) ≠ 0) ∧
      (∀ x, ‖x.1‖ < 1 → imbalance (P x) ≠ 0 ∧ angle (P x) ≠ -root k) ∧
      (∀ u, ‖u‖ = 1 → imbalance (P (u, 0)) ≠ 0 ∧ angle (P (u, 0)) = -root k) ∧
      (∀ u, (tube k (P (u, 0))).2 = 0) ∧
      (∀ u, ‖u‖ < 1 → share k (P (u, 0)) = 0 ∧ 1 / 2 < share (k + 2 - j) (P (u, 0))) ∧
      ∃ ν μ : ℤ, |ν| = 1 ∧ ∀ ρ > 0, ∀ w, ∃ (z : Circle) (v : ℂ), ∀ θ : ℝ,
        angle (P (circleMap 0 ρ θ, w)) = z ∧
          tube k (P (circleMap 0 ρ θ, w)) = (Circle.exp (ν * θ), v * Circle.exp (μ * θ)) := by
  have hk (k : Fin 3) : k + 2 - k = 2 ∧ k + 2 - (k + 1) = 1 ∧ k + 2 - (k + 2) = 0 := by
    decide +revert
  obtain ⟨h2, h1, h0⟩ := hk k
  have hj' : j = 0 ∨ j = 1 := by decide +revert
  have hjj (k j : Fin 3) : k + 2 - (k + 2 - j) = j := by decide +revert
  let e := Equiv.subLeft (k + 2)
  let P (x : ℂ × ℂ) : ProjectivePlane := monomial e 0 (chartInv j (toR4 x))
  let n (x : ℂ × ℂ) : ℝ := 1 + ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2
  have hn (x) : 0 < n x := by positivity
  have hp (x) (i i' : Fin 3) :
      pairing (P x) (i, i') = vec j x (k + 2 - i) * conj (vec j x (k + 2 - i')) / n x := by
    have h1 : ∑ l, share (e l) (chartInv j (toR4 x)) = 1 :=
      (Equiv.sum_comp e fun l => share l _).trans (sum_share _)
    have h2 : ∑ l, vec j x l * conj (vec j x l) = n x := by
      simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, n]
      rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_two, vec_self, vec_succAbove, vec_succAbove]
      push_cast
      simp [add_assoc]
    rw [pairing_monomial]
    simp only [Pi.zero_apply, Real.exp_zero, one_pow, one_mul, h1, Complex.ofReal_one, div_one]
    rw [← h2]
    rfl
  have hs (x) (i : Fin 3) : share i (P x) = ‖vec j x (k + 2 - i)‖ ^ 2 / n x := by
    rw [share, hp, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div,
      Complex.ofReal_re]
  have hv2 (x) : vec j x 2 = x.2 := by
    obtain rfl | rfl := hj'
    exacts [rfl, rfl]
  have hv (x) : ‖vec j x 1‖ = ‖vec j x 0‖ ↔ ‖x.1‖ = 1 := by
    obtain rfl | rfl := hj'
    · show ‖x.1‖ = ‖(1 : ℂ)‖ ↔ _
      rw [norm_one]
    · show ‖(1 : ℂ)‖ = ‖x.1‖ ↔ _
      rw [norm_one, eq_comm]
  refine ⟨P, fun x => ?_, ?_, fun x => ?_, fun x hx => ?_, fun u hu => ?_, fun u => ?_,
    fun u hu => ?_, ?_⟩
  · have h3 := isLocalDiffeomorphAt_of_symm_contMDiffOn (I := 𝓡 4) (J := 𝓡 4) (n := ∞)
      (Kirby.ProjectivePlane.chart j).symm (contMDiff_chartInv j).contMDiffOn
      (fun _ hp => (contMDiffAt_chartFun hp).contMDiffWithinAt) (mem_univ (toR4 x))
    exact ((toR4.toDiffeomorph.isLocalDiffeomorph x).comp _ _ h3).comp _ _
      ((monomialDiffeomorph e 0).isLocalDiffeomorph _)
  · exact (monomialDiffeomorph e 0).injective.comp
      ((Function.LeftInverse.injective (chartFun_chartInv j)).comp toR4.injective)
  · rw [hs, hjj, vec_self]
    have := hn x
    simp [this.ne']
  · refine imbalance_ne_zero_and_angle_ne_iff.2 fun h => hx.ne ?_
    have h3 := h.1
    rw [hs, hs, h1, h0, div_left_inj' (hn x).ne', sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      hv] at h3
    exact h3
  · have h3 : share k (P (u, 0)) = 0 := by
      rw [hs, h2, hv2, norm_zero]
      simp
    have h4 : imbalance (P (u, 0)) ≠ 0 := fun h => share_ne_zero_of_imbalance_eq_zero h k h3
    refine ⟨h4, (angle_eq_neg_root_iff h4).2 ⟨?_, ?_⟩⟩
    · rw [hs, hs, h1, h0, (hv (u, 0)).2 hu]
    · rw [h3, hs, h1]
      have : vec j (u, 0) 1 ≠ 0 := by
        obtain rfl | rfl := hj'
        exacts [norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero), one_ne_zero]
      have := hn (u, 0)
      positivity
  · show _ * pairing (P (u, 0)) (k, k + 2) = 0
    rw [hp, h2, hv2, zero_mul, zero_div, mul_zero]
  · rw [hs, hs, h2, hv2, hjj, vec_self, norm_zero, norm_one]
    refine ⟨by simp, ?_⟩
    rw [one_pow, div_lt_div_iff_of_pos_left one_pos two_pos (hn _)]
    have := norm_nonneg u
    simp only [n, norm_zero]
    nlinarith
  · refine ⟨if j = 0 then 1 else -1, if j = 0 then 0 else -1, by split_ifs <;> rfl,
      fun ρ hρ w => ?_⟩
    let x (θ : ℝ) : ℂ × ℂ := (circleMap 0 ρ θ, w)
    have h3 (θ : ℝ) : ‖(x θ).1‖ = ‖(x 0).1‖ := by simp [x]
    have h4 (θ : ℝ) : n (x θ) = n (x 0) := by simp only [n, h3 θ, x]
    have h5 (θ : ℝ) (i : Fin 3) : share i (P (x θ)) = share i (P (x 0)) := by
      rw [hs, hs, h4]
      obtain h6 | ⟨l, h6⟩ := Fin.eq_self_or_eq_succAbove j (k + 2 - i)
      · rw [h6, vec_self, vec_self]
      · rw [h6, vec_succAbove, vec_succAbove]
        fin_cases l
        exacts [congrArg (· ^ 2 / n (x 0)) (h3 θ), rfl]
    have h6 (θ : ℝ) : imbalance (P (x θ)) = imbalance (P (x 0)) := by simp only [imbalance, h5 θ]
    have h7 (θ : ℝ) : circleMap 0 ρ θ = ρ * (Circle.exp θ : ℂ) := by
      rw [circleMap_zero, Circle.coe_exp]
    have h8 (θ : ℝ) : conj (circleMap 0 ρ θ) = ρ * (Circle.exp (-θ) : ℂ) := by
      rw [h7, map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, Circle.exp_neg]
    set c : ℝ := √(share (k + 1) (P (x 0))) / ‖imbalance (P (x 0))‖
    have h9 (θ : ℝ) : tube k (P (x θ)) =
        (direction (vec j (x θ) 1 * conj (vec j (x θ) 0) / n (x 0)),
          c * (w * conj (vec j (x θ) 0) / n (x 0))) := by
      rw [tube, hp, hp, h2, h1, h0, h5, h6, hv2, h4]
    have h10 (θ : ℝ) : angle (P (x θ)) = angle (P (x 0)) := by rw [angle, angle, h6]
    have h11 (a : Circle) : direction (ρ * a / n (x 0)) = a := by
      rw [mul_div_right_comm, ← Complex.ofReal_div]
      exact direction_real_mul (div_pos hρ (hn _)) a
    obtain rfl | rfl := hj'
    · refine ⟨_, c * (w / n (x 0)), fun θ => ⟨h10 θ, (h9 θ).trans (Prod.ext ?_ ?_)⟩⟩
      · show direction (circleMap 0 ρ θ * conj 1 / n (x 0)) = _
        rw [map_one, mul_one, h7, h11]
        simp
      · show c * (w * conj 1 / n (x 0)) = _
        simp
    · refine ⟨_, c * (ρ * w / n (x 0)), fun θ => ⟨h10 θ, (h9 θ).trans (Prod.ext ?_ ?_)⟩⟩
      · show direction (1 * conj (circleMap 0 ρ θ) / n (x 0)) = _
        rw [one_mul, h8, h11]
        simp
      · show c * (w * conj (circleMap 0 ρ θ) / n (x 0)) = _
        rw [h8]
        simp
        ring

end FurtherProofs.InstantonKnot.Circuit
