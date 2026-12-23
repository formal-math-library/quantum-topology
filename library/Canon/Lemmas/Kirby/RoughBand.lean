import Canon.Lemmas.Analysis.AbsPow
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Kirby.CircleBandSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Bands between two circles that are differentiable only finitely often

The strip between the two coplanar unit circles is reparametrized across by the increasing
function `s ↦ (1 + 2 s + x |x| ^ (2 n + 1)) / 4`, `x = 2 s - 1`, which fixes `0` and `1`, has
positive derivative and is not smooth at `1/2`.  The result embeds the unit square and meets the
circles exactly in its two opposite edges, but it is not smooth.
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace Kirby.CircleBand

/-- An increasing bijection of the unit interval that has `2 n + 1` derivatives, but is not
smooth. -/
def roughStep (n : ℕ) (s : ℝ) : ℝ := (1 + 2 * s + (2 * s - 1) * |2 * s - 1| ^ (2 * n + 1)) / 4

theorem hasDerivAt_roughStep (n : ℕ) (s : ℝ) :
    HasDerivAt (roughStep n) ((1 + 2 * (n + 1) * |2 * s - 1| ^ (2 * n + 1)) / 2) s := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
  have h2 := ((h1.const_add 2).add (((hasDerivAt_pow (2 * n) (2 * s - 1)).mul
    (hasDerivAt_mul_abs (2 * s - 1))).comp s h1)).div_const 4
  have e (x : ℝ) : |x| ^ (2 * n + 1) = x ^ (2 * n) * |x| := by
    rw [pow_succ, pow_mul, sq_abs, pow_mul]
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · rcases n with _ | n
    · simp
      ring
    · rw [e, show 2 * (n + 1) - 1 = 2 * n + 1 by lia]
      push_cast
      ring
  · simp only [roughStep, e, Pi.add_apply, Function.comp_apply, Pi.mul_apply]
    ring

theorem strictMono_roughStep (n : ℕ) : StrictMono (roughStep n) :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_roughStep n s).deriv]
    positivity

theorem roughStep_zero (n : ℕ) : roughStep n 0 = 0 := by norm_num [roughStep]

theorem roughStep_one (n : ℕ) : roughStep n 1 = 1 := by norm_num [roughStep]

/-- The strip of half-width `π/3` between the two circles, run across by `roughStep n`. -/
def roughBand (n : ℕ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := band (π / 3) (roughStep n p.1, p.2)

/-- The rough band is not smooth: its middle segment is `s ↦ (1 + roughStep n s, 0, 0)`. -/
theorem not_contDiff_roughBand (n : ℕ) : ¬ ContDiff ℝ ∞ (roughBand n) := fun h => by
  have h0 : ContDiff ℝ ∞ fun x : ℝ => 4 * roughBand n ((x + 1) / 2, 1 / 2) 0 - (x + 6) :=
    (contDiff_const.mul ((contDiff_euclidean.1 h 0).comp (by fun_prop))).sub (by fun_prop)
  refine not_contDiffAt_pow_mul_abs_pow 1 n (h0.contDiffAt.congr_of_eventuallyEq (.of_forall ?_))
  intro x
  simp only [roughBand, band_apply_zero, roughStep]
  ring_nf
  simp
  ring

theorem mem_unitSquare_roughStep (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    (roughStep n p.1, p.2) ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
  ⟨⟨(roughStep_zero n).ge.trans ((strictMono_roughStep n).monotone hp.1.1), hp.1.2⟩,
    ((strictMono_roughStep n).monotone hp.2.1).trans_eq (roughStep_one n), hp.2.2⟩

theorem pi_div_three_lt : π / 3 < π / 2 := by linarith [Real.pi_pos]

theorem injOn_roughBand (n : ℕ) : Set.InjOn (roughBand n) (Set.Icc 0 1) := fun _ hp _ hq h =>
  have h' := injOn_band (by positivity) pi_div_three_lt (mem_unitSquare_roughStep n hp)
    (mem_unitSquare_roughStep n hq) h
  Prod.ext ((strictMono_roughStep n).injective (Prod.mk.inj h').1) (Prod.mk.inj h').2

theorem mfderiv_roughBand_injective (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (roughBand n) p) := by
  have hb := (((contDiff_band (π / 3)).differentiable (by simp)) (roughStep n p.1, p.2)).hasFDerivAt
  have hs := (hasDerivAt_roughStep n p.1).comp_hasFDerivAt (h₂ := roughStep n) p
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hd : fderiv ℝ (roughBand n) p = _ :=
    (hb.comp p (hs.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))).fderiv
  have hi := fderiv_band_injective (a := π / 3) (by positivity) pi_div_three_lt
    (mem_unitSquare_roughStep n hp)
  rw [mfderiv_eq_fderiv, hd]
  intro x y hxy
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hi hxy)
  have h1' : (1 + 2 * (n + 1) * |2 * p.1 - 1| ^ (2 * n + 1)) / 2 * x.1 =
      (1 + 2 * (n + 1) * |2 * p.1 - 1| ^ (2 * n + 1)) / 2 * y.1 := h1
  exact Prod.ext (mul_left_cancel₀ (by positivity) h1') h2

theorem roughBand_mem_range_xyCircle_zero_iff (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    roughBand n p ∈ Set.range (Knot.xyCircle 0) ↔ p.1 = 0 := by
  rw [roughBand, band_mem_range_xyCircle_zero_iff (by positivity) pi_div_three_lt
    (mem_unitSquare_roughStep n hp)]
  exact (strictMono_roughStep n).injective.eq_iff' (roughStep_zero n)

theorem roughBand_mem_range_xyCircle_three_iff (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) : roughBand n p ∈ Set.range (Knot.xyCircle 3) ↔ p.1 = 1 := by
  rw [roughBand, band_mem_range_xyCircle_three_iff (by positivity) pi_div_three_lt
    (mem_unitSquare_roughStep n hp)]
  exact (strictMono_roughStep n).injective.eq_iff' (roughStep_one n)

end Kirby.CircleBand
