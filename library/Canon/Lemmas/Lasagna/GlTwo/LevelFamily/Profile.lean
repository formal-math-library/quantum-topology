/-
A time profile at rest near the ends and moving strictly between.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Basic
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The rested profile

`restProfile` is `0` before the time `1/8`, `1` after `7/8`, monotone, and has positive derivative
between.  Paths along it are transversal as soon as the family is cut transversally where they
move and their rests are regular parameters.

## Main results

* `Lasagna.GlTwo.restProfile` and its properties.
* `LevelFamily.isTransversal_restPath`: transversality of a rested path in parameters.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- The rested profile. -/
def restProfile (t : ℝ) : ℝ :=
  t * Knot.smoothStep (1 / 8) (1 / 4) t + (1 - t) * (1 - Knot.smoothStep (1 / 8) (1 / 4) (1 - t))

theorem contDiff_restProfile : ContDiff ℝ ∞ restProfile :=
  (contDiff_id.mul (Knot.contDiff_smoothStep _ _)).add
    ((contDiff_const.sub contDiff_id).mul (contDiff_const.sub
      ((Knot.contDiff_smoothStep _ _).comp (contDiff_const.sub contDiff_id))))

theorem restProfile_eq_of_le {t : ℝ} (ht : t ≤ 3 / 4) :
    restProfile t = t * Knot.smoothStep (1 / 8) (1 / 4) t := by
  rw [restProfile, Knot.smoothStep_of_ge (show (1 / 8 : ℝ) < 1 / 4 by norm_num)
    (show (1 / 4 : ℝ) ≤ 1 - t by linarith), sub_self, mul_zero, add_zero]

theorem restProfile_eq_of_ge {t : ℝ} (ht : 1 / 4 ≤ t) :
    restProfile t = 1 - (1 - t) * Knot.smoothStep (1 / 8) (1 / 4) (1 - t) := by
  rw [restProfile, Knot.smoothStep_of_ge (show (1 / 8 : ℝ) < 1 / 4 by norm_num) ht]
  ring

theorem restProfile_of_le {t : ℝ} (ht : t ≤ 1 / 8) : restProfile t = 0 := by
  rw [restProfile_eq_of_le (by linarith),
    Knot.smoothStep_of_le (by norm_num : (1 / 8 : ℝ) < 1 / 4) ht, mul_zero]

theorem restProfile_of_ge {t : ℝ} (ht : 7 / 8 ≤ t) : restProfile t = 1 := by
  rw [restProfile_eq_of_ge (by linarith),
    Knot.smoothStep_of_le (by norm_num : (1 / 8 : ℝ) < 1 / 4) (by linarith : 1 - t ≤ 1 / 8),
    mul_zero, sub_zero]

theorem deriv_restProfile_pos {t : ℝ} (h1 : 1 / 8 < t) (h2 : t < 7 / 8) :
    0 < deriv restProfile t := by
  set s := Knot.smoothStep (1 / 8) (1 / 4)
  have h24 : (1 / 8 : ℝ) < 1 / 4 := by norm_num
  have hsd : ∀ u, HasDerivAt s (deriv s u) u := fun u =>
    ((Knot.contDiff_smoothStep _ _).differentiable (by simp) u).hasDerivAt
  have hsd0 : ∀ u, 0 ≤ deriv s u := fun u => (Knot.monotone_smoothStep h24).deriv_nonneg
  have hspos : ∀ u, (1 / 8 : ℝ) < u → 0 < s u := fun u hu =>
    Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))
  rcases le_or_gt t (1 / 2) with h | h
  · have he : restProfile =ᶠ[𝓝 t] fun u => u * s u :=
      eventually_of_mem (Iio_mem_nhds (show t < 3 / 4 by linarith)) fun u hu =>
        restProfile_eq_of_le (le_of_lt hu)
    rw [he.deriv_eq, ((hasDerivAt_id' t).fun_mul (hsd t)).deriv, one_mul]
    nlinarith [hspos t h1, hsd0 t]
  · have he : restProfile =ᶠ[𝓝 t] fun u => 1 - (1 - u) * s (1 - u) :=
      eventually_of_mem (Ioi_mem_nhds (show 1 / 4 < t by linarith)) fun u hu =>
        restProfile_eq_of_ge (le_of_lt hu)
    have h3 : HasDerivAt (fun u => 1 - (1 - u) * s (1 - u))
        (s (1 - t) + (1 - t) * deriv s (1 - t)) t :=
      ((((hasDerivAt_id' t).const_sub 1).fun_mul
        ((hsd (1 - t)).comp t ((hasDerivAt_id' t).const_sub 1))).const_sub 1).congr_deriv
        (by simp [Function.comp_apply]; ring)
    rw [he.deriv_eq, h3.deriv]
    nlinarith [hspos (1 - t) (by linarith), hsd0 (1 - t)]

theorem restProfile_mem_Icc (t : ℝ) : restProfile t ∈ Icc (0 : ℝ) 1 := by
  have hs : ∀ u, Knot.smoothStep (1 / 8 : ℝ) (1 / 4) u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Knot.smoothStep_nonneg _ _ u, Knot.smoothStep_le_one _ _ u⟩
  rcases le_or_gt t (1 / 8) with h | h
  · simp [restProfile_of_le h]
  rcases le_or_gt (7 / 8) t with h' | h'
  · simp [restProfile_of_ge h']
  rcases le_or_gt t (1 / 2) with h'' | h''
  · rw [restProfile_eq_of_le (by linarith)]
    constructor <;> nlinarith [(hs t).1, (hs t).2]
  · rw [restProfile_eq_of_ge (by linarith)]
    constructor <;> nlinarith [(hs (1 - t)).1, (hs (1 - t)).2]

/-- The rested profile is still at the two rests. -/
theorem deriv_restProfile_eq_zero {t : ℝ} (h : t ≤ 1 / 8 ∨ 7 / 8 ≤ t) :
    deriv restProfile t = 0 := by
  rcases h with h | h
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun u => by
      rw [restProfile_of_le h]; exact (restProfile_mem_Icc u).1)
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun u => by
      rw [restProfile_of_ge h]; exact (restProfile_mem_Icc u).2)

/-- The rested profile never runs back. -/
theorem deriv_restProfile_nonneg (t : ℝ) : 0 ≤ deriv restProfile t := by
  by_cases h : t ≤ 1 / 8 ∨ 7 / 8 ≤ t
  · exact (deriv_restProfile_eq_zero h).ge
  · push Not at h
    exact (deriv_restProfile_pos h.1 h.2).le

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q}

/-- A straight segment of parameters run along the rested profile is transversal when the family
is cut transversally by the direction of the segment and the two ends are regular. -/
theorem isTransversal_restPath (a b : Q) (hdom : ∀ r ∈ Icc (0 : ℝ) 1, a + r • (b - a) ∈ W.dom)
    (ha : W.IsRegular a) (hb : W.IsRegular b)
    (hsur : ∀ r ∈ Icc (0 : ℝ) 1, ∀ U g, W.IsEquation U g → ∀ x,
      (a + r • (b - a), x) ∈ U ∩ W.carrier →
        Function.Surjective fun v : R3 × ℝ =>
          fderiv ℝ g (a + r • (b - a), x) (v.2 • (b - a), v.1)) :
    W.IsTransversal fun t => a + restProfile t • (b - a) := by
  set γ : ℝ → Q := fun t => a + restProfile t • (b - a)
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_restProfile.smul contDiff_const)
  refine ⟨hγ, ⟨1 / 8, by norm_num, fun t ht => ?_, fun t ht => ?_⟩,
    fun t => hdom _ (restProfile_mem_Icc t), fun U g hg z hz y => ?_⟩
  · simp only [γ, restProfile_of_le ht.le,
      restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
  · simp only [γ, restProfile_of_ge (show 7 / 8 ≤ t by linarith),
      restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]
  have rest : ∀ {q}, W.IsRegular q → γ z.2 = q → ∃ x, fderiv ℝ (g ∘ pathPoint γ) z x = y := by
    intro q hq e
    have hz' : (q, z.1) ∈ U ∩ W.carrier := e ▸ hz
    obtain ⟨v, hv⟩ := hq.2 U g hg z.1 hz' y
    refine ⟨(v, 0), ?_⟩
    rw [fderiv_comp_pathPoint hγ hg hz.1]
    simpa [pathPoint, e] using hv
  rcases le_or_gt z.2 (1 / 8) with h1 | h1
  · exact rest ha (by simp [γ, restProfile_of_le h1])
  rcases le_or_gt (7 / 8) z.2 with h2 | h2
  · exact rest hb (by simp [γ, restProfile_of_ge h2])
  obtain ⟨v, hv⟩ := hsur _ (restProfile_mem_Icc z.2) U g hg z.1 hz y
  have hd : deriv γ z.2 = deriv restProfile z.2 • (b - a) := by
    simp only [γ]
    rw [deriv_const_add, deriv_smul_const (contDiff_restProfile.differentiable (by simp) _)]
  refine ⟨(v.1, v.2 / deriv restProfile z.2), ?_⟩
  rw [fderiv_comp_pathPoint hγ hg hz.1, hd, smul_smul,
    div_mul_cancel₀ _ (deriv_restProfile_pos h1 h2).ne']
  exact hv

end LevelFamily

end Lasagna.GlTwo

end
