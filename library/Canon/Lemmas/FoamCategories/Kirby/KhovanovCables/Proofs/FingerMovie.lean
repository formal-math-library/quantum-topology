/-
A thin finger in stages.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.GrowthPieces

/-!
# A thin finger in stages

The birth of a thin finger, its growth and its closing, one after the other, sweep out the same
surface as a finger that is born at all angles at once.

## Main definitions

* `FoamCat.KirbyColour.stageTime t₁ t`: the time of the finger at the time `t` of the three stages.

## Main results

* `FoamCat.KirbyColour.IsThin.isTransversal_stage`: each stage is a transversal path.
* `FoamCat.KirbyColour.IsThin.exists_isotopicB_stages`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Diagram Set Filter
open Lasagna.GlTwo

noncomputable section

namespace FoamCat.KirbyColour

theorem le_or_le_of_deriv_restProfile {t : ℝ} (h : deriv restProfile t = 0) :
    t ≤ 1 / 8 ∨ 7 / 8 ≤ t := by
  by_contra! h'
  exact (deriv_restProfile_pos h'.1 h'.2).ne' h

/-- The time of the finger in the three stages: the first ends at `1 / 3` and the second at `t₁`. -/
def stageTime (t₁ t : ℝ) : ℝ :=
  1 / 3 * restProfile (2 * t) + (t₁ - 1 / 3) * restProfile (4 * t - 2) +
    (1 - t₁) * restProfile (4 * t - 3)

theorem pathJoin_timePath (t₁ : ℝ) : pathJoin (timePath 0 (1 / 3))
    (pathJoin (timePath (1 / 3) t₁) (timePath t₁ 1)) = fun t => (0, stageTime t₁ t) := by
  funext t
  simp only [pathJoin, timePath, stageTime]
  split_ifs with h1 h2
  · rw [restProfile_of_le (show 4 * t - 2 ≤ 1 / 8 by linarith),
      restProfile_of_le (show 4 * t - 3 ≤ 1 / 8 by linarith)]
    ring_nf
  · rw [restProfile_of_ge (show 7 / 8 ≤ 2 * t by linarith),
      restProfile_of_le (show 4 * t - 3 ≤ 1 / 8 by linarith)]
    ring_nf
  · rw [restProfile_of_ge (show 7 / 8 ≤ 2 * t by linarith),
      restProfile_of_ge (show 7 / 8 ≤ 4 * t - 2 by linarith)]
    ring_nf

theorem contDiff_stageTime (t₁ : ℝ) : ContDiff ℝ ∞ (stageTime t₁) := by
  have h : ∀ a b : ℝ, ContDiff ℝ ∞ fun t => restProfile (a * t - b) := fun a b =>
    contDiff_restProfile.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.mul (by simpa using h 2 0)).add (contDiff_const.mul (h 4 2))).add
    (contDiff_const.mul (h 4 3))

theorem deriv_stageTime (t₁ t : ℝ) : deriv (stageTime t₁) t =
    2 / 3 * deriv restProfile (2 * t) + 4 * (t₁ - 1 / 3) * deriv restProfile (4 * t - 2) +
      4 * (1 - t₁) * deriv restProfile (4 * t - 3) := by
  have h : ∀ a b : ℝ, HasDerivAt (fun t => restProfile (a * t - b))
      (deriv restProfile (a * t - b) * a) t := fun a b => by
    have h1 : HasDerivAt (fun t : ℝ => a * t - b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).sub_const b
    exact ((contDiff_restProfile.differentiable (by simp) _).hasDerivAt.comp t h1)
  have h2 := h 2 0
  simp only [sub_zero] at h2
  have := ((h2.const_mul (1 / 3)).add ((h 4 2).const_mul (t₁ - 1 / 3))).add
    ((h 4 3).const_mul (1 - t₁))
  refine (HasDerivAt.deriv this).trans ?_
  ring

section

variable {t₁ : ℝ} (h0 : 1 / 3 < t₁) (h1 : t₁ < 1)
include h0 h1

theorem monotone_stageTime : Monotone (stageTime t₁) := fun a b hab => by
  have h2 := monotone_restProfile (show 2 * a ≤ 2 * b by linarith)
  have h3 := monotone_restProfile (show 4 * a - 2 ≤ 4 * b - 2 by linarith)
  have h4 := monotone_restProfile (show 4 * a - 3 ≤ 4 * b - 3 by linarith)
  simp only [stageTime]
  linarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h0.le),
    mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h1.le)]

/-- The time stands still at the ends of the stages only. -/
theorem stageTime_of_deriv {t : ℝ} (h : deriv (stageTime t₁) t = 0) : stageTime t₁ t = 0 ∨
    stageTime t₁ t = 1 / 3 ∨ stageTime t₁ t = t₁ ∨ stageTime t₁ t = 1 := by
  rw [deriv_stageTime] at h
  have h2 := deriv_restProfile_nonneg (2 * t)
  have h3 := mul_nonneg (sub_nonneg.2 h0.le) (deriv_restProfile_nonneg (4 * t - 2))
  have h4 := mul_nonneg (sub_nonneg.2 h1.le) (deriv_restProfile_nonneg (4 * t - 3))
  have h5 := le_or_le_of_deriv_restProfile (show deriv restProfile (2 * t) = 0 by linarith)
  have h6 := le_or_le_of_deriv_restProfile ((mul_eq_zero_iff_left (sub_pos.2 h0).ne').1
    (show (t₁ - 1 / 3) * deriv restProfile (4 * t - 2) = 0 by linarith))
  have h7 := le_or_le_of_deriv_restProfile ((mul_eq_zero_iff_left (sub_pos.2 h1).ne').1
    (show (1 - t₁) * deriv restProfile (4 * t - 3) = 0 by linarith))
  simp only [stageTime]
  rcases h5 with h5 | h5
  · left
    rw [restProfile_of_le h5, restProfile_of_le (by linarith), restProfile_of_le (by linarith)]
    ring
  rcases h6 with h6 | h6
  · right; left
    rw [restProfile_of_ge h5, restProfile_of_le h6, restProfile_of_le (by linarith)]
    ring
  rcases h7 with h7 | h7
  · right; right; left
    rw [restProfile_of_ge h5, restProfile_of_ge h6, restProfile_of_le h7]
    ring
  · right; right; right
    rw [restProfile_of_ge h5, restProfile_of_ge h6, restProfile_of_ge h7]
    ring

end

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ} {i : Fin n}
  {y : Parallel m → ℝ} {ε r : ℝ}

namespace IsThin

variable (h : IsThin ε r i y) (hy : ArePlaces y) (T : Knot.Tube L) {θ₀ t₁ : ℝ}
  (ht₁ : t₁ ∈ Icc (2 / 3 : ℝ) 1)
  (hend : fingerEnd (2 * ε * r) t₁ ≤ 2 * Real.pi - 2 * (2 * ε * r))
include h ht₁ hend

/-- At the ends of the stages there is no finger, or it is a link. -/
theorem fderiv_ne_zero_of_stage {t θ : ℝ} (ht : t = 0 ∨ t = 1 / 3 ∨ t = t₁ ∨ t = 1)
    (h0 : fingerHeight ε r θ₀ (t, θ) = 0) : fderiv ℝ (fingerHeight ε r θ₀) (t, θ) (0, 1) ≠ 0 := by
  have hm := monotone_fingerEnd h.short (show 1 / 3 ≤ t₁ by linarith [ht₁.1])
  rcases ht with rfl | rfl | rfl | rfl
  · exact absurd h0 ((h.isGrowth θ₀).neg θ).ne
  · exact h.fderiv_ne_zero (by norm_num) (hm.trans hend) h0
  · exact h.fderiv_ne_zero (by linarith [ht₁.1]) hend h0
  · exact absurd (((h.isGrowth θ₀).eq_sq 1 le_rfl θ).symm.trans h0) (pow_pos h.pos 2).ne'

/-- **Each stage is a transversal path.** -/
theorem isTransversal_stage {a b : ℝ} (ha : a = 0 ∨ a = 1 / 3 ∨ a = t₁ ∨ a = 1)
    (hb : b = 0 ∨ b = 1 / 3 ∨ b = t₁ ∨ b = 1) (hab : a ≠ b) :
    (h.family hy T θ₀).IsTransversal (timePath a b) := by
  have hle : ∀ {c}, (c = 0 ∨ c = 1 / 3 ∨ c = t₁ ∨ c = 1) → c ∈ Icc (0 : ℝ) 1 := by
    rintro c (rfl | rfl | rfl | rfl)
    exacts [⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩, ⟨by linarith [ht₁.1], ht₁.2⟩,
      ⟨zero_le_one, le_rfl⟩]
  have hd : ∀ t, deriv (fun t => a + restProfile t * (b - a)) t = deriv restProfile t * (b - a) :=
    fun t => (((contDiff_restProfile.differentiable (by simp) t).hasDerivAt.mul_const
      (b - a)).const_add a).deriv
  refine (h.isGrowth θ₀).isTransversal hy h.lt h.apart T (b := fun _ => 0)
    (h := fun t => a + restProfile t * (b - a)) contDiff_const
    (contDiff_const.add (contDiff_restProfile.mul contDiff_const)) (timePath_rest a b)
    (fun t => (timePath_mem (hle ha) (hle hb) t).2.trans_lt one_lt_two) fun t θ h0 => ?_
  rw [growthHeight_zero] at h0
  rw [hd]
  by_cases h1 : deriv restProfile t = 0
  · right
    rw [show (((0 : ℝ × ℝ), (1 : ℝ)) : (ℝ × ℝ) × ℝ) = ((0, 0), 1) from rfl,
      (h.isGrowth θ₀).fderiv_growthHeight]
    have h2 : a + restProfile t * (b - a) = a ∨ a + restProfile t * (b - a) = b := by
      rcases le_or_le_of_deriv_restProfile h1 with h2 | h2
      · exact .inl (by rw [restProfile_of_le h2]; ring)
      · exact .inr (by rw [restProfile_of_ge h2]; ring)
    have h3 := h.fderiv_ne_zero_of_stage (θ₀ := θ₀) ht₁ hend
      (h2.elim (fun e => by rwa [e]) fun e => by rwa [e]) h0
    simpa using h3
  · exact .inl ⟨deriv_const _ _, mul_ne_zero h1 (sub_ne_zero.2 hab.symm)⟩

/-- **The three stages are isotopic to the finger born at all angles at once**, whose constant
squared half widths are `w t`. -/
theorem exists_isotopicB_stages {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw0 : ∀ t ≤ (1 / 4 : ℝ), w t = -r ^ 2) (hw1 : ∀ t ≥ (3 / 4 : ℝ), w t = r ^ 2)
    (hwd : ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), 0 < deriv w t) {Z V W X : SpaceLink}
    {B : Knot.LinkCobordism Z.2 V.2} {G : Knot.LinkCobordism V.2 W.2}
    {C : Knot.LinkCobordism W.2 X.2}
    (hB : (h.family hy T θ₀).IsPathCobordism (timePath 0 (1 / 3)) B)
    (hG : (h.family hy T θ₀).IsPathCobordism (timePath (1 / 3) t₁) G)
    (hC : (h.family hy T θ₀).IsPathCobordism (timePath t₁ 1) C) :
    ∃ S : Knot.LinkCobordism Z.2 X.2, (B.stack (G.stack C)).IsotopicB S ∧
      ∀ t p, (p, t) ∈ S.carrier ↔ p ∈ fingerSet T i y fun _ => w t := by
  have h1 : t₁ < 1 := by
    refine lt_of_le_of_ne ht₁.2 ?_
    rintro rfl
    rw [fingerEnd_of_ge (by norm_num)] at hend
    linarith [h.length_pos]
  have h0 : 1 / 3 < t₁ := by linarith [ht₁.1]
  have key := fun {a b : ℝ} => h.isTransversal_stage hy T (θ₀ := θ₀) ht₁ hend (a := a) (b := b)
  have hWB := key (.inl rfl) (.inr (.inl rfl)) (by norm_num)
  have hWG := key (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) h0.ne
  have hWC := key (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl))) h1.ne
  have e : timePath (1 / 3) t₁ 1 = timePath t₁ 1 0 :=
    (timePath_one _ _).trans (timePath_zero _ _).symm
  have e' : timePath 0 (1 / 3) 1 = pathJoin (timePath (1 / 3) t₁) (timePath t₁ 1) 0 := by
    simp [pathJoin, timePath_zero, timePath_one]
  have hS := hB.stack (hG.stack hC hWG hWC e) hWB (hWG.join hWC e) e'
  rw [pathJoin_timePath] at hS
  refine (h.isGrowth θ₀).exists_isotopicB hy h.lt h.apart T (contDiff_stageTime t₁)
    (ε := 1 / 32) (by norm_num) (by norm_num) (fun t ht => ?_) (fun t ht => ?_)
    (monotone_stageTime h0 h1) (fun t θ hz => ?_) hw hw0 hw1 hwd hS
  · simp only [stageTime]
    rw [restProfile_of_le (by linarith), restProfile_of_le (by linarith),
      restProfile_of_le (by linarith)]
    ring
  · simp only [stageTime]
    rw [restProfile_of_ge (by linarith), restProfile_of_ge (by linarith),
      restProfile_of_ge (by linarith)]
    ring
  · refine or_iff_not_imp_left.2 fun hd => ?_
    exact h.fderiv_ne_zero_of_stage ht₁ hend (stageTime_of_deriv h0 h1 (not_not.1 hd)) hz

end IsThin

end FoamCat.KirbyColour

end
