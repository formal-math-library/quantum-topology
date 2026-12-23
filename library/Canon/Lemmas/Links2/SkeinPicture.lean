/-
The strings of the local pictures of the skein relations.
-/
import Canon.Lemmas.Links2.FramedPoints
import Canon.Lemmas.Links2.TangentHalfSpace
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The strings of the local pictures

The pictures of the skein relations are drawn in the cube `[-3, 3]³`.  Their strings run from face
to face: near its ends each of them is a piece of a coordinate axis.

## Main results

* `Published2.SkeinPicture.IsStrand`: the properties that the strings of the pictures have in
  common.
-/

open Set Filter
open scoped Topology ContDiff

namespace Published2.SkeinPicture

/-! ### The strings -/

/-- The curves that occur as strings of the pictures: the sum of the first two coordinates grows at
the speed `6`, the curve lies in the cube, and near its ends it is a piece of one of the first two
coordinate axes. -/
structure IsStrand (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ContDiff ℝ ∞ γ
  add_eq : ∀ t, γ t 0 + γ t 1 = 6 * t - 3
  abs_lt : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ a, |γ t a| < 3
  eventuallyEq : ∀ t ∈ ({0, 1} : Set ℝ), ∃ a ≠ (2 : Fin 3),
    γ =ᶠ[𝓝 t] fun u => (6 * u - 3) • EuclideanSpace.single a (1 : ℝ)

namespace IsStrand

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsStrand γ)

include h

theorem linearIndependent (t : ℝ) : LinearIndependent ℝ ![deriv γ t, Homfly.vertical] :=
  linearIndependent_vertical h.contDiff (by norm_num : (6 : ℝ) ≠ 0) (d := -3) h.add_eq t

theorem exists_face {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃ a, |γ t a| = 3 ∧ (∀ b ≠ a, |γ t b| < 3) ∧ deriv γ t a ≠ 0 ∧ Homfly.vertical a = 0 := by
  obtain ⟨a, ha, hγ⟩ := h.eventuallyEq t ht
  have hd : deriv γ t = (6 : ℝ) • EuclideanSpace.single a (1 : ℝ) := by
    refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq ?_ hγ)
    have h1 : HasDerivAt (fun u : ℝ => 6 * u - 3) 6 t := by
      simpa using ((hasDerivAt_id t).const_mul 6).sub_const 3
    exact h1.smul_const _
  have ht3 : |6 * t - 3| = 3 := by
    rcases ht with rfl | rfl <;> norm_num
  refine ⟨a, ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [hγ.eq_of_nhds]
    simpa using ht3
  · rw [hγ.eq_of_nhds]
    simp [hb]
  · rw [hd]
    simp
  · fin_cases a
    · simp [Homfly.vertical]
    · simp [Homfly.vertical]
    · exact absurd rfl ha

theorem mem_standardBall {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) : γ t ∈ Skein.standardBall := by
  obtain ⟨a, ha, hb, -⟩ := h.exists_face ht
  intro b
  by_cases hba : b = a
  · exact hba ▸ ha.le
  · exact (hb b hba).le

theorem transverse {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃ l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      posTangentConeAt Skein.standardBall (γ t) = {w | 0 ≤ l w} ∧ l (deriv γ t) ≠ 0 ∧
        l Homfly.vertical = 0 :=
  (exists_posTangentConeAt_standardBall_iff (h.mem_standardBall ht)).2 (h.exists_face ht)

omit h in
theorem forall_pair {γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsStrand γ) (h' : IsStrand γ')
    (i : Fin 2) : IsStrand (![γ, γ'] i) := by
  fin_cases i
  exacts [h, h']

omit h in
theorem injective_pair {γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsStrand γ) (h' : IsStrand γ')
    (hne : ∀ t, γ t ≠ γ' t) (i j : Fin 2) {s t : ℝ} (hst : ![γ, γ'] i s = ![γ, γ'] j t) :
    i = j ∧ s = t := by
  have h1 : s = t := by
    have := (forall_pair h h' i).add_eq s
    rw [hst, (forall_pair h h' j).add_eq t] at this
    linarith
  refine ⟨?_, h1⟩
  subst h1
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hst (hne s)
  · exact absurd hst.symm (hne s)
  · rfl

end IsStrand

/-- The string along the first axis that passes over or under the other one. -/
theorem isStrand_first {s : ℝ} (hs : |s| ≤ 1) :
    IsStrand fun t => !₂[6 * t - 3, 0, s * Skein.hill (6 * t - 3)] where
  contDiff := by
    rw [contDiff_euclidean]
    intro a
    fin_cases a
    · exact (contDiff_const.mul contDiff_id).sub contDiff_const
    · exact contDiff_const
    · exact contDiff_const.mul
        (Skein.contDiff_hill.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  add_eq t := by simp
  abs_lt t ht a := by
    have h1 : |s * Skein.hill (6 * t - 3)| < 3 := by
      rw [abs_mul, abs_of_nonneg (Skein.hill_nonneg _)]
      nlinarith [Skein.hill_nonneg (6 * t - 3), Skein.hill_le_one (6 * t - 3), abs_nonneg s]
    fin_cases a
    · exact abs_lt.2 ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩
    · simp
    · exact h1
  eventuallyEq t ht := by
    refine ⟨0, by decide, ?_⟩
    have h1 : ∀ᶠ u : ℝ in 𝓝 t, 1 < |6 * u - 3| := by
      refine Continuous.tendsto (by fun_prop) _ |>.eventually (lt_mem_nhds ?_)
      rcases ht with rfl | rfl <;> norm_num
    filter_upwards [h1] with u hu
    ext a
    fin_cases a <;> simp [Skein.hill_of_one_le hu.le]

/-- The string along the second axis that passes over or under the other one. -/
theorem isStrand_second {s : ℝ} (hs : |s| ≤ 1) :
    IsStrand fun t => !₂[0, 6 * t - 3, s * Skein.hill (6 * t - 3)] where
  contDiff := by
    rw [contDiff_euclidean]
    intro a
    fin_cases a
    · exact contDiff_const
    · exact (contDiff_const.mul contDiff_id).sub contDiff_const
    · exact contDiff_const.mul
        (Skein.contDiff_hill.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  add_eq t := by simp
  abs_lt t ht a := by
    have h1 : |s * Skein.hill (6 * t - 3)| < 3 := by
      rw [abs_mul, abs_of_nonneg (Skein.hill_nonneg _)]
      nlinarith [Skein.hill_nonneg (6 * t - 3), Skein.hill_le_one (6 * t - 3), abs_nonneg s]
    fin_cases a
    · simp
    · exact abs_lt.2 ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩
    · exact h1
  eventuallyEq t ht := by
    refine ⟨1, by decide, ?_⟩
    have h1 : ∀ᶠ u : ℝ in 𝓝 t, 1 < |6 * u - 3| := by
      refine Continuous.tendsto (by fun_prop) _ |>.eventually (lt_mem_nhds ?_)
      rcases ht with rfl | rfl <;> norm_num
    filter_upwards [h1] with u hu
    ext a
    fin_cases a <;> simp [Skein.hill_of_one_le hu.le]

/-- The absolute value of a sign. -/
theorem abs_unit_le (s : ℤˣ) : |((s : ℤ) : ℝ)| ≤ 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- The strings of a crossing do not meet. -/
theorem first_ne_second (s : ℤˣ) (t : ℝ) :
    !₂[6 * t - 3, 0, (s : ℤ) * Skein.hill (6 * t - 3)] ≠
      !₂[0, 6 * t - 3, -(s : ℤ) * Skein.hill (6 * t - 3)] := by
  intro ht
  have h0 : 6 * t - 3 = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) ht
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) ht
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [h0, Skein.hill] at h2 <;> linarith

/-- The strings of the smoothing do not meet. -/
theorem smoothingArc_ne (t : ℝ) :
    Homfly.smoothingArc 1 (6 * t - 3) ≠ Homfly.smoothingArc (-1) (6 * t - 3) := by
  intro ht
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) ht
  simp [Homfly.smoothingArc] at h0
  linarith [Skein.smoothAbs_pos (6 * t - 3)]

/-- The strings of the smoothing. -/
theorem isStrand_smoothingArc {s : ℝ} (hs : |s| = 1) :
    IsStrand fun t => Homfly.smoothingArc s (6 * t - 3) where
  contDiff := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => 6 * t - 3 :=
      (contDiff_const.mul contDiff_id).sub contDiff_const
    have h2 : ContDiff ℝ ∞ fun t : ℝ => s * Skein.smoothAbs (6 * t - 3) :=
      contDiff_const.mul (Skein.contDiff_smoothAbs.comp h1)
    rw [contDiff_euclidean]
    intro a
    fin_cases a
    · exact (h1.sub h2).div_const 2
    · exact (h1.add h2).div_const 2
    · exact contDiff_const
  add_eq t := by
    simp [Homfly.smoothingArc]
    ring
  abs_lt t ht a := by
    have h1 : |6 * t - 3| < 3 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : |s * Skein.smoothAbs (6 * t - 3)| < 3 := by
      rw [abs_mul, hs, one_mul, abs_of_pos (Skein.smoothAbs_pos _)]
      by_cases h : 3 / 2 ≤ |6 * t - 3|
      · rwa [Skein.smoothAbs_eq_abs_of_le h]
      · linarith [Skein.smoothAbs_le (6 * t - 3)]
    rw [abs_lt] at h1 h2 ⊢
    fin_cases a <;> simp [Homfly.smoothingArc] <;> constructor <;> linarith
  eventuallyEq t ht := by
    obtain ⟨e, he, h1⟩ : ∃ e : ℝ, |e| = 1 ∧
        ∀ᶠ u : ℝ in 𝓝 t, Skein.smoothAbs (6 * u - 3) = e * (6 * u - 3) := by
      have hc : Continuous fun u : ℝ => 6 * u - 3 := by fun_prop
      rcases ht with rfl | rfl
      · have h : ∀ᶠ u : ℝ in 𝓝 0, 6 * u - 3 < -2 :=
          (hc.tendsto 0).eventually (gt_mem_nhds (by norm_num))
        refine ⟨-1, by simp, h.mono fun u hu => ?_⟩
        rw [Skein.smoothAbs_eq_abs (by nlinarith), abs_of_neg (by linarith), neg_one_mul]
      · have h : ∀ᶠ u : ℝ in 𝓝 1, 2 < 6 * u - 3 :=
          (hc.tendsto 1).eventually (lt_mem_nhds (by norm_num))
        refine ⟨1, by simp, h.mono fun u hu => ?_⟩
        rw [Skein.smoothAbs_eq_abs (by nlinarith), abs_of_pos (by linarith), one_mul]
    have hse : |s * e| = 1 := by rw [abs_mul, hs, he, one_mul]
    rcases (abs_eq zero_le_one).1 hse with h | h
    · refine ⟨1, by decide, h1.mono fun u hu => ?_⟩
      ext a
      fin_cases a <;> simp [Homfly.smoothingArc, hu, ← mul_assoc, h]
    · refine ⟨0, by decide, h1.mono fun u hu => ?_⟩
      ext a
      fin_cases a <;> simp [Homfly.smoothingArc, hu, ← mul_assoc, h]
      ring

end Published2.SkeinPicture
