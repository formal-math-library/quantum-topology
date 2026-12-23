/-
A closed curve from two closed curves and two arcs that join them crosswise.
-/
import Canon.Lemmas.Diagram.CornerChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# The merged closed curve

Two smooth closed curves `A`, `B` and two smooth arcs `wo`, `wu` are given.  The arc `wo` leaves
along `A` and arrives along `B`, and the arc `wu` leaves along `B` and arrives along `A`.  Then
the four pieces fit into one smooth closed curve, which runs along `wo`, then once around `B`,
then along `wu`, then once around `A`.

## Main result

* `Knot.exists_contDiff_periodic_merged`: the merged curve, with its four parameter windows.
-/

open scoped ContDiff

open Set AffineMap

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The merged closed curve.**  Let `A`, `B` be smooth curves of periods `PA`, `PB > 6`, and
`wo`, `wu` smooth curves with `wo = A` and `wu = B` on `[-3, -3/2]`, and `wo = B` and `wu = A`
on `[3/2, 3]`.  Then there is a smooth curve `G` of period `PA + PB` which is `wo` on `[-3, 3]`,
is `B` on `[3/2, PB - 3/2]`, is `wu`, shifted by `PB`, on `[PB - 3, PB + 3]`, and is `A`,
shifted by `PB`, on `[PB + 3/2, PB + PA - 3/2]`. -/
theorem exists_contDiff_periodic_merged {A B wo wu : ℝ → E} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hwo : ContDiff ℝ ∞ wo) (hwu : ContDiff ℝ ∞ wu) {PA PB : ℝ}
    (hPA : 6 < PA) (hPB : 6 < PB) (hperA : Function.Periodic A PA)
    (hperB : Function.Periodic B PB)
    (hoA : ∀ t ∈ Icc (-3 : ℝ) (-(3 / 2)), wo t = A t)
    (hoB : ∀ t ∈ Icc (3 / 2 : ℝ) 3, wo t = B t)
    (huB : ∀ t ∈ Icc (-3 : ℝ) (-(3 / 2)), wu t = B t)
    (huA : ∀ t ∈ Icc (3 / 2 : ℝ) 3, wu t = A t) :
    ∃ G : ℝ → E, ContDiff ℝ ∞ G ∧ Function.Periodic G (PA + PB) ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, G t = wo t) ∧
      (∀ t ∈ Icc (3 / 2 : ℝ) (PB - 3 / 2), G t = B t) ∧
      (∀ t ∈ Icc (PB - 3) (PB + 3), G t = wu (t - PB)) ∧
      ∀ t ∈ Icc (PB + 3 / 2) (PB + PA - 3 / 2), G t = A (t - PB) := by
  -- three switches
  set σ₁ : ℝ → ℝ := fun t => Real.smoothTransition (t - 7 / 4) with hσ₁
  set σ₂ : ℝ → ℝ := fun t => Real.smoothTransition (t - (PB - 11 / 4)) with hσ₂
  set σ₃ : ℝ → ℝ := fun t => Real.smoothTransition (t - (PB + 7 / 4)) with hσ₃
  have h1z : ∀ t, t ≤ 7 / 4 → σ₁ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1o : ∀ t, 11 / 4 ≤ t → σ₁ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have h2z : ∀ t, t ≤ PB - 11 / 4 → σ₂ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2o : ∀ t, PB - 7 / 4 ≤ t → σ₂ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have h3z : ∀ t, t ≤ PB + 7 / 4 → σ₃ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h3o : ∀ t, PB + 11 / 4 ≤ t → σ₃ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hσ₁s : ContDiff ℝ ∞ σ₁ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hσ₂s : ContDiff ℝ ∞ σ₂ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hσ₃s : ContDiff ℝ ∞ σ₃ := Real.smoothTransition.contDiff.comp (by fun_prop)
  -- the unrolled curve
  set F₀ : ℝ → E := fun t => lineMap (wo t) (lineMap (B t)
    (lineMap (wu (t - PB)) (A (t - PB)) (σ₃ t)) (σ₂ t)) (σ₁ t) with hF₀
  have hsub : ContDiff ℝ ∞ fun t : ℝ => t - PB := by fun_prop
  have hF₀s : ContDiff ℝ ∞ F₀ := by
    have hwu' : ContDiff ℝ ∞ fun t : ℝ => wu (t - PB) := hwu.comp hsub
    have hA' : ContDiff ℝ ∞ fun t : ℝ => A (t - PB) := hA.comp hsub
    simp only [hF₀, lineMap_apply_module']
    have h3 : ContDiff ℝ ∞ fun t : ℝ => σ₃ t • (A (t - PB) - wu (t - PB)) + wu (t - PB) :=
      (hσ₃s.smul (hA'.sub hwu')).add hwu'
    have h2 := (hσ₂s.smul (h3.sub hB)).add hB
    exact (hσ₁s.smul (h2.sub hwo)).add hwo
  have hBsub : ∀ t, B (t - PB) = B t := fun t => hperB.sub_eq t
  -- the four windows of the unrolled curve
  have e1 : ∀ t, t ≤ 3 → F₀ t = wo t := by
    intro t ht
    rcases le_total t (7 / 4) with h | h
    · simp only [hF₀]
      rw [h1z t h, lineMap_apply_zero]
    · simp only [hF₀]
      rw [h2z t (by linarith), lineMap_apply_zero, ← hoB t ⟨by linarith, ht⟩, lineMap_same_apply]
  have e2 : ∀ t, 3 / 2 ≤ t → t ≤ PB - 3 / 2 → F₀ t = B t := by
    intro t h1 h2
    rcases le_total t 3 with h | h
    · rw [e1 t h, hoB t ⟨h1, h⟩]
    · simp only [hF₀]
      rw [h1o t (by linarith), lineMap_apply_one, h3z t (by linarith), lineMap_apply_zero]
      rcases le_total t (PB - 11 / 4) with h' | h'
      · rw [h2z t h', lineMap_apply_zero]
      · rw [huB (t - PB) ⟨by linarith, by linarith⟩, hBsub, lineMap_same_apply]
  have e3 : ∀ t, PB - 3 ≤ t → t ≤ PB + 3 → F₀ t = wu (t - PB) := by
    intro t h1 h2
    rcases le_total t (PB - 3 / 2) with h | h
    · rw [e2 t (by linarith) h, huB (t - PB) ⟨by linarith, by linarith⟩, hBsub]
    · simp only [hF₀]
      rw [h1o t (by linarith), lineMap_apply_one, h2o t (by linarith), lineMap_apply_one]
      rcases le_total t (PB + 7 / 4) with h' | h'
      · rw [h3z t h', lineMap_apply_zero]
      · rw [huA (t - PB) ⟨by linarith, by linarith⟩, lineMap_same_apply]
  have e4 : ∀ t, PB + 3 / 2 ≤ t → F₀ t = A (t - PB) := by
    intro t h1
    rcases le_total t (PB + 3) with h | h
    · rw [e3 t (by linarith) h, huA (t - PB) ⟨by linarith, by linarith⟩]
    · simp only [hF₀]
      rw [h1o t (by linarith), lineMap_apply_one, h2o t (by linarith), lineMap_apply_one,
        h3o t (by linarith), lineMap_apply_one]
  -- the periodic curve
  have hper : ∀ t, |t| ≤ 3 / 4 → F₀ (t + (PA + PB) - 9 / 4) = F₀ (t - 9 / 4) := by
    intro t ht
    have h := abs_le.1 ht
    rw [e4 _ (by linarith), e1 _ (by linarith), hoA _ ⟨by linarith, by linarith⟩]
    have e : t + (PA + PB) - 9 / 4 - PB = t - 9 / 4 + PA := by ring
    rw [e, hperA]
  obtain ⟨C, hC, hCper, hCeq⟩ := Function.exists_contDiff_periodic_eqOn
    (F := fun t => F₀ (t - 9 / 4)) (hF₀s.comp (by fun_prop)) (T := PA + PB) (η := 3 / 4)
    (by norm_num) (by linarith) hper
  have hG : ∀ t, -3 ≤ t → t ≤ PA + PB - 3 / 2 → C (t + 9 / 4) = F₀ t := by
    intro t h1 h2
    rw [hCeq (t + 9 / 4) ⟨by linarith, by linarith⟩]
    simp
  refine ⟨fun t => C (t + 9 / 4), hC.comp (by fun_prop), fun t => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · show C (t + (PA + PB) + 9 / 4) = C (t + 9 / 4)
    have e : t + (PA + PB) + 9 / 4 = t + 9 / 4 + (PA + PB) := by ring
    rw [e, hCper]
  · show C (t + 9 / 4) = _
    rw [hG t ht.1 (by linarith [ht.2]), e1 t ht.2]
  · show C (t + 9 / 4) = _
    rw [hG t (by linarith [ht.1]) (by linarith [ht.2]), e2 t ht.1 ht.2]
  · show C (t + 9 / 4) = _
    rw [hG t (by linarith [ht.1]) (by linarith [ht.2]), e3 t ht.1 ht.2]
  · show C (t + 9 / 4) = _
    rw [hG t (by linarith [ht.1]) (by linarith [ht.2]), e4 t ht.1]

end Knot
