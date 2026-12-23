/-
When the perturbations of the vertices of a cube and of their pairs act.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.PairSums

/-!
# The times at which perturbations act

The perturbations at a vertex of a cube depend on the times after the pieces before the vertex and
before those after it.  They do not change after one unit of time, and they are zero near the
pieces.

## Main results

* `FurtherProofs.SingularCube.vertexOnset_eq_of_le`,
  `FurtherProofs.SingularCube.pairSum_eq_of_le`: the perturbations do not change after one unit of
  time.
* `FurtherProofs.SingularCube.add_le_of_frequently_ne_zero`: they are zero near the pieces.
-/

open SingularInstanton Finset Filter
open scoped Topology

namespace FurtherProofs.SingularCube

variable {N : ℕ} {v s u : Fin N → Fin 2} {τ : Fin N → ℝ} {a a' b b' t T R : ℝ}
  {d : (Fin N → Fin 2) → (Fin N → Fin 2) → PairTerm N}

private theorem onset_eq_of_le {A : Finset (Fin N)} (h : a = b ∨ 1 ≤ a ∧ 1 ≤ b) :
    onset A τ a = onset A τ b := by
  obtain rfl | ⟨h1, h2⟩ := h
  · rfl
  · rw [onset_eq_one h1, onset_eq_one h2]

/-- **The factors** do not change after one unit of time. -/
theorem vertexOnset_eq_of_le (hs : s ≤ v) (hu : u ≤ s) (h : s < v → a = b ∨ 1 ≤ a ∧ 1 ≤ b)
    (h' : u < s → a' = b' ∨ 1 ≤ a' ∧ 1 ≤ b') :
    vertexOnset T v s u τ a a' = vertexOnset T v s u τ b b' := by
  refine congrArg _ (congrArg₂ (· * ·) ?_ ?_)
  · obtain rfl | hs := hs.eq_or_lt
    · simp [differing, onset_empty]
    · exact onset_eq_of_le (h hs)
  · obtain rfl | hu := hu.eq_or_lt
    · simp [differing, onset_empty]
    · exact onset_eq_of_le (h' hu)

/-- If the pieces in `A` come long before those in `B`, then the last of the former comes long before
the first of the latter. -/
theorem lastTime_add_le {A B : Finset (Fin N)} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ i ∈ A, ∀ j ∈ B, τ i + T ≤ τ j) : lastTime A τ + (T - 1) ≤ -lastTime B (-τ) := by
  obtain ⟨i, hi, h1⟩ := exists_lastTime_le hA τ
  obtain ⟨j, hj, h2⟩ := exists_lastTime_le hB (-τ)
  rw [Pi.neg_apply] at h2
  linarith [h i hi j hj]

section

variable (hd : ∀ s w, u ≤ w → w < s → s ≤ v → (d s w).IsFor R s w) (hs : s ≤ v) (hu : u ≤ s)
include hd hs hu

/-- **The perturbations of pairs** do not change after one unit of time. -/
theorem pairSum_eq_of_le (h : s < v → a = b ∨ 1 ≤ a ∧ 1 ≤ b)
    (h' : u < s → a' = b' ∨ 1 ≤ a' ∧ 1 ≤ b') :
    pairSum d T v s u τ a a' = pairSum d T v s u τ b b' := by
  refine sum_congr rfl fun r hr => congrArg _ ?_
  obtain ⟨hr, hrv⟩ := mem_Icc.1 hr
  by_cases hrs : r < s
  · rw [pairPath_of_lt hrs, pairPath_of_lt hrs]
    obtain rfl | ⟨h1, h2⟩ := h' (hr.trans_lt hrs)
    · rfl
    · have h3 {a : ℝ} (ha : 1 ≤ a) : (d s r).before a = 0 := by_contra fun h3 => by
        linarith [(hd s r hr hrs hs).before_ne_zero h3]
      rw [h3 h1, h3 h2]
  by_cases hsr : s < r
  · rw [pairPath_of_gt hsr, pairPath_of_gt hsr]
    obtain rfl | ⟨h1, h2⟩ := h (hsr.trans_le hrv)
    · rfl
    · have h3 {a : ℝ} (ha : 1 ≤ a) : (d r s).after a = 0 := by_contra fun h3 => by
        linarith [(hd r s hu hsr hrv).after_ne_zero h3]
      rw [h3 h1, h3 h2]
  · rw [pairPath, pairPath, if_neg hrs, if_neg hrs, if_neg hsr, if_neg hsr]

/-- The perturbations act at the vertex `s` only if the pieces before it come long before those
after it, and not near the pieces. -/
private theorem add_le_of_ne_zero (hT : 3 ≤ T) (h : vertexFactor T v s u (τ, t) ≠ 0 ∨
      collarSum T (collarTerm d s) v s u (τ, t) ≠ 0) :
    (∀ i ∈ differing v s, ∀ j ∈ differing s u, τ i + T ≤ τ j) ∧
      (s < v → lastTime (differing v s) τ + 5 / 4 ≤ t) ∧
        (u < s → t + 1 / 4 ≤ -lastTime (differing s u) (-τ)) := by
  rw [vertexFactor_eq_vertexOnset, collarSum_eq_pairSum (by linarith) hs hu] at h
  obtain h | h := h
  · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h2
    refine ⟨fun i hi j hj => (lt_of_cylinderWeight_ne_zero h1 i hi j hj).le, fun hs => ?_,
      fun hu => ?_⟩
    · by_contra! h4
      exact h2 (onset_eq_zero (differing_nonempty hs) (by linarith))
    · by_contra! h4
      exact h3 (onset_eq_zero (differing_nonempty hu) (by linarith))
  · obtain ⟨r, hr, h⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hr, hrv⟩ := mem_Icc.1 hr
    obtain ⟨h1, h2⟩ := smul_ne_zero_iff.1 h
    have h1 := lt_of_cylinderWeight_ne_zero (mul_ne_zero_iff.1 h1).1
    have h3 (hs : s < v) (hu : u < s) := lastTime_add_le (differing_nonempty hs)
      (differing_nonempty hu) fun i hi j hj => (h1 i hi j hj).le
    refine ⟨fun i hi j hj => (h1 i hi j hj).le, ?_⟩
    by_cases hrs : r < s
    · rw [pairPath_of_lt hrs] at h2
      have h4 := (hd s r hr hrs hs).before_ne_zero (smul_ne_zero_iff.1 h2).2
      exact ⟨fun hs => by linarith [h3 hs (hr.trans_lt hrs)], fun _ => by linarith⟩
    · have hsr : s < r := by_contra fun hsr => h2 (by rw [pairPath, if_neg hrs, if_neg hsr])
      rw [pairPath_of_gt hsr] at h2
      have h4 := (hd r s hu hsr hrv).after_ne_zero (smul_ne_zero_iff.1 h2).2
      exact ⟨fun _ => by linarith, fun hu => by linarith [h3 (hsr.trans_le hrv) hu]⟩

/-- **The perturbations act** at the vertex `s` only if the pieces before it come long before those
after it, and not near the pieces. -/
theorem add_le_of_frequently_ne_zero (hT : 3 ≤ T) (h : ∃ᶠ z in 𝓝 (τ, t),
      vertexFactor T v s u z ≠ 0 ∨ collarSum T (collarTerm d s) v s u z ≠ 0) :
    (∀ i ∈ differing v s, ∀ j ∈ differing s u, τ i + T ≤ τ j) ∧
      (s < v → lastTime (differing v s) τ + 5 / 4 ≤ t) ∧
        (u < s → t + 1 / 4 ≤ -lastTime (differing s u) (-τ)) := by
  have h1 := h.mono fun z hz => add_le_of_ne_zero hd hs hu hT hz
  have key {φ ψ : (Fin N → ℝ) × ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
      (h : ∃ᶠ z in 𝓝 (τ, t), φ z ≤ ψ z) : φ (τ, t) ≤ ψ (τ, t) :=
    (isClosed_le hφ hψ).mem_of_frequently_of_tendsto h tendsto_id
  have h2 (A : Finset (Fin N)) := (contDiff_lastTime (A := A)).continuous
  exact ⟨fun i hi j hj => key (φ := fun z => z.1 i + T) (ψ := fun z => z.1 j) (by fun_prop)
      (by fun_prop) (h1.mono fun z hz => hz.1 i hi j hj),
    fun hs => key (φ := fun z => lastTime _ z.1 + 5 / 4) (((h2 _).comp continuous_fst).add_const _)
      continuous_snd (h1.mono fun z hz => hz.2.1 hs),
    fun hu => key (continuous_snd.add_const _) (ψ := fun z => -lastTime _ (-z.1))
      ((h2 _).comp continuous_fst.neg).neg (h1.mono fun z hz => hz.2.2 hu)⟩

end

end FurtherProofs.SingularCube
