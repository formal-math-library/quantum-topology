import Canon.Lemmas.Greene.Tight.Shapes
import Canon.Lemmas.Links3.Changemaker.RunVector

/-!
# Expansions beyond a tight vector

The proofs record the vectors of a standard basis other than a tight one `v_t` by the function `low`
with `v_j = -e_j + e_{j-1} + ⋯ + e_{low j}`. Their steps beyond the tight vector are the official
expansions and, if `t = 1`, one further step, from which the second family of bases with a tight
vector arises.

## Main results

* `Published3.Links.TightExpansion.isTightExpansion_iff`: the steps beyond a tight vector.
-/

open Finset Matrix Greene

namespace Published3.Links.TightExpansion

open Changemaker

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {t : Fin (n + 1)}

private theorem four_le_norm (ht : IsTight σ t) (h0 : 0 < t) :
    4 ≤ standardVector σ t ⬝ᵥ standardVector σ t := by
  have h1 : standardVector σ t 0 = 2 := by
    rw [standardVector, if_pos ht]
    simp [Finset.sum_apply, Pi.single_apply, h0.ne]
  calc (4 : ℤ) = standardVector σ t 0 * standardVector σ t 0 := by rw [h1]; rfl
    _ ≤ _ := Finset.single_le_sum (f := fun i => standardVector σ t i * standardVector σ t i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ _)

/-- **The steps beyond a tight vector.** In a standard basis with a tight vector `v_t`, in which the
vectors below `t` have norm `2` and those above `t` are given by `low`, the vector `v_j` with
`t < j` is a step of the proofs exactly when it is an official expansion of the vectors before it,
or when `t = 1`, it is `-e_j + e_{j-1} + ⋯ + e_1` and all vectors between `v_1` and `v_j` have norm
`2`. -/
theorem isTightExpansion_iff (ht : IsTight σ t) (h0 : 0 < t) (hs : JustRight.SmallBelow low t)
    (hlow : ∀ j, j ≠ 0 → j ≠ t →
      ∃ k < j, (k : ℕ) = low j ∧ standardVector σ j = runVector k j)
    {j : Fin (n + 1)} (hj : t < j) :
    Tight.IsTightExpansion low t j ↔ IsExpansionAt σ j ∨
      ((t : ℕ) = 1 ∧ standardVector σ j = runVector t j ∧
        ∀ i, t < i → i < j → standardVector σ i ⬝ᵥ standardVector σ i = 2) := by
  have h0' : 0 < (t : ℕ) := h0
  have hj' : (t : ℕ) < j := hj
  have ht4 := four_le_norm ht h0
  -- the norms of the other vectors
  have hnorm : ∀ i : Fin (n + 1), i ≠ 0 → i ≠ t → low i < i ∧
      standardVector σ i ⬝ᵥ standardVector σ i = (i : ℤ) - low i + 1 := fun i hi hit => by
    obtain ⟨k, hk, hkl, e⟩ := hlow i hi hit
    rw [e, runVector_dotProduct_self hk, ← hkl]
    exact ⟨hk, rfl⟩
  obtain ⟨k, hk, hkl, e⟩ := hlow j (h0.trans hj).ne' hj.ne'
  have hk' : (k : ℕ) < j := hk
  have hexp : IsExpansionAt σ j ↔
      (∀ i < j, (k : ℕ) + 1 < i → standardVector σ i ⬝ᵥ standardVector σ i = 2) ∧
        (k ≠ 0 → ∀ i < j, (i : ℕ) = k + 1 → 3 ≤ standardVector σ i ⬝ᵥ standardVector σ i) :=
    ⟨fun ⟨k', hk', e', h⟩ => by rwa [(runVector_inj hk hk').1 (e.symm.trans e')],
      fun h => ⟨k, hk, e, h⟩⟩
  have hne : ∀ i : Fin (n + 1), 0 < (i : ℕ) → i ≠ 0 := fun i hi h => by simp [h] at hi
  constructor
  · rintro (h | ⟨hb, h, hr⟩ | ⟨h1, hb, hl, hr⟩)
    · refine .inl (hexp.2 ⟨fun i hi hki => ?_, fun _ i hi hik => ?_⟩) <;>
      · have : (i : ℕ) < j := hi
        omega
    · refine .inl (hexp.2 ⟨fun i hi hki => ?_, fun _ i hi hik => ?_⟩)
      · have hit : i ≠ t := by
          rintro rfl
          rcases h with h | h
          · omega
          · have := hs (low j + 1) (by omega) (by omega)
            simp only [JustRight.Big] at h
            omega
        have := (hnorm i (hne i (by omega)) hit).2
        have := hr i (by omega) hi
        omega
      · by_cases hit : i = t
        · rw [hit]
          omega
        · have := (hnorm i (hne i (by omega)) hit).2
          have h' := h.resolve_left fun h => hit (Fin.ext (by omega))
          rw [← hkl, ← hik] at h'
          simp only [JustRight.Big] at h'
          omega
    · refine .inr ⟨h1, ?_, fun i hti hij => ?_⟩
      · rwa [show t = k from Fin.ext (by omega)]
      · have hti' : (t : ℕ) < i := hti
        have := (hnorm i (hne i (by omega)) hti.ne').2
        have := hr i (by omega) hij
        omega
  · rintro (h | ⟨h1, e', hr⟩)
    · obtain ⟨ha, hb⟩ := hexp.1 h
      by_cases hj1 : low j + 1 = j
      · exact .inl hj1
      refine .inr (.inl ⟨by simp only [JustRight.Big]; omega, ?_, fun i hi hij => ?_⟩)
      · by_cases hkt : low j + 1 = t
        · exact .inl hkt
        refine .inr ?_
        have hi : low j + 1 < n + 1 := by omega
        have hit : (⟨low j + 1, hi⟩ : Fin (n + 1)) ≠ t := fun h => hkt (congrArg Fin.val h)
        have h2 := (hnorm _ (hne ⟨low j + 1, hi⟩ (Nat.succ_pos _)) hit).2
        have hk0 : k ≠ 0 := by
          rintro rfl
          have := ha t hj (by simp only [Fin.val_zero] at hkl ⊢; omega)
          omega
        have h3 := hb hk0 ⟨low j + 1, hi⟩ (Fin.lt_def.2 (by simp only; omega)) (by simp only; omega)
        simp only [JustRight.Big]
        simp only at h2
        omega
      · have hi' : i < n + 1 := by omega
        have h2 := ha ⟨i, hi'⟩ (Fin.lt_def.2 hij) (by simp only; omega)
        have hit : (⟨i, hi'⟩ : Fin (n + 1)) ≠ t := fun h => by rw [h] at h2; omega
        have h3 := (hnorm ⟨i, hi'⟩ (hne _ (by simp only; omega)) hit).2
        simp only at h3
        omega
    · have hkt := congrArg Fin.val ((runVector_inj hk hj).1 (e.symm.trans e'))
      by_cases hj1 : low j + 1 = j
      · exact .inl hj1
      refine .inr (.inr ⟨h1, by simp only [JustRight.Big]; omega, by omega, fun i hi hij => ?_⟩)
      have hi' : i < n + 1 := by omega
      have hti : t < ⟨i, hi'⟩ := Fin.lt_def.2 (by simp only; omega)
      have h2 := hr ⟨i, hi'⟩ hti (Fin.lt_def.2 hij)
      have h3 := (hnorm ⟨i, hi'⟩ (hne _ (by simp only; omega)) hti.ne').2
      simp only at h3
      omega

end Published3.Links.TightExpansion
