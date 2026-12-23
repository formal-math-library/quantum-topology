/-
Degrees for the cylinders that are no letters.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EndDiscs

/-!
# Degrees of the other cylinders

When only some cylinders are letters, with degrees, only the discs between these are known to be
regular.  The other cylinders can be given degrees such that each disc with one of them at a finite
puncture has a top of larger degree than its other ends together: they are very negative and grow
with the action.

## Main result

* `KnotContact.Compactness.IsSetting.exists_degree`.
-/

open Set

namespace KnotContact.Compactness

/-- There is a bound for the numbers of ends with positive actions that have the action `A` together
at most. -/
theorem exists_card_le_of_action {ι : Type*} [Finite ι] (action : ι → ℝ) (A : ℝ) :
    ∃ M : ℕ, ∀ (m : ℕ) (e : Fin m → ι), (∀ i, 0 < action (e i)) →
      ∑ i, action (e i) ≤ A → m ≤ M := by
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ i, 0 < action i → δ ≤ action i := by
    obtain h | h := {i | 0 < action i}.eq_empty_or_nonempty
    · exact ⟨1, one_pos, fun i hi => (h.subset hi).elim⟩
    · obtain ⟨i, hi, h⟩ := exists_min_image _ action (toFinite {i | 0 < action i}) h
      exact ⟨action i, hi, h⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (A / δ)
  refine ⟨M, fun m e he h => ?_⟩
  have h1 : m * δ ≤ A := by
    have h2 := Finset.card_nsmul_le_sum Finset.univ (fun i => action (e i)) δ
      fun i _ => hδ' _ (he i)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    exact h2.trans h
  exact_mod_cast ((le_div_iff₀ hδ).2 h1).trans hM

/-- Degrees off the set `P` such that the degree of `c` is larger than those of the `e i` together
when the actions are and some `e i` is not in `P`. -/
theorem exists_degree_of_action {ι : Type*} [Finite ι] (action : ι → ℝ) (P : Set ι) (deg : ι → ℤ) :
    ∃ deg' : ι → ℤ, EqOn deg' deg P ∧ ∀ (m : ℕ) (c : ι) (e : Fin m → ι), (∀ i, 0 < action (e i)) →
      ∑ i, action (e i) ≤ action c → (m = 1 → ∑ i, action (e i) < action c) → (∃ i, e i ∉ P) →
        ∑ i, deg' (e i) < deg' c := by
  classical
  have := Fintype.ofFinite ι
  -- bounds for the degrees and for the number of ends
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ i, |deg i| ≤ D := by
    obtain ⟨D, hD⟩ := (finite_range fun i => (deg i).natAbs).bddAbove
    exact ⟨D, fun i => by rw [Int.abs_eq_natAbs]; exact_mod_cast hD (mem_range_self i)⟩
  obtain ⟨A, hA⟩ := (finite_range action).bddAbove
  obtain ⟨M, hM⟩ := exists_card_le_of_action action A
  let r (i : ι) : ℕ := (Finset.univ.filter fun j => action j < action i).card
  have hr (i : ι) : r i ≤ Fintype.card ι := Finset.card_le_univ _
  have hr' {i j : ι} (h : action i < action j) : r i + 1 ≤ r j :=
    Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun k hk => by
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.trans h⟩) |>.2 ⟨i, by simpa using h, by simp⟩)
  let B : ℤ := M * D + 1
  let N : ℤ := B * Fintype.card ι + M * D + D + 1
  refine ⟨fun i => if i ∈ P then deg i else B * r i - N, fun i hi => if_pos hi,
    fun m c e he hsum hone ⟨i₀, hi₀⟩ => ?_⟩
  have hMD : (0 : ℤ) ≤ M * D := by positivity
  have hB (i : ι) : B * r i ≤ B * Fintype.card ι :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hr i) (by positivity)
  have h1 : ∑ i ∈ Finset.univ.erase i₀, (if e i ∈ P then deg (e i) else B * r (e i) - N) ≤
      M * D := by
    have h2 := Finset.sum_le_card_nsmul (Finset.univ.erase i₀)
      (fun i => if e i ∈ P then deg (e i) else B * r (e i) - N) (D : ℤ) fun i _ => by
        split_ifs
        · exact (le_abs_self _).trans (hD _)
        · linarith [hB (e i)]
    refine h2.trans ?_
    rw [nsmul_eq_mul]
    have h3 : (Finset.univ.erase i₀).card ≤ M :=
      (Finset.card_le_univ _).trans ((Fintype.card_fin m).trans_le
        (hM m e he (hsum.trans (hA (mem_range_self c)))))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (by positivity)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  beta_reduce
  rw [if_neg hi₀]
  split_ifs with hc
  · linarith [neg_abs_le (deg c), hD c, hB (e i₀)]
  · -- the end has less action than the top
    have h2 : action (e i₀) < action c := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum hone
      obtain h | h := (Finset.univ.erase i₀).eq_empty_or_nonempty
      · have h3 : m = 1 := by
          have h4 := Finset.card_erase_add_one (Finset.mem_univ i₀)
          rwa [h, Finset.card_empty, zero_add, Finset.card_univ, Fintype.card_fin, eq_comm] at h4
        simpa [h] using hone h3
      · linarith [Finset.sum_pos (fun i _ => he i) h]
    have h3 : B * (r (e i₀) + 1) ≤ B * r c :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hr' h2) (by positivity)
    linarith

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}

/-- **Degrees of the other cylinders.**  The degrees on the set `P` extend to all cylinders, such
that each disc with positive ends that is no cylinder and has a finite puncture at a cylinder off
`P` has a top of larger degree than its other ends together. -/
theorem IsSetting.exists_degree (h : IsSetting 𝒯 L R V) (P : Set ι) (deg : ι → ℤ) :
    ∃ deg' : ι → ℤ, EqOn deg' deg P ∧ ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (c : ι) (e : Fin m → ι)
      (w : ℂ → Phase), IsEndDisc T L R V b c e w → (∀ i, 0 < V.action (e i)) →
        (m = 1 → ∑ i, V.action (e i) < V.action c) → (∃ i, e i ∉ P) →
          ∑ i, deg' (e i) < deg' c := by
  have := h.finite
  obtain ⟨deg', h1, h2⟩ := exists_degree_of_action V.action P deg
  refine ⟨deg', h1, fun T hT m b c e w ⟨hb, Z, e', hZ, he', hw⟩ he => h2 m c e he ?_⟩
  rw [sum_eq_sum_of_range_eq hb hZ he']
  exact hw.sum_action_le h hT

end KnotContact.Compactness
