/-
From one variable equal to one to all of them.
-/
import Canon.Lemmas.Grid.UnitQuotient

/-!
# All variables equal to one

For a diagram of a knot the least level of a class and the least level of all classes of the
complex with all variables equal to one are those of the complex with `U_m = 1`, shifted by the
smaller, respectively the larger, of `0` and `(n - 1) (1 - t) / 2`.

## Main results

* `Grid.Diagram.hasClassBelowLevel_univ_iff`: the least level of a class.
* `Grid.Diagram.spannedBelowLevel_univ_iff`: the least level of all classes.
-/

open Finset Homology

namespace Grid.Diagram

variable {n : ℕ} (G : Diagram n) {t : ℝ}

/-- Classes may be raised. -/
theorem hasClassBelowLevel_mono {Z : Finset (Fin n)} {s s' : ℝ} (h : s ≤ s')
    (hs : HasClassBelowLevel (G.unitDiff Z) (G.weightLevel t Z) s) :
    HasClassBelowLevel (G.unitDiff Z) (G.weightLevel t Z) s' :=
  hs.imp fun _ hz => ⟨G.weightLevel_mono t Z h hz.1, hz.2⟩

variable (ht : t ∈ Set.Icc (0 : ℝ) 2)
  (hdd : G.differential (ZMod 2) (fun _ => 1) ∘ₗ G.differential (ZMod 2) (fun _ => 1) = 0)
  (hG : ∀ i j, G.comp i = G.comp j)

include ht hdd hG

/-- The four comparisons, any number of variables more. -/
theorem unit_comparisons (m : Fin n) (S : Finset (Fin n)) (hS : m ∉ S) :
    (∀ s, HasClassBelowLevel (G.unitDiff (insert m S)) (G.weightLevel t (insert m S)) s →
      HasClassBelowLevel (G.unitDiff {m}) (G.weightLevel t {m})
        (s - min 0 (S.card * ((1 - t) / 2)))) ∧
    (∀ s, HasClassBelowLevel (G.unitDiff {m}) (G.weightLevel t {m}) s →
      HasClassBelowLevel (G.unitDiff (insert m S)) (G.weightLevel t (insert m S))
        (s + min 0 (S.card * ((1 - t) / 2)))) ∧
    (∀ s, SpannedBelowLevel (G.unitDiff (insert m S)) (G.weightLevel t (insert m S)) s →
      SpannedBelowLevel (G.unitDiff {m}) (G.weightLevel t {m})
        (s - max 0 (S.card * ((1 - t) / 2)))) ∧
    ∀ s, SpannedBelowLevel (G.unitDiff {m}) (G.weightLevel t {m}) s →
      SpannedBelowLevel (G.unitDiff (insert m S)) (G.weightLevel t (insert m S))
        (s + max 0 (S.card * ((1 - t) / 2))) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, min_self, max_self,
      sub_zero, add_zero]
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  | insert j S hj ih =>
    rw [Finset.mem_insert, not_or] at hS
    obtain ⟨i1, i2, i3, i4⟩ := ih hS.2
    obtain ⟨f, H, p, σ, h⟩ := G.exists_isLevelCokernel (Z := insert m S) ht
      (Finset.mem_insert_self m S) (by simp [hj, Ne.symm hS.1]) (hG m j) hdd
    rw [Finset.insert_comm m j S, Finset.card_insert_of_notMem hj, Nat.cast_succ]
    have hk : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    rcases le_total 0 ((1 - t) / 2) with hδ | hδ
    · have e0 : min (0 : ℝ) (S.card * ((1 - t) / 2)) = 0 := min_eq_left (mul_nonneg hk hδ)
      have e0' : min (0 : ℝ) (((S.card : ℝ) + 1) * ((1 - t) / 2)) = 0 :=
        min_eq_left (mul_nonneg (by linarith) hδ)
      have e1 : max (0 : ℝ) (S.card * ((1 - t) / 2)) = S.card * ((1 - t) / 2) :=
        max_eq_right (mul_nonneg hk hδ)
      have e1' : max (0 : ℝ) (((S.card : ℝ) + 1) * ((1 - t) / 2)) =
          ((S.card : ℝ) + 1) * ((1 - t) / 2) := max_eq_right (mul_nonneg (by linarith) hδ)
      rw [e0] at i1 i2
      rw [e1] at i3 i4
      rw [e0', e1']
      refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
      · rcases h.hasClassBelowLevel_or hs with h1 | h1
        · exact i1 s h1
        · exact G.hasClassBelowLevel_mono (by linarith) (i1 _ h1)
      · exact (h.hasClassBelowLevel_and (i2 s hs)).1
      · convert i3 _ (h.spannedBelowLevel_and hs).2 using 1
        ring
      · convert h.spannedBelowLevel_max (i4 s hs) using 1
        rw [max_eq_right (by linarith)]
        ring
    · have e0 : min (0 : ℝ) (S.card * ((1 - t) / 2)) = S.card * ((1 - t) / 2) :=
        min_eq_right (mul_nonpos_of_nonneg_of_nonpos hk hδ)
      have e0' : min (0 : ℝ) (((S.card : ℝ) + 1) * ((1 - t) / 2)) =
          ((S.card : ℝ) + 1) * ((1 - t) / 2) :=
        min_eq_right (mul_nonpos_of_nonneg_of_nonpos (by linarith) hδ)
      have e1 : max (0 : ℝ) (S.card * ((1 - t) / 2)) = 0 :=
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos hk hδ)
      have e1' : max (0 : ℝ) (((S.card : ℝ) + 1) * ((1 - t) / 2)) = 0 :=
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith) hδ)
      rw [e0] at i1 i2
      rw [e1] at i3 i4
      rw [e0', e1']
      refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
      · rcases h.hasClassBelowLevel_or hs with h1 | h1
        · exact G.hasClassBelowLevel_mono (by linarith) (i1 _ h1)
        · convert i1 _ h1 using 1
          ring
      · convert (h.hasClassBelowLevel_and (i2 s hs)).2 using 1
        ring
      · exact i3 _ (h.spannedBelowLevel_and hs).1
      · convert h.spannedBelowLevel_max (i4 s hs) using 1
        rw [max_eq_left (by linarith)]

/-- **The least level of a class with all variables equal to one.** -/
theorem hasClassBelowLevel_univ_iff (m : Fin n) (s : ℝ) :
    HasClassBelowLevel (G.unitDiff univ) (G.weightLevel t univ) s ↔
      HasClassBelowLevel (G.unitDiff {m}) (G.weightLevel t {m})
        (s - min 0 (((n : ℝ) - 1) * ((1 - t) / 2))) := by
  obtain ⟨h1, h2, -, -⟩ :=
    G.unit_comparisons ht hdd hG m (univ.erase m) (Finset.notMem_erase m univ)
  have hc : (((univ.erase m).card : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.2 fun h => (Fin.cast h m).elim0), Nat.cast_one]
  rw [Finset.insert_erase (Finset.mem_univ m), hc] at h1 h2
  exact ⟨h1 s, fun h => by simpa using h2 _ h⟩

/-- **The least level of all classes with all variables equal to one.** -/
theorem spannedBelowLevel_univ_iff (m : Fin n) (s : ℝ) :
    SpannedBelowLevel (G.unitDiff univ) (G.weightLevel t univ) s ↔
      SpannedBelowLevel (G.unitDiff {m}) (G.weightLevel t {m})
        (s - max 0 (((n : ℝ) - 1) * ((1 - t) / 2))) := by
  obtain ⟨-, -, h3, h4⟩ :=
    G.unit_comparisons ht hdd hG m (univ.erase m) (Finset.notMem_erase m univ)
  have hc : (((univ.erase m).card : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.2 fun h => (Fin.cast h m).elim0), Nat.cast_one]
  rw [Finset.insert_erase (Finset.mem_univ m), hc] at h3 h4
  exact ⟨h3 s, fun h => by simpa using h4 _ h⟩

end Grid.Diagram
