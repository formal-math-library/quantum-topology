import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Coset sums in a sequence with the Hecke relations

Let `u 0, u 1, …` satisfy the Hecke relations with parameter `q` in a complex algebra. If `Y` is
multiplied by `-1` by `u 1, …, u (m - 1)`, then the alternating sum of the descending words
`u (p - 1) ⋯ u 0` times `Y` is multiplied by `-1` by `u 0, …, u (m - 1)`: one step of the
construction of an antisymmetriser.

## Main results

* `HeckeAlgebraB.SignStep.mul_cosetSum`: the step.
* `HeckeAlgebraB.SignStep.mem_of_interval`: the algebra of an interval of indices as the span of
  the words with at most one occurrence of the smallest index.
-/

namespace HeckeAlgebraB

namespace SignStep

open Finset

variable {A : Type*} [Ring A] [Algebra ℂ A] {q : ℂ}

/-- The descending word `v (p - 1) ⋯ v 0`. -/
def downWord (v : ℕ → A) : ℕ → A
  | 0 => 1
  | p + 1 => v p * downWord v p

/-- The alternating sum of the descending words up to length `m`, times `Y`. -/
noncomputable def cosetSum (q : ℂ) (v : ℕ → A) (m : ℕ) (Y : A) : A :=
  ∑ p ∈ range (m + 1), (-q⁻¹) ^ p • (downWord v p * Y)

/-- A descending word lies in the algebra of its letters. -/
theorem downWord_mem {v : ℕ → A} {S : Subalgebra ℂ A} :
    ∀ {p : ℕ}, (∀ i, i < p → v i ∈ S) → downWord v p ∈ S
  | 0, _ => one_mem S
  | p + 1, h => mul_mem (h p (Nat.lt_succ_self p)) (downWord_mem fun i hi => h i (by omega))

/-- The coset sum lies in the algebra of its letters. -/
theorem cosetSum_mem {v : ℕ → A} {S : Subalgebra ℂ A} {m : ℕ} {Y : A}
    (h : ∀ i, i < m → v i ∈ S) (hY : Y ∈ S) : cosetSum q v m Y ∈ S :=
  Subalgebra.sum_mem _ fun p hp => Subalgebra.smul_mem _
    (mul_mem (downWord_mem fun i hi => h i (by rw [mem_range] at hp; omega)) hY) _

variable {v : ℕ → A} {m : ℕ}

omit [Algebra ℂ A] in
/-- A letter commutes with a descending word of letters at distance at least two below it. -/
theorem commute_downWord (hc : ∀ i j, i + 2 ≤ j → j < m → v i * v j = v j * v i) {j : ℕ}
    (hj : j < m) : ∀ {p : ℕ}, p < j → Commute (v j) (downWord v p)
  | 0, _ => Commute.one_right _
  | p + 1, hp => Commute.mul_right (Commute.symm (hc p j (by omega) hj))
      (commute_downWord hc hj (by omega))

omit [Algebra ℂ A] in
/-- A letter below the top of a descending word passes it with the index raised by one. -/
theorem mul_downWord (hb : ∀ i, i + 1 < m → v i * v (i + 1) * v i = v (i + 1) * v i * v (i + 1))
    (hc : ∀ i j, i + 2 ≤ j → j < m → v i * v j = v j * v i) {i : ℕ} :
    ∀ {p : ℕ}, i + 1 < p → p ≤ m → v i * downWord v p = downWord v p * v (i + 1)
  | p + 1, hp, hpm => by
    rcases Nat.lt_or_ge (i + 1) p with h | h
    · rw [downWord, ← mul_assoc, hc i p (by omega) (by omega), mul_assoc,
        mul_downWord hb hc h (by omega), ← mul_assoc]
    · obtain rfl : p = i + 1 := by omega
      rw [downWord, downWord]
      have e := commute_downWord hc (j := i + 1) (by omega) (p := i) (by omega)
      calc v i * (v (i + 1) * (v i * downWord v i))
          = v i * v (i + 1) * v i * downWord v i := by simp only [mul_assoc]
        _ = v (i + 1) * v i * v (i + 1) * downWord v i := by rw [hb i (by omega)]
        _ = v (i + 1) * (v i * downWord v i) * v (i + 1) := by
            simp only [mul_assoc, e.eq]

/-- **The step.** The coset sum is multiplied by `-1` by all the letters when `Y` is by those of
positive index. -/
theorem mul_cosetSum (hq0 : q ≠ 0) (hq : ∀ i, i < m → v i * v i = (q - 1) • v i + q • 1)
    (hb : ∀ i, i + 1 < m → v i * v (i + 1) * v i = v (i + 1) * v i * v (i + 1))
    (hc : ∀ i j, i + 2 ≤ j → j < m → v i * v j = v j * v i) {Y : A}
    (hY : ∀ j, 1 ≤ j → j < m → v j * Y = -Y) {i : ℕ} (hi : i < m) :
    v i * cosetSum q v m Y = -cosetSum q v m Y := by
  rw [cosetSum, mul_sum, ← sum_neg_distrib,
    ← sum_erase_add (range (m + 1)) _ (mem_range.2 (show i < m + 1 by omega)),
    ← sum_erase_add (range (m + 1)) (fun p => -((-q⁻¹) ^ p • (downWord v p * Y)))
      (mem_range.2 (show i < m + 1 by omega)),
    ← sum_erase_add ((range (m + 1)).erase i) _
      (mem_erase.2 ⟨Nat.succ_ne_self i, mem_range.2 (show i + 1 < m + 1 by omega)⟩),
    ← sum_erase_add ((range (m + 1)).erase i) (fun p => -((-q⁻¹) ^ p • (downWord v p * Y)))
      (mem_erase.2 ⟨Nat.succ_ne_self i, mem_range.2 (show i + 1 < m + 1 by omega)⟩),
    add_assoc, add_assoc]
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    simp only [mem_erase, mem_range] at hp
    rw [mul_smul_comm, ← smul_neg]
    congr 1
    rcases Nat.lt_or_ge p i with h | h
    · rw [← mul_assoc, (commute_downWord hc hi h).eq, mul_assoc, hY i (by omega) hi, mul_neg]
    · rw [← mul_assoc, mul_downWord hb hc (by omega) (by omega), mul_assoc,
        hY (i + 1) (by omega) (by omega), mul_neg]
  · simp only [mul_smul_comm, downWord, pow_succ]
    rw [← mul_assoc (v i) (v i * downWord v i) Y, ← mul_assoc (v i) (v i), hq i hi]
    simp only [add_mul, smul_mul_assoc, one_mul, mul_assoc, smul_add, smul_smul]
    match_scalars
    all_goals field_simp
    all_goals ring

/-- The value of the coset sum where every letter acts by `-1`. -/
theorem cosetSum_of_sign {Y : A} (hY : ∀ i, i < m → v i * Y = -Y) :
    cosetSum q v m Y = (∑ p ∈ range (m + 1), q⁻¹ ^ p) • Y := by
  have h : ∀ p, p ≤ m → downWord v p * Y = (-1 : ℂ) ^ p • Y := by
    intro p hp
    induction p with
    | zero => simp [downWord]
    | succ p ih =>
      rw [downWord, mul_assoc, ih (by omega), mul_smul_comm, hY p (by omega), pow_succ, smul_neg,
        mul_smul, neg_one_smul, smul_neg]
  rw [cosetSum, sum_smul]
  refine sum_congr rfl fun p hp => ?_
  rw [h p (by rw [mem_range] at hp; omega), smul_smul, ← mul_pow]
  simp

/-- The letters of a sequence with the Hecke relations generate, on an interval of indices, the
span of the words with at most one occurrence of the smallest index. -/
theorem mem_of_interval {u : ℕ → A} (hq : ∀ i, u i * u i = (q - 1) • u i + q • 1)
    (hb : ∀ i, u i * u (i + 1) * u i = u (i + 1) * u i * u (i + 1))
    (hc : ∀ i j, i + 2 ≤ j → u i * u j = u j * u i) :
    ∀ (n a : ℕ) {V : Submodule ℂ A},
      (∀ x ∈ Algebra.adjoin ℂ (u '' Set.Ico (a + 1) (a + 1 + n)),
        ∀ y ∈ Algebra.adjoin ℂ (u '' Set.Ico (a + 1) (a + 1 + n)),
          x * y ∈ V ∧ x * u a * y ∈ V) →
      ∀ w ∈ Algebra.adjoin ℂ (u '' Set.Ico a (a + 1 + n)), w ∈ V := by
  intro n
  induction n with
  | zero =>
    intro a V hV w hw
    have h1 := (hV 1 (one_mem _) 1 (one_mem _))
    simp only [mul_one, one_mul] at h1
    suffices ∃ c d : ℂ, w = c • 1 + d • u a by
      obtain ⟨c, d, rfl⟩ := this
      exact add_mem (V.smul_mem _ h1.1) (V.smul_mem _ h1.2)
    induction hw using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨i, hi, rfl⟩ := hb
      obtain rfl : i = a := by simp only [Set.mem_Ico] at hi; omega
      exact ⟨0, 1, by simp⟩
    | algebraMap c => exact ⟨c, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, d, rfl⟩ := hx
      obtain ⟨c', d', rfl⟩ := hy
      exact ⟨c + c', d + d', by module⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, d, rfl⟩ := hx
      obtain ⟨c', d', rfl⟩ := hy
      refine ⟨c * c' + d * d' * q, c * d' + d * c' + d * d' * (q - 1), ?_⟩
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hq]
      module
  | succ n ih =>
    intro a V hV w hw
    set S := Algebra.adjoin ℂ (u '' Set.Ico (a + 1) (a + 1 + (n + 1))) with hS
    set X : Submodule ℂ A :=
      Submodule.span ℂ {t | ∃ x ∈ S, ∃ y ∈ S, t = x * y ∨ t = x * u a * y} with hX
    have hXV : X ≤ V := Submodule.span_le.2 (by
      rintro t ⟨x, hx, y, hy, rfl | rfl⟩
      exacts [(hV x hx y hy).1, (hV x hx y hy).2])
    have hmem : ∀ {x y : A}, x ∈ S → y ∈ S → x * y ∈ X ∧ x * u a * y ∈ X := fun hx hy =>
      ⟨Submodule.subset_span ⟨_, hx, _, hy, Or.inl rfl⟩,
        Submodule.subset_span ⟨_, hx, _, hy, Or.inr rfl⟩⟩
    -- a letter of the upper interval, and the smallest letter, preserve `X` from the left
    have hfar : ∀ z ∈ Algebra.adjoin ℂ (u '' Set.Ico (a + 1 + 1) (a + 1 + 1 + n)),
        u a * z = z * u a := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem b hb => obtain ⟨i, hi, rfl⟩ := hb; exact hc a i (by simp at hi; omega)
      | algebraMap c => exact (Algebra.commutes c _).symm
      | add x y _ _ hx hy => rw [mul_add, hx, hy, add_mul]
      | mul x y _ _ hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
    have hup : Algebra.adjoin ℂ (u '' Set.Ico (a + 1 + 1) (a + 1 + 1 + n)) ≤ S :=
      Algebra.adjoin_mono (Set.image_mono fun i hi => by simp at hi ⊢; omega)
    have hsucc : u (a + 1) ∈ S := Algebra.subset_adjoin ⟨a + 1, by simp, rfl⟩
    have hstep : ∀ x ∈ S, ∀ y ∈ S, u a * x * y ∈ X ∧ u a * x * u a * y ∈ X := by
      intro x hx y hy
      refine ⟨by simpa [mul_assoc] using (hmem (one_mem S) (mul_mem hx hy)).2, ?_⟩
      let W : Submodule ℂ A :=
        X.comap ((LinearMap.mulLeft ℂ (u a)).comp (LinearMap.mulRight ℂ (u a * y)))
      suffices hW : x ∈ W by simpa [W, mul_assoc] using hW
      refine ih (a + 1) (V := W) (fun s hs t ht => ⟨?_, ?_⟩) x (by
        rwa [show a + 1 + 1 + n = a + 1 + (n + 1) by omega])
      · show u a * (s * t * (u a * y)) ∈ X
        have e : u a * (s * t * (u a * y)) = s * t * (u a * u a) * y := by
          rw [← mul_assoc, hfar _ (mul_mem hs ht)]; simp only [mul_assoc]
        rw [e, hq, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
          smul_mul_assoc, mul_one]
        exact add_mem (X.smul_mem _ (hmem (mul_mem (hup hs) (hup ht)) hy).2)
          (X.smul_mem _ (hmem (mul_mem (hup hs) (hup ht)) hy).1)
      · show u a * (s * u (a + 1) * t * (u a * y)) ∈ X
        have e : u a * (s * u (a + 1) * t * (u a * y)) =
            s * (u a * u (a + 1) * u a) * (t * y) := by
          simp only [← mul_assoc]
          rw [hfar s hs, mul_assoc (s * u a * u (a + 1)) t, ← hfar t ht]
          simp only [mul_assoc]
        rw [e, hb a]
        have := (hmem (mul_mem (hup hs) hsucc) (mul_mem hsucc (mul_mem (hup ht) hy))).2
        simpa [mul_assoc] using this
    refine hXV ?_
    have hgen : ∀ i ∈ Set.Ico a (a + 1 + (n + 1)), ∀ t ∈ X, u i * t ∈ X := by
      intro i hi t ht
      induction ht using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨x, hx, y, hy, rfl | rfl⟩ := hs
        · rcases eq_or_ne i a with rfl | h
          · rw [← mul_assoc]; exact (hstep x hx y hy).1
          · rw [← mul_assoc]
            exact (hmem (mul_mem (Algebra.subset_adjoin
              ⟨i, by simp at hi ⊢; omega, rfl⟩) hx) hy).1
        · rcases eq_or_ne i a with rfl | h
          · simp only [← mul_assoc]; exact (hstep x hx y hy).2
          · simp only [← mul_assoc]
            exact (hmem (mul_mem (Algebra.subset_adjoin
              ⟨i, by simp at hi ⊢; omega, rfl⟩) hx) hy).2
      | zero => rw [mul_zero]; exact X.zero_mem
      | add s s' _ _ hs hs' => rw [mul_add]; exact add_mem hs hs'
      | smul c s _ hs => rw [mul_smul_comm]; exact X.smul_mem c hs
    have hone : (1 : A) ∈ X := by simpa using (hmem (one_mem S) (one_mem S)).1
    suffices ∀ t ∈ X, w * t ∈ X by simpa using this 1 hone
    induction hw using Algebra.adjoin_induction with
    | mem b hb => obtain ⟨i, hi, rfl⟩ := hb; exact hgen i hi
    | algebraMap c =>
      intro t ht
      rw [← Algebra.smul_def]
      exact X.smul_mem c ht
    | add x y _ _ hx hy => intro t ht; rw [add_mul]; exact add_mem (hx t ht) (hy t ht)
    | mul x y _ _ hx hy => intro t ht; rw [mul_assoc]; exact hx _ (hy t ht)

end SignStep

end HeckeAlgebraB
