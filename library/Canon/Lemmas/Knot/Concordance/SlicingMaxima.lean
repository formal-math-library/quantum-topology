/-
Slicings of the annulus which continue given levels above by levels separating maxima.
-/
import Canon.Lemmas.Knot.Concordance.AnnulusSlicing
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Slicings through given levels

Let `g` be a Morse height function on the periodic strip and `t 0 < ⋯ < t N` regular levels with
one critical point in each slab, none below `t 0`, and `m` maxima above `t N`.  Then the induced
function on the annulus has a slicing with `N + m` slabs whose first `N` slabs contain the given
ones, and equal them except at the two edges of the strip.

## Main results

* `Knot.IsMorseHeight.exists_slicing_of_maxima_above`: this slicing.
-/

open Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Knot

open BordismB

variable {g : ℝ × ℝ → ℝ}

/-- **The slicing through given levels.**  Let `t 0 < ⋯ < t N` be regular levels in `(0, 1)` of a
Morse height function, with exactly one critical point `c i` in each slab, up to deck
translations, with no critical value below `t 0`, and with the `m` maxima `z l` as the critical
points above `t N`, where `0 < N + m`.  The induced function on the annulus has a slicing with
`N + m` slabs, with critical points `d i`: the slab `i < N` contains `[t i, t (i + 1)]` and has
these levels except the first level, which is `0`, and possibly the level above `t N`; the later
slabs lie above `t N` and have maxima. -/
theorem IsMorseHeight.exists_slicing_of_maxima_above (hM : IsMorseHeight g)
    (hg : IsAnnulusHeight g) {N m : ℕ} (hpos : 0 < N + m) {t : Fin (N + 1) → ℝ}
    {c : Fin N → ℝ × ℝ} (ht : StrictMono t) (ht0 : 0 < t 0) (ht1 : t (Fin.last N) < 1)
    (hreg : ∀ j p, fderiv ℝ g p = 0 → g p ≠ t j)
    (hc : ∀ i : Fin N, fderiv ℝ g (c i) = 0 ∧ g (c i) ∈ Ioo (t i.castSucc) (t i.succ) ∧
      ∀ p, fderiv ℝ g p = 0 → g p ∈ Icc (t i.castSucc) (t i.succ) → ∃ k : ℤ, p = c i + deck k)
    (hbelow : ∀ p, fderiv ℝ g p = 0 → t 0 ≤ g p) (z : Fin m → ℝ × ℝ)
    (hz : ∀ l, IsMaxAt g (z l) ∧ t (Fin.last N) < g (z l))
    (hzinj : ∀ l l' (k : ℤ), z l = z l' + deck k → l = l')
    (habove : ∀ p, fderiv ℝ g p = 0 → t (Fin.last N) < g p → ∃ l, ∃ k : ℤ, p = z l + deck k) :
    ∃ (oin oout : Fin 1 ≃ ConnectedComponents circle.carrier)
      (s : (hM.adaptedMorseFunction hg).Slicing oin oout) (h : s.slabs = N + m)
      (d : Fin s.slabs → ℝ × ℝ),
      (∀ i, fderiv ℝ g (d i) = 0 ∧ g (d i) ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        ∀ p, fderiv ℝ g p = 0 → g p ∈ Icc (s.level i.castSucc) (s.level i.succ) →
          ∃ k : ℤ, p = d i + deck k) ∧
      (∀ i : Fin N, d (Fin.cast h.symm (Fin.castAdd m i)) = c i ∧
        s.level (Fin.cast h.symm (Fin.castAdd m i)).castSucc ≤ t i.castSucc ∧
        t i.succ ≤ s.level (Fin.cast h.symm (Fin.castAdd m i)).succ ∧
        (s.level (Fin.cast h.symm (Fin.castAdd m i)).castSucc = t i.castSucc ∨ (i : ℕ) = 0) ∧
        (s.level (Fin.cast h.symm (Fin.castAdd m i)).succ = t i.succ ∨ (i : ℕ) + 1 = N)) ∧
      ∀ l : Fin m, IsMaxAt g (d (Fin.cast h.symm (Fin.natAdd N l))) ∧
        (0 < N → t (Fin.last N) ≤ s.level (Fin.cast h.symm (Fin.natAdd N l)).castSucc) := by
  classical
  have hval : ∀ p, fderiv ℝ g p = 0 → 0 < g p ∧ g p < 1 := fun p h0 => by
    have h1 := hg.snd_mem_Ioo_of_fderiv_eq_zero h0
    exact hg.mem_Ioo p.1 p.2 h1.1 h1.2
  -- the critical points in the order of their values
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin m), σ = Tuple.sort fun l => g (z l) := ⟨_, rfl⟩
  have hsort : StrictMono fun l => g (z (σ l)) := by
    refine (hσ ▸ Tuple.monotone_sort fun l => g (z l) : Monotone fun l => g (z (σ l))
      ).strictMono_of_injective fun l l' hll => σ.injective ?_
    obtain ⟨k, hk⟩ := hM.injOn _ _ (hz (σ l)).1.1 (hz (σ l')).1.1 hll
    exact (hzinj _ _ k hk).symm
  obtain ⟨W, hW⟩ : ∃ W : Fin (N + m) → ℝ × ℝ, W = Fin.append c (fun l => z (σ l)) := ⟨_, rfl⟩
  have hWl : ∀ i, W (Fin.castAdd m i) = c i := fun i => by rw [hW, Fin.append_left]
  have hWr : ∀ l, W (Fin.natAdd N l) = z (σ l) := fun l => by rw [hW, Fin.append_right]
  have hW0 : ∀ i, fderiv ℝ g (W i) = 0 := by
    intro i
    induction i using Fin.addCases with
    | left i => rw [hWl]; exact (hc i).1
    | right l => rw [hWr]; exact (hz _).1.1
  -- every critical point is one of them
  have hexh : ∀ p, fderiv ℝ g p = 0 → ∃ i, ∃ k : ℤ, p = W i + deck k := by
    intro p h0
    by_cases hlt : t (Fin.last N) < g p
    · obtain ⟨l, k, hk⟩ := habove p h0 hlt
      exact ⟨Fin.natAdd N (σ.symm l), k, by rw [hWr, Equiv.apply_symm_apply]; exact hk⟩
    have key : ∀ j : Fin (N + 1), g p ≤ t j → ∃ i, ∃ k : ℤ, p = c i + deck k := by
      intro j
      induction j using Fin.induction with
      | zero => exact fun h => absurd (le_antisymm h (hbelow p h0)) (hreg 0 p h0)
      | succ i ih =>
        intro h
        rcases le_total (g p) (t i.castSucc) with h' | h'
        · exact ih h'
        · exact ⟨i, (hc i).2.2 p h0 ⟨h', h⟩⟩
    obtain ⟨i, k, hk⟩ := key _ (not_lt.1 hlt)
    exact ⟨Fin.castAdd m i, k, by rw [hWl]; exact hk⟩
  -- the levels
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, v = fun j => if h : j < N + m then g (W ⟨j, h⟩) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, L = fun j => if j = 0 then 0 else if N + m ≤ j then 1
      else if h : j ≤ N then t ⟨j, Nat.lt_succ_of_le h⟩ else (v (j - 1) + v j) / 2 := ⟨_, rfl⟩
  have hLt : ∀ j : Fin (N + 1), 0 < (j : ℕ) → (j : ℕ) < N + m → L j = t j := fun j h1 h2 => by
    simp only [hL, if_neg h1.ne', if_neg h2.not_ge, dif_pos (Nat.lt_succ_iff.1 j.2), Fin.eta]
  have hv' : ∀ l : Fin m, v (N + l) = g (z (σ l)) := fun l => by
    have h : N + (l : ℕ) < N + m := by omega
    simp only [hv, dif_pos h]
    exact congrArg g (hWr l)
  have hLmid : ∀ l l' : Fin m, (l : ℕ) + 1 = l' →
      L (N + l') = (g (z (σ l)) + g (z (σ l'))) / 2 := by
    intro l l' hll
    have h1 : N + (l' : ℕ) - 1 = N + l := by omega
    simp only [hL, if_neg (show ¬ N + (l' : ℕ) = 0 by omega),
      if_neg (show ¬ N + m ≤ N + (l' : ℕ) by omega), dif_neg (show ¬ N + (l' : ℕ) ≤ N by omega)]
    rw [h1, hv', hv']
  have hcast : ∀ i : Fin N, ((i.castSucc : Fin (N + 1)) : ℕ) = i := fun i => rfl
  have hnear : ∀ i : Fin N, L i ≤ t i.castSucc ∧ t i.succ ≤ L (i + 1) ∧
      (L i = t i.castSucc ∨ (i : ℕ) = 0) ∧ (L (i + 1) = t i.succ ∨ (i : ℕ) + 1 = N) := by
    intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · rw [h]
        simp only [hL, if_pos]
        exact ht0.le.trans (ht.monotone (Fin.zero_le _))
      · exact (hLt i.castSucc h (by rw [hcast]; omega)).le
    · rcases lt_or_ge ((i : ℕ) + 1) (N + m) with h | h
      · exact (hLt i.succ (by simp) (by simpa using h)).ge
      · simp only [hL, if_neg (Nat.succ_ne_zero _), if_pos h]
        exact (ht.monotone (Fin.le_last _)).trans ht1.le
    · rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · exact Or.inr h
      · exact Or.inl (hLt i.castSucc h (by rw [hcast]; omega))
    · rcases lt_or_ge ((i : ℕ) + 1) (N + m) with h | h
      · exact Or.inl (hLt i.succ (by simp) (by simpa using h))
      · exact Or.inr (by omega)
  have hkey : ∀ i : Fin (N + m), L i < g (W i) ∧ g (W i) < L ((i : ℕ) + 1) := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      rw [hWl]
      exact ⟨(hnear i).1.trans_lt (hc i).2.1.1, (hc i).2.1.2.trans_le (hnear i).2.1⟩
    | right l =>
      rw [hWr, Fin.val_natAdd]
      constructor
      · rcases Nat.eq_zero_or_pos (l : ℕ) with h | h
        · rcases Nat.eq_zero_or_pos N with hN | hN
          · rw [h, hN]
            simp only [hL, if_pos]
            exact (hval _ (hz _).1.1).1
          · rw [h, Nat.add_zero, show L N = L (Fin.last N) from rfl,
              hLt _ (by simpa using hN) (by simp; omega)]
            exact (hz _).2
        · rw [hLmid ⟨(l : ℕ) - 1, by omega⟩ l (by simp; omega)]
          have h2 : g (z (σ ⟨(l : ℕ) - 1, by omega⟩)) < g (z (σ l)) :=
            hsort (show (⟨(l : ℕ) - 1, by omega⟩ : Fin m) < l from Fin.lt_def.2 (by simp; omega))
          linarith
      · rcases lt_or_ge ((l : ℕ) + 1) m with h | h
        · rw [add_assoc, show (l : ℕ) + 1 = ((⟨(l : ℕ) + 1, h⟩ : Fin m) : ℕ) from rfl,
            hLmid l ⟨_, h⟩ rfl]
          have h2 : g (z (σ l)) < g (z (σ ⟨(l : ℕ) + 1, h⟩)) :=
            hsort (show l < (⟨(l : ℕ) + 1, h⟩ : Fin m) from Fin.lt_def.2 (by simp))
          linarith
        · simp only [hL, if_neg (Nat.succ_ne_zero _),
            if_pos (show N + m ≤ N + (l : ℕ) + 1 by omega)]
          exact (hval _ (hz _).1.1).2
  obtain ⟨n, hn⟩ : ∃ n, N + m = n + 1 := ⟨N + m - 1, by omega⟩
  obtain ⟨level, hlevel⟩ : ∃ level : Fin (n + 1 + 1) → ℝ,
      level = fun j : Fin (n + 1 + 1) => L (j : ℕ) :=
    ⟨_, rfl⟩
  have hk : ∀ i : Fin (n + 1), level i.castSucc < g (W (Fin.cast hn.symm i)) ∧
      g (W (Fin.cast hn.symm i)) < level i.succ := fun i => by
    rw [hlevel]
    simpa using hkey (Fin.cast hn.symm i)
  have hmono : StrictMono level := Fin.strictMono_iff_lt_succ.2 fun i => (hk i).1.trans (hk i).2
  have hidx : ∀ (i i' : Fin (n + 1)), g (W (Fin.cast hn.symm i)) ∈
      Icc (level i'.castSucc) (level i'.succ) → i = i' := by
    intro i i' hI
    rcases lt_trichotomy i i' with h | h | h
    · have := hmono.monotone (Fin.succ_le_castSucc_iff.2 h)
      linarith [(hk i).2, hI.1]
    · exact h
    · have := hmono.monotone (Fin.succ_le_castSucc_iff.2 h)
      linarith [(hk i).1, hI.2]
  have hunique : ∀ (i : Fin (n + 1)) p, fderiv ℝ g p = 0 →
      g p ∈ Icc (level i.castSucc) (level i.succ) →
      ∃ k : ℤ, p = W (Fin.cast hn.symm i) + deck k := by
    intro i p h0 hI
    obtain ⟨j, k, rfl⟩ := hexh p h0
    rw [hg.apply_add_deck] at hI
    obtain rfl : Fin.cast hn j = i := hidx _ _ (by simpa using hI)
    exact ⟨k, by simp⟩
  have hcirc : Nat.card (ConnectedComponents circle.carrier) = 1 :=
    card_connectedComponents_circle
  have hfin : Finite (ConnectedComponents circle.carrier) :=
    Nat.finite_of_card_ne_zero (by rw [hcirc]; exact one_ne_zero)
  obtain ⟨o, -⟩ : ∃ o : Fin 1 ≃ ConnectedComponents circle.carrier, True :=
    ⟨(Finite.equivFinOfCardEq hcirc).symm, trivial⟩
  obtain ⟨s, hs, hlev⟩ := (hM.adaptedMorseFunction hg).exists_slicing_of_levels o o level hmono
    (by simp [hlevel, hL]) (by rw [hlevel]; simp [hL, hn]) (fun x hx j => by
      obtain ⟨p, -, rfl, hp0⟩ := hg.exists_of_isCriticalPoint hx
      rw [(hM.isCriticalPoint_annulusPoint hg hp0).2]
      obtain ⟨i, k, rfl⟩ := hexh p hp0
      rw [hg.apply_add_deck]
      have h := hk (Fin.cast hn i)
      simp only [Fin.cast_cast, Fin.cast_eq_self] at h
      rcases le_or_gt j (Fin.cast hn i).castSucc with hj | hj
      · exact (lt_of_le_of_lt (hmono.monotone hj) h.1).ne'
      · exact (lt_of_lt_of_le h.2 (hmono.monotone (Fin.castSucc_lt_iff_succ_le.1 hj))).ne)
    fun i => Or.inl <| by
      obtain ⟨h1, h2⟩ := hM.isCriticalPoint_annulusPoint hg (hW0 (Fin.cast hn.symm i))
      refine ⟨_, ⟨h1, by rw [h2]; exact hk i⟩, ?_⟩
      rintro x ⟨hx, hxI⟩
      obtain ⟨p, -, rfl, hp0⟩ := hg.exists_of_isCriticalPoint hx
      rw [(hM.isCriticalPoint_annulusPoint hg hp0).2] at hxI
      obtain ⟨k, rfl⟩ := hunique i p hp0 (Ioo_subset_Icc_self hxI)
      rw [annulusPoint_add_deck]
  have hlo : ∀ i : Fin s.slabs, s.level i.castSucc = level (Fin.cast hs i).castSucc := fun i => by
    rw [hlev]
    rfl
  have hhi : ∀ i : Fin s.slabs, s.level i.succ = level (Fin.cast hs i).succ := fun i => by
    rw [hlev]
    rfl
  refine ⟨o, o, s, hs.trans hn.symm, fun i => W (Fin.cast (hs.trans hn.symm) i), fun i => ?_,
    fun i => ?_, fun l => ?_⟩
  · rw [hlo, hhi]
    have h := hk (Fin.cast hs i)
    rw [Fin.cast_cast] at h
    refine ⟨hW0 _, h, fun p h0 hI => ?_⟩
    obtain ⟨k, hk'⟩ := hunique _ p h0 hI
    rw [Fin.cast_cast] at hk'
    exact ⟨k, hk'⟩
  · rw [hlo, hhi, hlevel]
    exact ⟨by simp [hWl], by simpa using hnear i⟩
  · refine ⟨by simpa [hWr] using (hz (σ l)).1, fun hN => ?_⟩
    rw [hlo, hlevel]
    simp only [Fin.val_castSucc, Fin.val_cast, Fin.val_natAdd]
    rcases Nat.eq_zero_or_pos (l : ℕ) with h | h
    · rw [h, Nat.add_zero, show L N = L (Fin.last N) from rfl,
        hLt _ (by simpa using hN) (by simp; omega)]
    · rw [hLmid ⟨(l : ℕ) - 1, by omega⟩ l (by simp; omega)]
      have h2 := (hz (σ ⟨(l : ℕ) - 1, by omega⟩)).2
      have h3 := (hz (σ l)).2
      linarith

end Knot
