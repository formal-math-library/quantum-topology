/-
Loops of symmetric maps with an even index and their neighbours with an odd index.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.LoopIndex
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Loops with an even index

If constants are added to a loop with an even index, it becomes degenerate when the least turns of
its flow reach an integer, or the greatest turns if the constants are negative.  There it has one
periodic solution, and beyond it the index is odd.

## Main result

* `FarFloer.Taubes.HasLoopIndex.exists_crossing`
-/

open Complex EmbeddedContact.Ends Set

noncomputable section

namespace FarFloer.Taubes

/-- **Loops with an even index** get the next odd index when constants are added.  In between the
loop has one periodic solution. -/
theorem HasLoopIndex.exists_crossing {A : ℝ → ℂ →L[ℝ] ℂ} {k : ℤ} (h : HasLoopIndex A (2 * k))
    (e : ℤˣ) :
    ∃ c > (0 : ℝ), (∀ b ∈ Ico 0 c, HasLoopIndex (fun t => A t + ((e : ℤ) * b) • .id ℝ ℂ) (2 * k)) ∧
      (∃ hB : IsSymmetricLoop fun t => A t + ((e : ℤ) * c) • .id ℝ ℂ,
        Module.finrank ℝ (LinearMap.ker (loopOperator hB)) = 1) ∧
      ∃ d > c, ∀ b ∈ Ioc c d,
        HasLoopIndex (fun t => A t + ((e : ℤ) * b) • .id ℝ ℂ) (2 * k + e) := by
  classical
  have hA := h.1
  choose Φ h0 hΦ using fun c => exists_linearFlow (hA.add_smul_id c).contDiff.continuous
  have hm := strictMono_minTurns hA h0 hΦ
  have hM := strictMono_maxTurns hA h0 hΦ
  have hmM (c : ℝ) := maxTurns_lt (hA.add_smul_id c) (h0 c) (hΦ c)
  have heven {c : ℝ} (h1 : minTurns (Φ c) < k) (h2 : k < maxTurns (Φ c)) :=
    (hasLoopIndex_even_iff (hA.add_smul_id c) (h0 c) (hΦ c)).2 ⟨h1, h2⟩
  have hA0 : (fun t => A t + (0 : ℝ) • ContinuousLinearMap.id ℝ ℂ) = A :=
    funext fun t => (congrArg (A t + ·) (zero_smul ℝ _)).trans (add_zero _)
  obtain ⟨h1, h2⟩ := (hasLoopIndex_even_iff (hA.add_smul_id 0) (h0 0) (hΦ 0) (k := k)).1
    (hA0.symm ▸ h)
  have hker (c : ℝ) := (finrank_ker_loopOperator (hA.add_smul_id c) (h0 c) (hΦ c)).trans
    (finrank_fixed (hA.add_smul_id c) (h0 c) (hΦ c))
  have hint {a : ℝ} (j : ℤ) (h3 : a ∈ Ioo (j : ℝ) (j + 1)) : ¬∃ i : ℤ, a = i := by
    rintro ⟨i, rfl⟩
    have h4 : j < i := by exact_mod_cast h3.1
    have h5 : i < j + 1 := by exact_mod_cast h3.2
    lia
  rcases Int.units_eq_one_or e with rfl | rfl
  · obtain ⟨c, hc⟩ := surjective_minTurns hA h0 hΦ k
    obtain ⟨d, hd⟩ := surjective_maxTurns hA h0 hΦ (k + 3 / 4)
    dsimp only at hc hd
    have hx (b : ℝ) : ((1 : ℤˣ) : ℤ) * b = b := by simp
    have hc0 : 0 < c := hm.lt_iff_lt.1 (h1.trans_eq hc.symm)
    refine ⟨c, hc0, fun b hb => heven ?_ ?_, ⟨hA.add_smul_id _, (hker _).trans ?_⟩, d,
      hM.lt_iff_lt.1 ((hmM c).trans_le ((add_le_add hc.le (by norm_num)).trans_eq hd.symm)), fun b
          hb =>
        (hasLoopIndex_odd_iff (hA.add_smul_id _) (h0 _) (hΦ _)).2 ⟨?_, ?_⟩⟩ <;> rw [hx]
    · exact (hm hb.2).trans_eq hc
    · exact h2.trans_le (hM.monotone hb.1)
    · rw [if_pos ⟨k, hc⟩, if_neg (hint k ⟨h2.trans (hM hc0), (hmM c).trans_le
        (add_le_add hc.le (by norm_num))⟩)]
    · exact hc.symm.trans_lt (hm hb.1)
    · exact (hM.monotone hb.2).trans_lt (hd.trans_lt (add_lt_add_of_le_of_lt le_rfl (by norm_num)))
  · obtain ⟨c, hc⟩ := surjective_maxTurns hA h0 hΦ k
    obtain ⟨d, hd⟩ := surjective_minTurns hA h0 hΦ (k - 3 / 4)
    dsimp only at hc hd
    have hx (b : ℝ) : ((-1 : ℤˣ) : ℤ) * b = -b := by simp
    have hc0 : c < 0 := hM.lt_iff_lt.1 (hc.trans_lt h2)
    have hk : 2 * k + ((-1 : ℤˣ) : ℤ) = 2 * (k - 1) + 1 := by
      rw [Units.val_neg, Units.val_one]
      ring
    rw [hk]
    refine ⟨-c, neg_pos.2 hc0, fun b hb => heven ?_ ?_, ⟨hA.add_smul_id _, (hker _).trans ?_⟩, -d,
      neg_lt_neg (hm.lt_iff_lt.1 (by linarith [hmM c])), fun b hb =>
        (hasLoopIndex_odd_iff (hA.add_smul_id _) (h0 _) (hΦ _)).2 ⟨?_, ?_⟩⟩ <;> rw [hx]
    · exact (hm.monotone (neg_nonpos.2 hb.1)).trans_lt h1
    · exact hc.symm.trans_lt (hM (lt_neg.1 hb.2))
    · rw [neg_neg, if_neg (hint (k - 1) ⟨?_, ?_⟩), if_pos ⟨k, hc⟩]
      · push_cast
        linarith [hmM c]
      · push_cast
        linarith [hm hc0]
    · push_cast
      exact lt_of_lt_of_le ((sub_lt_sub_left (by norm_num) _).trans_eq hd.symm)
          (hm.monotone (le_neg.1 hb.2))
    · push_cast
      linarith [hM (neg_lt.1 hb.1)]

end FarFloer.Taubes
