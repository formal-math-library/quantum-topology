/-
Pieces of a broken limit which do not move can be left out.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Pieces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance

/-!
# The pieces of a broken limit which move

A piece of a broken limit which does not depend on the time is equal to the pairs before and after
it, so it can be left out.

## Main results

* `FurtherProofs.MonopoleKnot.TendsToBroken.succAbove`: one piece is left out.
* `FurtherProofs.MonopoleKnot.TendsToBroken.exists_moves`: all these pieces are left out.
-/

open scoped Manifold ContDiff
open Set Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {J : ℕ → Set ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n))
include he hz

/-- **A piece which does not move is left out.** -/
theorem TendsToBroken.succAbove {N : ℕ} {τ : Fin (N + 1) → ℕ → ℝ}
    {w : Fin (N + 1) → ℝ → MonopoleFloer.Field Y} {x : Fin (N + 2) → MonopoleFloer.Field Y}
    (h : TendsToBroken e J τ z w x) (hw : ∀ i, IsSmoothFamily (w i)) (hx : ∀ i, IsSmoothField (x i))
    {i₀ : Fin (N + 1)} (hi : ∀ s, ∀ᶠ n in atTop, τ i₀ n + s ∈ J n)
    (hw₀ : ∀ s, w i₀ s = w i₀ 0) :
    TendsToBroken e J (fun i => τ (i₀.succAbove i)) z (fun i => w (i₀.succAbove i)) fun i =>
      x (i₀.succ.succAbove i) := by
  refine ⟨fun i => h.mem _, fun i j hij => h.tendsto_sub _ _ (i₀.strictMono_succAbove hij),
    fun i => h.tendsToPath _, fun k ε hε => ?_⟩
  -- the pairs before and after the piece
  have h1 := h.tendsToField he hz hw hx i₀
  have hs := isSmoothField_slice (hw i₀)
  have h2 {l : Filter ℝ} [l.NeBot] {y : MonopoleFloer.Field Y} (hy : IsSmoothField y)
      (h : TendsToField e l (w i₀) y) : y = w i₀ 0 := by
    have h3 := (tendsToField_iff he hs hy).1 h 0
    simp only [hw₀] at h3
    exact (eq_of_fieldNorm_sub_le_zero he (hs 0) hy
      (tendsto_nhds_unique tendsto_const_nhds h3).le).symm
  have h3 := h2 (hx _) (h1.1 fun s _ => hi s)
  have h4 := h2 (hx _) (h1.2 fun s _ => hi s)
  obtain ⟨R, hR⟩ := h.tendsto_between k ε hε
  refine ⟨R, ?_⟩
  filter_upwards [hR, eventually_add_le h.tendsto_sub 0,
    (h.tendsToPath i₀).eventually_fieldNorm_le he (fun n => by
      simpa only [add_comm] using isSmoothFamily_shift (hz n) (τ i₀ n)) (hw i₀) (a := -|R| - 1)
      (b := |R| + 1) (hi _) (hi _) (by linarith [abs_nonneg R]) k hε] with n hn h5 h6 i s hs hA hB
  set i' := i₀.succ.succAbove i with hi'
  have hij (j : Fin N) : (i₀.succAbove j).castSucc < i' ↔ j.castSucc < i := by
    simp only [hi', Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp_all <;> omega
  have hA' (j : Fin (N + 1)) (hj : j ≠ i₀) (h7 : j.castSucc < i') : τ j n + R ≤ s := by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
    exact hA j ((hij j).1 h7)
  have hB' (j : Fin (N + 1)) (hj : j ≠ i₀) (h7 : i' ≤ j.castSucc) : s ≤ τ j n - R := by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
    exact hB j (not_lt.1 fun h8 => h7.not_gt ((hij j).2 h8))
  rcases lt_trichotomy i' i₀.castSucc with h7 | h7 | h7
  · -- before the piece
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last (h7.trans_le (Fin.le_last _)).ne
    have h8 : j < i₀ := by rwa [← hj] at h7
    refine hn i' s hs (fun j' hj' => hA' j' (by rintro rfl; exact h7.not_gt hj') hj')
      fun j' hj' => ?_
    rcases eq_or_ne j' i₀ with rfl | h9
    · linarith [h5 _ _ h8, hB' j h8.ne hj.ge]
    · exact hB' j' h9 hj'
  · -- near the piece
    rw [h7] at hA' hB' ⊢
    rcases le_total R |s - τ i₀ n| with h8 | h8
    · rcases le_total (τ i₀ n) s with h9 | h9
      · rw [abs_of_nonneg (sub_nonneg.2 h9)] at h8
        rw [h4, ← h3]
        refine hn i₀.succ s hs (fun j hj => ?_) fun j hj => ?_
        · rcases (Fin.castSucc_lt_succ_iff.1 hj).eq_or_lt with rfl | h10
          · linarith
          · exact hA' j h10.ne h10
        · have h10 := Fin.succ_le_castSucc_iff.1 hj
          exact hB' j h10.ne' h10.le
      · rw [abs_of_nonpos (sub_nonpos.2 h9)] at h8
        refine hn i₀.castSucc s hs (fun j hj => hA' j (by rintro rfl; exact hj.false) hj)
          fun j hj => ?_
        rcases eq_or_ne j i₀ with rfl | h10
        · linarith
        · exact hB' j h10 hj
    · have h9 := abs_le.1 (h8.trans (le_abs_self R))
      have h10 := h6 (s - τ i₀ n) ⟨by linarith, by linarith⟩
      rwa [add_sub_cancel, hw₀, ← h4] at h10
  · -- after the piece
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero (h7.trans_le' (Fin.zero_le _)).ne'
    have h8 : i₀ < j := by
      rw [← hj] at h7
      refine lt_of_le_of_ne (Fin.castSucc_lt_succ_iff.1 h7) ?_
      rintro rfl
      exact Fin.succAbove_ne _ i hj.symm
    refine hn i' s hs (fun j' hj' => ?_) fun j' hj' =>
      hB' j' (by rintro rfl; exact h7.not_ge hj') hj'
    rcases eq_or_ne j' i₀ with rfl | h9
    · linarith [h5 _ _ h8, hA' j h8.ne' (by rw [← hj]; exact j.castSucc_lt_succ)]
    · exact hA' j' h9 hj'

/-- **All pieces which do not move are left out**, except at the ends of the times. -/
theorem TendsToBroken.exists_moves {N : ℕ} {τ : Fin N → ℕ → ℝ}
    {w : Fin N → ℝ → MonopoleFloer.Field Y} {x : Fin (N + 1) → MonopoleFloer.Field Y}
    (h : TendsToBroken e J τ z w x) (hw : ∀ i, IsSmoothFamily (w i))
    (hx : ∀ i, IsSmoothField (x i)) :
    ∃ (m : ℕ) (ι : Fin m → Fin N) (y : Fin (m + 1) → MonopoleFloer.Field Y), StrictMono ι ∧
      (∀ i, IsSmoothField (y i)) ∧ TendsToBroken e J (fun i => τ (ι i)) z (fun i => w (ι i)) y ∧
      (∀ i, (∀ s, ∀ᶠ n in atTop, τ (ι i) n + s ∈ J n) → ∃ s, w (ι i) s ≠ w (ι i) 0) ∧
      ∀ j, (∃ s, ∃ᶠ n in atTop, τ j n + s ∉ J n) → j ∈ range ι := by
  induction N with
  | zero => exact ⟨0, id, x, strictMono_id, hx, h, fun i => i.elim0, fun i => i.elim0⟩
  | succ N ih =>
    by_cases hi : ∃ i, (∀ s, ∀ᶠ n in atTop, τ i n + s ∈ J n) ∧ ∀ s, w i s = w i 0
    · obtain ⟨i₀, hi₀, hw₀⟩ := hi
      obtain ⟨m, ι, y, hι, hy, hlim, hmove, hrange⟩ := ih (h.succAbove he hz hw hx hi₀ hw₀)
        (fun i => hw _) fun i => hx _
      refine ⟨m, fun i => i₀.succAbove (ι i), y, i₀.strictMono_succAbove.comp hι, hy, hlim, hmove,
        fun j hj => ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := i₀) (by
        rintro rfl
        obtain ⟨s, hs⟩ := hj
        exact hs ((hi₀ s).mono fun n hn h => h hn))
      obtain ⟨i, rfl⟩ := hrange j hj
      exact ⟨i, rfl⟩
    · push Not at hi
      exact ⟨N + 1, id, x, strictMono_id, hx, h, hi, fun j _ => ⟨j, rfl⟩⟩

end FurtherProofs.MonopoleKnot
