/-
The number of domains that contain the square of a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Joins
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Shells

/-!
# The number of domains that contain the square of a slide

Between two generators at most one domain of index one contains the square: a row, or the squares on
both sides of the tip and the row beyond them.

## Main definitions

* `FurtherProofs.BorderedSlides.RowJoins`, `ShellJoins`: the generators between which there is
  such a domain.

## Main results

* `FurtherProofs.BorderedSlides.IsTipSite.ncard_rigid`: the number of these domains.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart} {k l : ℕ} {ι κ : Type} {C : Curves M ι κ} {X Y : Set M.Dart}

/-- Two generators differ at the corners of a row through the square. -/
def RowJoins (t e : M.Dart) (X Y : Set M.Dart) : Prop :=
  ∃ k l : ℕ, (∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.sB t))) ∧
    (∀ i ≤ l, ¬ M.marked ((turn M ^ i) t)) ∧
      Differ X Y [(turn M ^ k) (M.sB t), (turn M ^ l) (M.sB e)] [(turn M ^ l) t, (turn M ^ k) e]

/-- Two generators differ at the ends of the row beyond some squares on both sides of the tip, and
have no point inside. -/
def ShellJoins (t e : M.Dart) (X Y : Set M.Dart) : Prop :=
  ∃ k : ℕ, (∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.sB t))) ∧
    (∀ i ≤ k, ¬ M.marked ((turn M ^ i) t)) ∧ (∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.fB e))) ∧
      Differ X Y [(turn M ^ k) (M.sB t)] [(turn M ^ k) t] ∧
        ∀ i ≤ k, (turn M ^ i) e ∉ X ∧ (turn M ^ i) (M.sB e) ∉ X

namespace IsTipSite

variable (hs : IsTipSite C t e)
include hs

section

variable (hU : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.sB t)))
  (hV : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) t))
include hU hV

/-- The corners of a row are different. -/
theorem notMem_crossing : (turn M ^ k) (M.sB t) ∉ crossing ((turn M ^ l) t) ∧
    (turn M ^ k) e ∉ crossing ((turn M ^ l) (M.sB e)) := by
  obtain ⟨b1, b2, b3⟩ := hs.isBand_row hU hV
  have h1 := b1.notMem_crossing (by omega)
  have h2 := b2.notMem_crossing (by omega)
  rw [add_assoc, turn_pow_back, back, crossing_fA, M.sB_sB] at h1
  rw [b3, add_assoc, turn_pow_back, back, crossing_fA] at h2
  exact ⟨h1, h2⟩

/-- The corners of a row are points of the generators. -/
theorem mem_row (hXY : Differ X Y [(turn M ^ k) (M.sB t), (turn M ^ l) (M.sB e)]
    [(turn M ^ l) t, (turn M ^ k) e]) : (turn M ^ k) (M.sB t) ∈ X ∧ (turn M ^ l) t ∈ Y ∧
      (turn M ^ l) (M.sB e) ∈ X := by
  obtain ⟨h1, h2⟩ := hs.notMem_crossing hU hV
  have hb : ∀ {i j : ℕ} {x y}, C.beta x = C.beta t → C.beta y = C.beta e →
      (turn M ^ i) x ∉ crossing ((turn M ^ j) y) ∧ (turn M ^ j) y ∉ crossing ((turn M ^ i) x) :=
    fun {i j x y} hx hy => by
      have h3 : C.beta ((turn M ^ i) x) ≠ C.beta ((turn M ^ j) y) := by
        rw [beta_turn_pow, beta_turn_pow, hx, hy]
        exact hs.beta_ne
      exact ⟨notMem_crossing_of_beta h3, notMem_crossing_of_beta h3.symm⟩
  refine ⟨(hXY.mem (x := (turn M ^ k) (M.sB t)) (by simp) ?_).1,
    (hXY.symm.mem (x := (turn M ^ l) t) (by simp) ?_).1,
    (hXY.mem (x := (turn M ^ l) (M.sB e)) (by simp) ?_).1⟩
  all_goals simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  · exact ⟨h1, (hb (C.beta_sB t) rfl).1⟩
  · exact ⟨fun h => h1 (mem_crossing_comm.1 h), (hb rfl (C.beta_sB e)).1⟩
  · exact ⟨(hb rfl (C.beta_sB e)).2, fun h => h2 (mem_crossing_comm.1 h)⟩

/-- The ends of a row are points of the generators. -/
theorem mem_shell (hXY : Differ X Y [(turn M ^ k) (M.sB t)] [(turn M ^ l) t]) :
    (turn M ^ k) (M.sB t) ∈ X ∧ (turn M ^ l) t ∈ Y := by
  have h1 := (hs.notMem_crossing hU hV).1
  exact ⟨(hXY.mem (by simp) (by simpa using h1)).1,
    (hXY.symm.mem (by simp) (by simpa using fun h => h1 (mem_crossing_comm.1 h))).1⟩

end

open Classical in
/-- **The number of domains that contain the square.** -/
theorem ncard_rigid (hsign : dartSign e = -1) (hX : IsTuple C X) (hY : IsTuple C Y) {σ : Type}
    {z : σ → M.Dart} (hz : ∀ j, z j ∉ C.free) (f : σ → ℤ) {c : ℤ} (hc : c ≤ 4) :
    {v ∈ rigid C.free z f c X Y | v t ≠ 0}.ncard =
      if (f = 0 ∧ c = 4) ∧ (RowJoins t e X Y ∨ ShellJoins t e X Y) then 1 else 0 := by
  have hm : ∃ i : ℤ, M.marked ((turn M ^ i) t) := by
    obtain ⟨i, hi⟩ := (exists_marked_pow hs.marked_side_src).2
    exact ⟨i, by rwa [zpow_natCast, ← M.sB_sB t]⟩
  refine ncard_eq_ite ?_ ⟨?_, ?_⟩
  · rintro v ⟨⟨hv, -, hw⟩, hvt⟩ w ⟨⟨hv', -, hw'⟩, hwt⟩
    obtain ⟨-, k, l, hU, hV, h⟩ := hs.exists_row_or_shell hsign hv hX hY (hw.trans_le hc) hvt
    obtain ⟨-, k', l', hU', hV', h'⟩ := hs.exists_row_or_shell hsign hv' hX hY (hw'.trans_le hc) hwt
    have key : (turn M ^ k) (M.sB t) ∈ X → (turn M ^ l) t ∈ Y → (turn M ^ k') (M.sB t) ∈ X →
        (turn M ^ l') t ∈ Y → k = k' ∧ l = l' := fun h1 h2 h3 h4 =>
      ⟨hX.eq_of_turn_pow_mem hs.marked_side_src hU hU' h1 h3, hY.eq_of_turn_pow_mem hm hV hV' h2 h4⟩
    rcases h with ⟨h, rfl⟩ | ⟨rfl, -, h, hq, rfl⟩ <;>
      rcases h' with ⟨h', rfl⟩ | ⟨rfl, -, h', hq', rfl⟩
    · obtain ⟨h1, h2, -⟩ := hs.mem_row hU hV h
      obtain ⟨h3, h4, -⟩ := hs.mem_row hU' hV' h'
      obtain ⟨rfl, rfl⟩ := key h1 h2 h3 h4
      rfl
    · obtain ⟨h1, h2, h5⟩ := hs.mem_row hU hV h
      obtain ⟨h3, h4⟩ := hs.mem_shell hU' hV' h'
      obtain ⟨rfl, rfl⟩ := key h1 h2 h3 h4
      exact absurd h5 (hq' _ le_rfl).2
    · obtain ⟨h1, h2⟩ := hs.mem_shell hU hV h
      obtain ⟨h3, h4, h5⟩ := hs.mem_row hU' hV' h'
      obtain ⟨rfl, rfl⟩ := key h1 h2 h3 h4
      exact absurd h5 (hq _ le_rfl).2
    · obtain ⟨h1, h2⟩ := hs.mem_shell hU hV h
      obtain ⟨h3, h4⟩ := hs.mem_shell hU' hV' h'
      obtain ⟨rfl, -⟩ := key h1 h2 h3 h4
      rfl
  · rintro ⟨v, ⟨hv, hf, hw⟩, hvt⟩
    obtain ⟨hw4, k, l, hU, hV, h⟩ := hs.exists_row_or_shell hsign hv hX hY (hw.trans_le hc) hvt
    obtain ⟨b1, b2, -⟩ := hs.isBand_row hU hV
    have h0 : ∀ d, d ∉ C.free → row (back l (M.sB t)) (k + l + 1) d = 0 := fun d hd => by
      rw [row, Pi.add_apply, b1.eq_zero (.inr hd), b2.eq_zero (.inr hd), add_zero]
    rcases h with ⟨h, rfl⟩ | ⟨rfl, hW, h, hq, rfl⟩
    · exact ⟨⟨funext fun j => by rw [← hf, h0 _ (hz j)]; rfl, hw.symm.trans hw4⟩,
        .inl ⟨k, l, hU, hV, h⟩⟩
    · refine ⟨⟨funext fun j => ?_, hw.symm.trans hw4⟩, .inr ⟨k, hU, hV, hW, h, hq⟩⟩
      rw [← hf, shell, Pi.add_apply, two_mul, h0 _ (hz j), ← two_mul,
        (hs.isBand_tip hW).eq_zero (.inr (hz j))]
      rfl
  · rintro ⟨⟨rfl, rfl⟩, ⟨k, l, hU, hV, h⟩ | ⟨k, hU, hV, hW, h, hq⟩⟩
    exacts [⟨_, hs.row_mem hsign hU hV h hX hY hz⟩, ⟨_, hs.shell_mem hsign hU hV hW h hq hX hY hz⟩]

end IsTipSite

end FurtherProofs.BorderedSlides
