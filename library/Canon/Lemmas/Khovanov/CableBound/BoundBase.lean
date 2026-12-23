/-
The cube of the five-crossing diagram in its highest degree.
-/
import Canon.Lemmas.Khovanov.CableBound.Vanishing

/-!
# The five-crossing diagram in the highest degree

In the degree `5` the rank of a cube drawn by the diagram without curls and copies is at most one
in each of the quantum degrees `9` and `13` and zero in the others: at two crossings only one
smoothing reaches this degree, and what is left is a circle with curls.

## Main results

* `KhovanovB.PlatWord.rank_around_one_le`
-/

namespace KhovanovB

open PermCube

namespace PlatWord

/-- The empty word draws one generator, in the degree `(0, 0)`. -/
theorem rank_nil_le {n : ℕ} {C : PermCube n} (hC : C.Draws []) (i k : ℤ) :
    C.rank i k ≤ if i = 0 ∧ k = 0 then 1 else 0 := by
  obtain ⟨N, hN, hmem, -⟩ := hC.exists_reading
  obtain ⟨rfl, -, -⟩ := hN
  have : IsEmpty C.Pt := ⟨fun x => by simpa using hmem x⟩
  obtain rfl : n = 0 := by
    by_contra hn
    exact IsEmpty.false (C.mark (⟨0, Nat.pos_of_ne_zero hn⟩, false))
  have hC₀ : ∀ s, IsEmpty (C.Circle s) := fun s => ⟨Quotient.ind isEmptyElim⟩
  have hdeg : ∀ x : C.Gen, C.deg x = (0, 0) := fun x => by
    have : IsEmpty (C.Circle x.1) := hC₀ x.1
    simp [deg, height]
  split
  · have : Subsingleton C.Gen := ⟨fun x y => by
      obtain ⟨s, l⟩ := x
      obtain ⟨s', l'⟩ := y
      obtain rfl : s = s' := Subsingleton.elim _ _
      exact congrArg _ (funext fun a => (hC₀ s).elim a)⟩
    calc C.rank i k ≤ Module.finrank (ZMod 2) (C.Gen → ZMod 2) :=
          (Submodule.finrank_quotient_le _).trans (Submodule.finrank_le _)
      _ ≤ 1 := by rw [Module.finrank_pi]; exact Fintype.card_le_one_iff_subsingleton.2 this
  · next h =>
    rw [C.rank_eq_zero fun x hx => h ?_]
    rw [hdeg x, Prod.mk.injEq] at hx
    exact ⟨hx.1.symm, hx.2.symm⟩

/-- A bound for the ranks of all cubes drawn by a word in one degree. -/
def RankLE (w : List Piece) (i : ℤ) (b : ℤ → ℕ) : Prop :=
  ∀ (n : ℕ) (C : PermCube n), C.Draws w → ∀ k, C.rank i k ≤ b k

theorem Moves.rankLE {p q : List Piece} {d : ℤ × ℤ} (h : Moves p q d) (u v : List Piece)
    {a : List Piece} (ha : a = u ++ p ++ v) {i : ℤ} (b : ℤ → ℕ) {b' : ℤ → ℕ}
    (hb : ∀ k, b (k + d.2) ≤ b' k) (hq : RankLE (u ++ q ++ v) (i + d.1) b) : RankLE a i b' :=
  fun n C hC k => by
    obtain ⟨n', C', hC', e⟩ := h u v n C (ha ▸ hC)
    rw [e]
    exact (hq n' C' hC' _).trans (hb k)

theorem Same.rankLE {p q : List Piece} (h : Same p q) (u v : List Piece) {a : List Piece}
    (ha : a = u ++ p ++ v) {i : ℤ} {b : ℤ → ℕ} (hq : RankLE (u ++ q ++ v) i b) : RankLE a i b :=
  Moves.rankLE h u v ha b (fun k => by simp) (by simpa using hq)

/-- A crossing one of whose smoothings vanishes in the degree. -/
theorem RankLE.of_crossing {u v : List Piece} {i : ℕ} {a : List Piece}
    (ha : a = u ++ [σ i] ++ v) {B h : ℤ} (b : ℤ → ℕ) {b' : ℤ → ℕ}
    (hb : ∀ k, b (k - 1) ≤ b' k) (h₀ : Vanishes (u ++ v) B) (hB : B < h + 1)
    (h₁ : RankLE (u ++ [.valley i, .peak i] ++ v) (h - 1) b) :
    RankLE a h b' := fun n C hC k => by
  obtain ⟨m, D, -, hD, hle⟩ := exists_resolution (v := true) (ha ▸ hC)
  refine (hle h k).trans ?_
  rw [h₀ m (D false) (by simpa [smoothing] using hD false) _ _ hB, Nat.zero_add]
  exact (h₁ m (D true) (hD true) _).trans (hb k)

/-- Two quantum degrees four apart. -/
def pairCount (c k : ℤ) : ℕ := ({c + 2, c - 2} : Multiset ℤ).count k

theorem pairCount_eq (c k : ℤ) :
    pairCount c k = (if k = c + 2 then 1 else 0) + if k = c - 2 then 1 else 0 := by
  simp [pairCount, Multiset.count_cons, Multiset.count_singleton, Nat.add_comm]

theorem pairCount_add {c c' d : ℤ} (h : c' = c - d) (k : ℤ) :
    pairCount c (k + d) ≤ pairCount c' k := by
  subst h
  simp only [pairCount_eq, show k + d = c + 2 ↔ k = c - d + 2 by omega,
    show k + d = c - 2 ↔ k = c - d - 2 by omega]
  exact le_rfl

/-- **The five-crossing diagram in the degree `5`.** -/
theorem rank_around_one_le {n : ℕ} {C : PermCube n} (hC : C.Draws (around 1 [])) (k : ℤ) :
    C.rank 5 k ≤ ({13, 9} : Multiset ℤ).count k := by
  have circle : RankLE [Piece.peak 0, .valley 0] 0 (pairCount 0) := fun n C hC k => by
    obtain ⟨D, hD, hle⟩ := exists_free_circle (w₁ := []) (w₂ := []) (i := 0) hC
    refine (hle 0 k).trans ?_
    rw [pairCount_eq]
    refine add_le_add ((rank_nil_le hD _ _).trans (le_of_eq ?_))
      ((rank_nil_le hD _ _).trans (le_of_eq ?_)) <;>
      simp [sub_eq_zero, add_eq_zero_iff_eq_neg]
  -- the maximum left by the second smoothing meets the curl
  have left : RankLE [Piece.peak 0, .peak 1, σ 0, .valley 2, .peak 2, .valley 1, .valley 0] 1
      (pairCount 3) := by
    refine (same_zigzag_right 1).rankLE [Piece.peak 0, .peak 1, σ 0, .valley 2] [.valley 0] rfl ?_
    refine (same_cross_valley_left (i := 2) (j := 0) le_rfl true).rankLE
      [Piece.peak 0, .peak 1] [.valley 0] rfl ?_
    refine (same_zigzag_left 1).rankLE [Piece.peak 0] [σ 0, .valley 0] rfl ?_
    exact (moves_curl_valley 0 true).rankLE [Piece.peak 0] [] rfl (pairCount 0)
      (pairCount_add rfl) (by simpa [curlShift] using circle)
  have mid : RankLE [Piece.peak 0, .peak 1, σ 0, σ 2, .valley 1, .valley 0] 2 (pairCount 4) :=
    RankLE.of_crossing (u := [Piece.peak 0, .peak 1, σ 0]) (v := [.valley 1, .valley 0]) rfl
      (pairCount 3) (pairCount_add (d := -1) rfl) (B := 1) (vanishes_crossings _) (by norm_num)
      left
  have lower : RankLE ([Piece.peak 0, .peak 1, .peak 3, σ 0, σ 2, σ 4, σ 4] ++
      [.valley 4, .peak 4] ++ [.valley 3, .valley 1, .valley 0]) 4 (pairCount 10) := by
    have curls : Moves [σ 4, σ 4, Piece.valley 4] [.valley 4] (-2, -6) :=
      (((moves_curl_valley 4 true).mid [σ 4] [] rfl rfl).trans (moves_curl_valley 4 true)).of_eq
        (by simp [curlShift])
    refine curls.rankLE [Piece.peak 0, .peak 1, .peak 3, σ 0, σ 2]
      [.peak 4, .valley 3, .valley 1, .valley 0] rfl (pairCount 4) (pairCount_add rfl) ?_
    refine (same_zigzag_right 3).rankLE [Piece.peak 0, .peak 1, .peak 3, σ 0, σ 2, .valley 4]
      [.valley 1, .valley 0] rfl ?_
    refine (same_cross_valley_left (i := 4) (j := 2) le_rfl true).rankLE
      [Piece.peak 0, .peak 1, .peak 3, σ 0] [.valley 1, .valley 0] rfl ?_
    refine (same_cross_valley_left (i := 4) (j := 0) (by omega) true).rankLE
      [Piece.peak 0, .peak 1, .peak 3] [σ 2, .valley 1, .valley 0] rfl ?_
    exact (same_zigzag_left 3).rankLE [Piece.peak 0, .peak 1]
      [σ 0, σ 2, .valley 1, .valley 0] rfl mid
  have full : RankLE (around 1 []) 5 (pairCount 11) :=
    RankLE.of_crossing (u := [Piece.peak 0, .peak 1, .peak 3, σ 0, σ 2, σ 4, σ 4])
      (v := [.valley 3, .valley 1, .valley 0]) rfl (pairCount 10) (pairCount_add (d := -1) rfl)
      (B := 4) (vanishes_crossings _) (by norm_num) lower
  exact full n C hC k

end PlatWord

end KhovanovB
