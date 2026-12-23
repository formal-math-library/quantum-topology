import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.BasicMoves
import Canon.Lemmas.BorderedKnot.Invariance.WordPairing
import Canon.Lemmas.TemperleyLieb.PairSum
import Canon.Lemmas.TemperleyLieb.StackLaws

/-!
# The minimum of a sliced diagram is the cup

The proofs about bordered knot algebras read a sliced diagram from the top down as a word of pieces.
The piece `BorderedKnot.Piece.cup c` is a minimum at the points `c` and `c + 1` of the line above
it, numbered from `1`.  The official cup is the Temperley–Lieb diagram `BarNatan.cupDiagram`.

## Main results

* `isLinePairing_cup`, `loops_cup`: below the minimum, the points of a line are paired as by the
  official cup diagram with the pairing above stacked on it, and a circle closes in both or in none.
-/

open Sum TemperleyLiebB

namespace Published2.Links.BorderedCup

/-- The function `f` on the points `1, …, m` of a line is the pairing `σ` of the bottom points of a
strip without top points. -/
def IsLinePairing {m : ℕ} (f : ℕ → ℕ) (σ : Fin m ⊕ Fin 0 → Fin m ⊕ Fin 0) : Prop :=
  ∀ i j : Fin m, σ (inl i) = inl j → f (i + 1) = j + 1

variable {n c : ℕ}

/-- The cup diagram below a pairing, in terms of the pairing: the two points are joined, and a loop
closes when they were a pair. -/
theorem exists_stack_cup (hc : 1 ≤ c) (hcn : c < n + 2) (D : Diagram (n + 2) 0) :
    ∃ g : Fin n → Fin n,
      (∀ i, (stack (BarNatan.cupDiagram (n + 2) (c - 1) (by omega)).1 D.1).1 (inl i) = inl (g i)) ∧
      (∀ i, (inl (skipTwo (c - 1) (g i)) : Fin (n + 2) ⊕ Fin 0) =
        splice D.1 (inl ⟨c - 1, by omega⟩) (inl ⟨c - 1 + 1, by omega⟩)
          (inl (skipTwo (c - 1) i))) ∧
      (stack (BarNatan.cupDiagram (n + 2) (c - 1) (by omega)).1 D.1).2 =
        if D.1 (inl ⟨c - 1, by omega⟩) = inl ⟨c - 1 + 1, by omega⟩ then 1 else 0 := by
  have hflip : flipPartner (flipPartner D.1) = D.1 := funext fun x => by simp [flipPartner]
  have hD := isPairing_flipPartner (Diagram.isPairing D)
  have hj : c - 1 ≤ n := by omega
  obtain ⟨g, hg, hs⟩ := exists_stack_capAtPartner hj hD
  obtain ⟨h2, h1⟩ := stack_flipPartner hD (isPairing_capAtPartner hj)
  rw [hflip, hs] at h1 h2
  have hcup : (BarNatan.cupDiagram (n + 2) (c - 1) (by omega)).1 =
      flipPartner (capAtPartner (c - 1) hj) := rfl
  have hswap : ∀ (x y : Fin 0 ⊕ Fin (n + 2)), x.swap = y.swap ↔ x = y :=
    fun x y => (Equiv.sumComm _ _).apply_eq_iff_eq
  have hg' : ∀ i, ∃ i', g (inr i) = inr i' := fun i => by
    rcases h : g (inr i) with a | a
    · exact a.elim0
    · exact ⟨a, rfl⟩
  choose g' hg' using hg'
  refine ⟨g', fun i => ?_, fun i => ?_, ?_⟩
  · rw [hcup, h1]
    simp [flipPartner, hg']
  · have h := congrArg Sum.swap (hg (inr i))
    rw [hg'] at h
    exact h.trans (splice_apply_of_injective (e := Sum.swap) (σ' := D.1)
      (Equiv.sumComm _ _).injective (fun w => by simp [flipPartner]) _ _ _).symm
  · rw [hcup, h2]
    refine if_congr ?_ rfl rfl
    rw [← hswap]
    simp [flipPartner]

/-- **A minimum acts on pairings as the official cup diagram.**  If `f` is the pairing `D` of the
`n + 2` points above the minimum at `c`, the pairing of the `n` points below it is that of the cup
diagram with `D` stacked on it, for every such pairing and every place of the minimum. -/
theorem isLinePairing_cup (hc : 1 ≤ c) (hcn : c < n + 2) (D : Diagram (n + 2) 0) {f : ℕ → ℕ}
    (hf : IsLinePairing f D.1) :
    IsLinePairing ((BorderedKnot.Piece.cup c).pairingBelow f)
      (stack (BarNatan.cupDiagram (n + 2) (c - 1) (by omega)).1 D.1).1 := by
  obtain ⟨g, hg, hs, -⟩ := exists_stack_cup hc hcn D
  intro (i : Fin n) (i' : Fin n) hi
  obtain rfl : g i = i' := inl_injective ((hg i).symm.trans hi)
  have hall : ∀ t, ∃ u, D.1 (inl t) = inl u := fun t => by
    rcases h : D.1 (inl t) with a | a
    · exact ⟨a, rfl⟩
    · exact a.elim0
  choose u hu using hall
  have hfu : ∀ t : Fin (n + 2), f (t + 1) = u t + 1 := fun t => hf t (u t) (hu t)
  have hup : ∀ k : Fin n, BorderedKnot.shiftUp c (k + 1) = (skipTwo (c - 1) k : ℕ) + 1 := fun k => by
    rw [skipTwo_val, BorderedKnot.shiftUp]
    split_ifs <;> omega
  have hdrop : ∀ k : Fin n, BorderedKnot.dropEnds c ((skipTwo (c - 1) k : ℕ) + 1) = k + 1 :=
    fun k => by
      rw [skipTwo_val, BorderedKnot.dropEnds]
      split_ifs <;> omega
  have h1 := hfu ⟨c - 1, by omega⟩
  have h2 := hfu ⟨c - 1 + 1, by omega⟩
  have h3 := hs i
  have e1 : c - 1 + 1 = c := by omega
  simp only [e1] at h1 h2
  have hne1 : skipTwo (c - 1) i ≠ ⟨c - 1, by omega⟩ := fun e =>
    skipTwo_ne_left (c - 1) i (congrArg Fin.val e)
  have hne2 : skipTwo (c - 1) i ≠ ⟨c - 1 + 1, by omega⟩ := fun e =>
    skipTwo_ne_right (c - 1) i (congrArg Fin.val e)
  simp only [splice, hu, inl.injEq, hne1, hne2, or_self, if_false] at h3
  refine Eq.trans ?_ (hdrop (g i))
  rw [BorderedKnot.Piece.pairingBelow, BorderedKnot.minimumPairing, hup, hfu]
  congr 1
  have hv : ∀ (t : Fin (n + 2)) (k : ℕ) (hk : k < n + 2), t = ⟨k, hk⟩ ↔ (t : ℕ) + 1 = k + 1 :=
    fun t k hk => by rw [Fin.ext_iff]; simp
  simp only [hv, e1] at h3
  split_ifs at h3 ⊢ with h4 h5
  · rw [inl_injective h3, h2]
  · rw [inl_injective h3, h1]
  · rw [inl_injective h3]

/-- No circle closes at a minimum exactly when none closes between the official cup diagram and the
pairing stacked on it. -/
theorem loops_cup (hc : 1 ≤ c) (hcn : c < n + 2) (D : Diagram (n + 2) 0) {f : ℕ → ℕ}
    (hf : IsLinePairing f D.1) :
    (stack (BarNatan.cupDiagram (n + 2) (c - 1) (by omega)).1 D.1).2 = 0 ↔
      BorderedKnot.IsCircleFree f [BorderedKnot.Piece.cup c] := by
  obtain ⟨g, -, -, h⟩ := exists_stack_cup hc hcn D
  have e1 : c - 1 + 1 = c := by omega
  obtain ⟨u, hu⟩ : ∃ u, D.1 (inl ⟨c - 1, by omega⟩) = inl u := by
    rcases h : D.1 (inl ⟨c - 1, by omega⟩) with a | a
    · exact ⟨a, rfl⟩
    · exact a.elim0
  have h1 : f c = u + 1 := by simpa only [e1] using hf _ _ hu
  simp [h, hu, Fin.ext_iff, e1, BorderedKnot.IsCircleFree, h1]

end Published2.Links.BorderedCup
