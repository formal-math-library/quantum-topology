import Canon.Lemmas.Soergel.Symmetrizer.HMMoves
import Canon.Lemmas.Soergel.Symmetrizer.HMRules.Unlink
import Canon.Lemmas.Soergel.TwoStrandUnknot

/-!
# The triply graded homology of the two-cable of the trefoil with a symmetrizer

The two-cable of `σ ^ 3` with the symmetrizer on its first two strands reduces, by absorption,
conjugation, the Markov move and two steps of growth, to symmetrizers alone. In Hochschild degree
zero this gives the series `(t + q t⁻² + q t⁻¹ + q² t⁻³) / (1 - q)`.

## Main results

* `Soergel.KFamily.finrank_trefoilTwo_zero`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer Garside Braid.BraidGroup

variable {k : Type} [CommRing k]

namespace Symmetrizer

section Words

variable {G : Type*} [Group G] {a b c : G}

/-- The braid relations move a crossing through the crossing of two blocks of two strands. -/
theorem mul_blockTwo (hab : a * b * a = b * a * b) (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    a * (b * a * c * b) = b * a * c * b * c ∧ c * (b * a * c * b) = b * a * c * b * a := by
  constructor
  · calc a * (b * a * c * b) = a * b * a * (c * b) := by simp only [mul_assoc]
      _ = b * a * (b * c * b) := by rw [hab]; simp only [mul_assoc]
      _ = b * a * (c * b * c) := by rw [hbc]
      _ = b * a * c * b * c := by simp only [mul_assoc]
  · calc c * (b * a * c * b) = c * b * (a * c) * b := by simp only [mul_assoc]
      _ = c * b * c * (a * b) := by rw [hac]; simp only [mul_assoc]
      _ = b * c * (b * a * b) := by rw [← hbc]; simp only [mul_assoc]
      _ = b * c * a * b * a := by rw [← hab]; simp only [mul_assoc]
      _ = b * a * c * b * a := by rw [mul_assoc b c a, ← hac]; simp only [mul_assoc]

/-- A crossing of the first two strands commutes with the third strand wrapped around them. -/
theorem mul_wrapTwo (hab : a * b * a = b * a * b) :
    a * (b * a * a * b) = b * a * a * b * a :=
  calc a * (b * a * a * b) = a * b * a * (a * b) := by simp only [mul_assoc]
    _ = b * a * (b * a * b) := by rw [hab]; simp only [mul_assoc]
    _ = b * a * a * b * a := by rw [← hab]; simp only [mul_assoc]

/-- Two crossings of blocks of two strands as two wrappings. -/
theorem blockTwo_mul_blockTwo (hab : a * b * a = b * a * b) (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    b * a * c * b * (b * a * c * b) * c = b * a * a * b * c * (b * a * a * b) :=
  calc b * a * c * b * (b * a * c * b) * c
      = b * a * c * b * b * a * (c * b * c) := by simp only [mul_assoc]
    _ = b * a * c * b * (b * a * b) * (c * b) := by rw [← hbc]; simp only [mul_assoc]
    _ = b * a * c * b * (a * b * a) * (c * b) := by rw [hab]
    _ = b * a * c * (b * a * b) * a * (c * b) := by simp only [mul_assoc]
    _ = b * a * (c * a) * b * (a * a * c) * b := by rw [← hab]; simp only [mul_assoc]
    _ = b * a * a * (c * b) * (a * a * c) * b := by rw [← hac]; simp only [mul_assoc]
    _ = b * a * a * (c * b * c) * (a * a * b) := by
        rw [show a * a * c = c * (a * a) by rw [mul_assoc, hac, ← mul_assoc, hac, mul_assoc]]
        simp only [mul_assoc]
    _ = b * a * a * b * c * (b * a * a * b) := by rw [← hbc]; simp only [mul_assoc]

/-- Three crossings of blocks of two strands. -/
theorem blockTwo_cube (hab : a * b * a = b * a * b) (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    a * (b * a * c * b * (b * a * c * b) * (b * a * c * b)) =
      b * a * c * b * (b * a * a * b) * c * (b * a * a * b) := by
  obtain ⟨h1, h2⟩ := mul_blockTwo hab hbc hac
  calc a * (b * a * c * b * (b * a * c * b) * (b * a * c * b))
      = a * (b * a * c * b) * (b * a * c * b) * (b * a * c * b) := by simp only [mul_assoc]
    _ = b * a * c * b * c * (b * a * c * b) * (b * a * c * b) := by rw [h1]
    _ = b * a * c * b * (c * (b * a * c * b)) * (b * a * c * b) := by simp only [mul_assoc]
    _ = b * a * c * b * (b * a * c * b * a) * (b * a * c * b) := by rw [h2]
    _ = b * a * c * b * (b * a * c * b) * (a * (b * a * c * b)) := by simp only [mul_assoc]
    _ = b * a * c * b * (b * a * c * b * (b * a * c * b) * c) := by
        rw [h1]; simp only [mul_assoc]
    _ = b * a * c * b * (b * a * a * b) * c * (b * a * a * b) := by
        rw [blockTwo_mul_blockTwo hab hbc hac]; simp only [mul_assoc]

/-- The fourth strand wrapped around the first three. -/
theorem mul_wrapThree (hbc : b * c * b = c * b * c) (hac : a * c = c * a) :
    b * (c * (b * (b * a * a * b) * c)) = c * (c * (b * a * a * b) * c) * b :=
  calc b * (c * (b * (b * a * a * b) * c)) = b * c * b * (b * a * a * b * c) := by
        simp only [mul_assoc]
    _ = c * b * c * (b * a * a * b * c) := by rw [hbc]
    _ = c * (b * c * b) * (a * a * b * c) := by simp only [mul_assoc]
    _ = c * c * b * (c * a) * a * b * c := by rw [hbc]; simp only [mul_assoc]
    _ = c * c * b * (a * c) * a * b * c := by rw [hac]
    _ = c * c * b * a * (c * a) * b * c := by simp only [mul_assoc]
    _ = c * c * b * a * a * (c * b * c) := by rw [← hac]; simp only [mul_assoc]
    _ = c * (c * (b * a * a * b) * c) * b := by rw [← hbc]; simp only [mul_assoc]

end Words

end Symmetrizer

namespace KFamily

variable (fam : KFamily k)

/-- Absorption on the left. -/
theorem sim_hmComplex_prepend (l N : ℕ) (h : l ≤ N) (g u : List (ℕ × Bool))
    (hg : ∀ x ∈ g, x.1 + 1 < l) :
    HHH.Sim (fam.hmComplex l N (g ++ u)) (fam.hmComplex l N u) := by
  have h1 := fam.sim_hmComplex_of_evalWord_eq l N (u := g ++ u)
    (u' := g ++ (u ++ g) ++ Symmetrizer.inv g) (by simp [evalWord_invWord])
  exact (h1.trans (fam.hmMoves_conj l N h g (u ++ g) fun x hx => by have := hg x hx; omega)).trans
    (fam.hmMoves_absorb l N h u g hg)

/-- The ranks, in Hochschild degree zero, of the symmetrizer alone. -/
def symmetrizerRank (l : ℕ) (i b : ℤ) : ℕ :=
  if b = (l : ℤ) * (l - 1) ∧ -((l : ℤ) * (l - 1)) ≤ i ∧ Even i then 1 else 0

/-- The triply graded homology of the symmetrizer on all of `m + 1` strands in Hochschild degree
zero. -/
theorem isEvenFree_hmComplex_self [Nontrivial k] (m : ℕ) :
    HHH.IsEvenFree (fam.hmComplex (m + 1) (m + 1) []) ∧
      (∀ i j b : ℤ, j < 0 →
        Module.finrank k (HHH (fam.hmComplex (m + 1) (m + 1) []) i j b) = 0) ∧
      ∀ i b : ℤ, Module.finrank k (HHH (fam.hmComplex (m + 1) (m + 1) []) i 0 b) =
        symmetrizerRank (m + 1) i b := by
  induction m with
  | zero =>
    have s := (fam.hmMoves_one 1 le_rfl []).trans (fam.sim_hmComplex_zero_nil 1)
    refine ⟨s.isEvenFree (HHH.isEvenFree_regular k 1), fun i j b hj => ?_, fun i b => ?_⟩
    · rw [s.finrank_eq, TwoStrand.finrank_HHH_regular_one_eq, if_neg]
      omega
    · rw [s.finrank_eq, TwoStrand.finrank_HHH_regular_one_eq, symmetrizerRank]
      refine if_congr ?_ rfl rfl
      simp only [Nat.zero_add, Nat.cast_one, true_or, true_and, mul_zero, add_zero, neg_zero,
        sub_self]
  | succ m ih =>
    obtain ⟨hE, hneg, hzero⟩ := ih
    have hs : shiftWord 1 ([] : List (ℕ × Bool)) = [] := rfl
    obtain ⟨hE', hr⟩ := fam.hmMoves_shift (m + 1) (m + 1) (by omega) le_rfl [] (by simp) hE
    rw [hs] at hE' hr
    refine ⟨hE', fun i j b hj => ?_, fun i b => ?_⟩
    · rw [hr, hneg _ _ _ hj, hneg _ _ _ (by omega)]
    · rw [hr, hneg (i + 2) (0 - 1) b (by omega), hzero, add_zero, symmetrizerRank, symmetrizerRank]
      refine if_congr ?_ rfl rfl
      push_cast
      have he : Even (i + 2 * ((m : ℤ) + 1)) ↔ Even i := by simp [Int.even_add]
      rw [he]
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, h3⟩⟩
      all_goals nlinarith

/-- The word of a crossing of two blocks of two strands. -/
def blockTwoWord : List (ℕ × Bool) :=
  [(1, true), (0, true), (2, true), (1, true)]

/-- The word of the third strand wrapped around the first two. -/
def wrapTwoWord : List (ℕ × Bool) :=
  [(1, true), (0, true), (0, true), (1, true)]

/-- The word of the two-cable of `σ ^ 3` on two strands. -/
def trefoilTwoWord : List (ℕ × Bool) :=
  blockTwoWord ++ blockTwoWord ++ blockTwoWord

/-- The braid relations on four strands. -/
theorem σNat_four_rel :
    (σNat 4 0 * σNat 4 1 * σNat 4 0 = σNat 4 1 * σNat 4 0 * σNat 4 1) ∧
      (σNat 4 1 * σNat 4 2 * σNat 4 1 = σNat 4 2 * σNat 4 1 * σNat 4 2) ∧
        σNat 4 0 * σNat 4 2 = σNat 4 2 * σNat 4 0 :=
  ⟨(σNat_rel 4).braid 0 (by norm_num), (σNat_rel 4).braid 1 (by norm_num),
    (σNat_rel 4).comm 0 2 le_rfl (by norm_num)⟩

/-- The crossing of two blocks, with the symmetrizer on two and on three of the strands, reduces
to the symmetrizer alone. -/
theorem sim_hmComplex_blockTwoWord :
    HHH.Sim (fam.hmComplex 2 4 blockTwoWord) (fam.hmComplex 2 2 []) ∧
      HHH.Sim (fam.hmComplex 3 4 blockTwoWord) (fam.hmComplex 3 3 []) := by
  have h21 : HHH.Sim (fam.hmComplex 2 4 blockTwoWord)
      (fam.hmComplex 2 3 [(1, true), (0, true), (1, true)]) :=
    fam.hmMoves_free 2 3 (by omega) (by omega) [(1, true), (0, true)] [(1, true)] (by decide)
      (by decide)
  have h31 : HHH.Sim (fam.hmComplex 3 4 blockTwoWord)
      (fam.hmComplex 3 3 [(1, true), (0, true), (1, true)]) :=
    fam.hmMoves_free 3 3 (by omega) (by omega) [(1, true), (0, true)] [(1, true)] (by decide)
      (by decide)
  refine ⟨h21.trans ?_, h31.trans (fam.hmMoves_absorb 3 3 le_rfl [] _ (by decide))⟩
  have h22 := fam.sim_hmComplex_of_evalWord_eq 2 3 (u := [(1, true), (0, true), (1, true)])
    (u' := [(0, true)] ++ ([(1, true)] ++ [(0, true)]))
    (by simpa [mul_assoc] using ((σNat_rel 3).braid 0 (by norm_num)).symm)
  exact (h22.trans ((fam.sim_hmComplex_prepend 2 3 (by omega) _ _ (by decide)).trans
    (fam.hmMoves_absorb 2 3 (by omega) [(1, true)] _ (by decide)))).trans
    (fam.hmMoves_free 2 2 le_rfl (by omega) [] [] (by decide) (by decide))

/-- The last crossing, with the symmetrizer on three and on four strands, is absorbed or removed
by the Markov move. -/
theorem sim_hmComplex_lastLetter :
    HHH.Sim (fam.hmComplex 3 4 [(2, true)]) (fam.hmComplex 3 3 []) ∧
      HHH.Sim (fam.hmComplex 4 4 [(2, true)]) (fam.hmComplex 4 4 []) :=
  ⟨fam.hmMoves_free 3 3 le_rfl (by omega) [] [] (by decide) (by decide),
    fam.hmMoves_absorb 4 4 le_rfl [] _ (by decide)⟩

/-- The branch with three strands in the block. -/
theorem sim_hmComplex_three_branch :
    HHH.Sim (fam.hmComplex 3 4 (blockTwoWord ++ wrapTwoWord ++ [(2, true)]))
      (fam.hmComplex 3 4 ([(2, true)] ++ fallingNat 0 3 true ++ risingNat 0 3 true)) := by
  obtain ⟨hab, hbc, hac⟩ := σNat_four_rel
  have h1 : HHH.Sim (fam.hmComplex 3 4 (blockTwoWord ++ wrapTwoWord ++ [(2, true)]))
      (fam.hmComplex 3 4 ([(2, true), (1, true)] ++ wrapTwoWord ++ [(2, true)])) :=
    fam.sim_hmComplex_prepend 3 4 (by omega) [(1, true), (0, true)] _ (by decide)
  have h2 : HHH.Sim (fam.hmComplex 3 4 ([(2, true), (1, true)] ++ wrapTwoWord ++ [(2, true)]))
      (fam.hmComplex 3 4 ([(1, true)] ++ ([(2, true), (1, true)] ++ wrapTwoWord ++ [(2, true)]))) :=
    (fam.sim_hmComplex_prepend 3 4 (by omega) [(1, true)] _ (by decide)).symm
  have h3 := fam.sim_hmComplex_of_evalWord_eq 3 4
    (u := [(1, true)] ++ ([(2, true), (1, true)] ++ wrapTwoWord ++ [(2, true)]))
    (u' := [(2, true)] ++ fallingNat 0 3 true ++ risingNat 0 3 true ++ [(1, true)])
    (by simpa [wrapTwoWord, fallingNat, risingNat, List.range_succ, mul_assoc] using
      mul_wrapThree hbc hac)
  exact ((h1.trans h2).trans h3).trans (fam.hmMoves_absorb 3 4 (by omega) _ _ (by decide))

/-- The branch with two strands in the block. -/
theorem sim_hmComplex_two_branch :
    HHH.Sim (fam.hmComplex 2 4 (blockTwoWord ++ wrapTwoWord ++ [(2, true)]))
      (fam.hmComplex 2 4 (blockTwoWord ++ fallingNat 0 2 true ++ risingNat 0 2 true)) := by
  obtain ⟨hab, hbc, hac⟩ := σNat_four_rel
  have h1 := (fam.hmMoves_conj 2 4 (by omega) [(2, true)]
    (blockTwoWord ++ wrapTwoWord ++ [(2, true)]) (by decide)).symm
  have h2 := fam.sim_hmComplex_of_evalWord_eq 2 4
    (u := [(2, true)] ++ (blockTwoWord ++ wrapTwoWord ++ [(2, true)]) ++
      Symmetrizer.inv [(2, true)])
    (u' := blockTwoWord ++ fallingNat 0 2 true ++ risingNat 0 2 true ++ [(0, true)])
    (by
      have h := congrArg (fun x => x * (σNat 4 1 * σNat 4 0 * σNat 4 0 * σNat 4 1))
        (mul_blockTwo hab hbc hac).2
      simp only [mul_assoc _ (σNat 4 0) (σNat 4 1 * σNat 4 0 * σNat 4 0 * σNat 4 1)] at h
      rw [mul_wrapTwo hab] at h
      simpa [blockTwoWord, wrapTwoWord, evalWord_invWord, fallingNat, risingNat, List.range_succ,
        mul_assoc] using h)
  exact (h1.trans h2).trans (fam.hmMoves_absorb 2 4 (by omega) _ _ (by decide))

/-- The two-cable of the trefoil as the growth of the word before the last wrapping. -/
theorem sim_hmComplex_trefoilTwoWord :
    HHH.Sim (fam.hmComplex 2 4 trefoilTwoWord)
      (fam.hmComplex 2 4 (blockTwoWord ++ wrapTwoWord ++ [(2, true)] ++
        fallingNat 0 2 true ++ risingNat 0 2 true)) := by
  obtain ⟨hab, hbc, hac⟩ := σNat_four_rel
  refine (fam.sim_hmComplex_prepend 2 4 (by omega) [(0, true)] _ (by decide)).symm.trans
    (fam.sim_hmComplex_of_evalWord_eq 2 4 ?_)
  simpa [trefoilTwoWord, blockTwoWord, wrapTwoWord, fallingNat, risingNat, List.range_succ,
    mul_assoc] using blockTwo_cube hab hbc hac

/-- **The two-cable of the trefoil with a symmetrizer**, in Hochschild degree zero: the series
`(t + q t⁻² + q t⁻¹ + q² t⁻³) / (1 - q)`. -/
theorem finrank_trefoilTwo_zero [Nontrivial k] :
    HHH.IsEvenFree (fam.hmComplex 2 4 trefoilTwoWord) ∧
      ∀ i b : ℤ, Module.finrank k (HHH (fam.hmComplex 2 4 trefoilTwoWord) i 0 b) =
        symmetrizerRank 4 (i - 10) (b + 10) + symmetrizerRank 3 (i - 12) (b + 10) +
          (symmetrizerRank 3 (i - 10) (b + 8) + symmetrizerRank 2 (i - 12) (b + 8)) := by
  obtain ⟨hE2, -, hr2⟩ := fam.isEvenFree_hmComplex_self 1
  obtain ⟨hE3, -, hr3⟩ := fam.isEvenFree_hmComplex_self 2
  obtain ⟨hE4, -, hr4⟩ := fam.isEvenFree_hmComplex_self 3
  obtain ⟨sB2, sB3⟩ := fam.sim_hmComplex_blockTwoWord
  obtain ⟨sc3, sc4⟩ := fam.sim_hmComplex_lastLetter
  -- the branch with two strands in the block
  obtain ⟨hA, hrA⟩ := fam.hmMoves_grow 2 4 (by omega) (by omega) blockTwoWord
    (sB2.isEvenFree hE2) (sB3.isEvenFree hE3)
  -- the branch with three strands in the block
  obtain ⟨hB, hrB⟩ := fam.hmMoves_grow 3 4 (by omega) le_rfl [(2, true)]
    (sc3.isEvenFree hE3) (sc4.isEvenFree hE4)
  have sA := fam.sim_hmComplex_two_branch
  have sB := fam.sim_hmComplex_three_branch
  obtain ⟨hE, hr⟩ := fam.hmMoves_grow 2 4 (by omega) (by omega)
    (blockTwoWord ++ wrapTwoWord ++ [(2, true)]) (sA.isEvenFree hA) (sB.isEvenFree hB)
  have s := fam.sim_hmComplex_trefoilTwoWord
  refine ⟨s.isEvenFree hE, fun i b => ?_⟩
  rw [s.finrank_eq, hr, sA.finrank_eq, sB.finrank_eq, hrA, hrB, sB2.finrank_eq, sB3.finrank_eq,
    sc3.finrank_eq, sc4.finrank_eq, hr2, hr3, hr3, hr4]
  ring_nf

end KFamily

end Soergel
