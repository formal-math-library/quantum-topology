import Canon.Lemmas.LinkPoly.MortonCromwell.Contraction
import Canon.Lemmas.LinkPoly.MortonCromwell.OpenClosure
import Canon.Lemmas.LinkPoly.MortonCromwell.Words

/-!
# The open closures of the two words on one colour

For a word whose permutation is a single cycle only labellings of one colour contribute to a
diagonal entry of the open closure of colours, so the entry is that of the open closure for the
restricted crossing.  For the two words the last strand only meets the middle piece, and closing it
leaves two words on three strands which differ in one letter, a matrix `E` against its conjugate
`S' * E * S`.
-/

namespace LinkPoly.MortonCromwell

open YangBaxter

attribute [local instance] prime_oneHundredOne

/-- A permutation of four positions with one cycle. -/
def IsSingleCycle (σ : Equiv.Perm (Fin 4)) : Prop := ∀ j : Fin 4, ∃ k : Fin 4, (σ ^ k.val) 0 = j

/-- The permutation of `conwayWord` is one cycle. -/
theorem isSingleCycle_conwayWord : IsSingleCycle (wordSwap conwayWord) := by
  unfold IsSingleCycle
  decide +kernel

/-- The permutation of `kinoshitaTerasakaWord` is one cycle. -/
theorem isSingleCycle_kinoshitaTerasakaWord : IsSingleCycle (wordSwap kinoshitaTerasakaWord) := by
  unfold IsSingleCycle
  decide +kernel

/-- **The open closure of colours on one colour.** If the vectors numbered `o, …, o + n - 1` are
the vectors of one colour, on which the crossing restricts to `S`, then the diagonal entry of the
open closure of a word with one cycle at such a vector is that of the open closure for `S`. -/
theorem colourOpen_apply_emb {o n c : ℕ} (ho : o + n ≤ 64)
    (hcol : ∀ x : Fin 64, colourIndex x.val = c ↔ o ≤ x.val ∧ x.val < o + n)
    {S S' : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)}
    (hS : Restricts (colourEmb o n ho) colourCrossing S)
    (hS' : Restricts (colourEmb o n ho) colourCrossingInv S') {w : List (Fin (4 - 1) × Bool)}
    (hw : IsSingleCycle (wordSwap w)) (a : Fin n) :
    colourOpen w (colourEmb o n ho a) (colourEmb o n ho a) =
      oneTangle S S' (Matrix.diagonal fun x : Fin n => (colourWeight (o + x.val) : ZMod 101)) 4 w a
        a := by
  set e := colourEmb o n ho
  rw [colourOpen, oneTangle_diagonal, oneTangle_diagonal]
  symm
  refine Fintype.sum_of_injective (fun r => e ∘ r)
    (fun r r' h => funext fun j => colourEmb_injective o n ho (congrFun h j)) _ _ ?_ fun r => ?_
  · intro r hr
    by_contra hne
    have hW := colour_of_wordMatrix swapsColour_colourCrossing swapsColour_colourCrossingInv
      (right_ne_zero_of_mul hne)
    have hconst : ∀ k : ℕ, colourIndex ((Fin.cons (e a) r : Fin 4 → Fin 64)
        ((wordSwap w ^ k) 0)).val = c := by
      intro k
      induction k with
      | zero =>
        have h0 := (hcol (e a)).2 ⟨Nat.le_add_right o a.val, by simp only [e, colourEmb]; omega⟩
        simpa using h0
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hW]; exact ih
    refine hr ⟨fun j => ⟨(r j).val - o, ?_⟩, funext fun j => Fin.ext ?_⟩ <;>
    · obtain ⟨k, hk⟩ := hw j.succ
      have h := hconst k.val
      rw [hk, Fin.cons_succ] at h
      have := (hcol _).1 h
      simp [e, colourEmb] at *
      omega
  · refine congrArg₂ (· * ·) rfl ?_
    rw [← Fin.comp_cons, wordMatrix_apply_comp (colourEmb_injective o n ho) hS hS']

variable {n : ℕ}

/-- An operator on three strands moved up is multiplicative. -/
theorem raiseThree_mul {K : Type*} [CommRing K] {N : ℕ}
    (M M' : Matrix (Fin 3 → Fin N) (Fin 3 → Fin N) K) :
    raiseThree (M * M') = raiseThree M * raiseThree M' := by
  ext b a
  rw [Matrix.mul_apply, ← (Fin.consEquiv fun _ : Fin (3 + 1) => Fin N).sum_comp,
    Fintype.sum_prod_type]
  have e : ∀ f : Fin 3 → Fin N, ![f 0, f 1, f 2] = f := fun f => by
    funext j
    fin_cases j <;> rfl
  simp only [raiseThree, Fin.consEquiv_apply, Fin.cons_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (b 0)]
  · have h1 : ∀ (q : Fin N) (f : Fin 3 → Fin N), (Fin.cons q f : Fin 4 → Fin N) 1 = f 0 ∧
        (Fin.cons q f : Fin 4 → Fin N) 2 = f 1 ∧ (Fin.cons q f : Fin 4 → Fin N) 3 = f 2 :=
      fun q f => ⟨rfl, rfl, rfl⟩
    simp only [h1, e, if_true, Matrix.mul_apply]
    split_ifs with h
    · rfl
    · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

/-- A word on three strands moved to the strands `1`, `2`, `3` of four. -/
theorem wordMatrix_shiftWord_one {K : Type*} [CommRing K] {N : ℕ}
    (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (u : List (Fin (3 - 1) × Bool)) :
    wordMatrix R R' 4 (shiftWord 1 (le_refl 4) u) = raiseThree (wordMatrix R R' 3 u) := by
  induction u with
  | nil =>
    ext b a
    simp only [shiftWord, List.map_nil, wordMatrix_nil, raiseThree, Matrix.one_apply]
    by_cases h : b = a
    · subst h
      simp
    · rw [if_neg h]
      split_ifs with h0 h1
      · refine absurd (funext fun j => ?_) h
        fin_cases j
        exacts [h0, congrFun h1 0, congrFun h1 1, congrFun h1 2]
      all_goals rfl
  | cons x u ih =>
    simp only [shiftWord] at ih
    rw [shiftWord, List.map_cons, wordMatrix_cons, wordMatrix_cons, raiseThree_mul, ih]
    refine congrArg (· * _) ?_
    ext b a
    obtain ⟨i, ε⟩ := x
    fin_cases i <;>
    · simp only [raiseThree, letterMatrix, Fin.forall_fin_succ, Fin.forall_fin_zero,
        Fin.isValue]
      split_ifs <;> simp_all

/-- A sum of operators at one place. -/
theorem letterMatrix_add {K : Type*} [CommRing K] {N m : ℕ}
    (X Y : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (x : Fin (m - 1) × Bool) :
    letterMatrix (X + Y) (X + Y) m x = letterMatrix X X m x + letterMatrix Y Y m x := by
  ext b a
  simp only [letterMatrix, Matrix.add_apply, Bool.cond_self]
  split_ifs <;> simp

/-- **Closing the last strand of a word that meets it only in a middle piece.** -/
theorem oneTangle_middle (S S' : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101))
    (μ : Fin n → ZMod 101) (A M B : List (Fin (3 - 1) × Bool)) (a : Fin n) :
    oneTangle S S' (Matrix.diagonal μ) 4
        (addStrand A ++ shiftWord 1 (le_refl 4) M ++ addStrand B) a a =
      ∑ g : Fin 2 → Fin n, (∏ j, μ (g j)) *
        (wordMatrix S S' 3 A *
          letterMatrix (closeThird μ (wordMatrix S S' 3 M)) (closeThird μ (wordMatrix S S' 3 M)) 3
            ((1 : Fin 2), true) * wordMatrix S S' 3 B) (Fin.cons a g) (Fin.cons a g) := by
  rw [oneTangle_diagonal, wordMatrix_append, wordMatrix_append, wordMatrix_shiftWord_one,
    ← (Fin.snocEquiv fun _ : Fin (2 + 1) => Fin n).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← sum_snoc_raiseThree, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (Fin.snocEquiv fun _ : Fin (2 + 1) => Fin n) (x, g) =
      (Fin.snoc g x : Fin (2 + 1) → Fin n) := rfl
  rw [h, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [Fin.cons_snoc_eq_snoc_cons]
  ring

/-- The open closure of `conwayWord` on one colour. -/
theorem oneTangle_conwayWord (S S' : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101))
    (μ : Fin n → ZMod 101) {E : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)}
    (hE : closeThird μ (wordMatrix S S' 3 middleWord) = E) (a : Fin n) :
    oneTangle S S' (Matrix.diagonal μ) 4 conwayWord a a =
      ∑ g : Fin 2 → Fin n, (∏ j, μ (g j)) *
        (wordMatrix S S' 3 headWord * letterMatrix E E 3 ((1 : Fin 2), true) *
          wordMatrix S S' 3 tailWord) (Fin.cons a g) (Fin.cons a g) := by
  rw [conwayWord, oneTangle_middle, hE]

/-- The open closure of `kinoshitaTerasakaWord` on one colour. -/
theorem oneTangle_kinoshitaTerasakaWord [NeZero (n * n)]
    (S S' : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)) (μ : Fin n → ZMod 101)
    {E : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)}
    (hE : closeThird μ (wordMatrix S S' 3 middleWord) = E) (a : Fin n) :
    oneTangle S S' (Matrix.diagonal μ) 4 kinoshitaTerasakaWord a a =
      ∑ g : Fin 2 → Fin n, (∏ j, μ (g j)) *
        (wordMatrix S S' 3 headWord * letterMatrix (S' * E * S) (S' * E * S) 3 ((1 : Fin 2), true) *
          wordMatrix S S' 3 tailWord) (Fin.cons a g) (Fin.cons a g) := by
  rw [kinoshitaTerasakaWord, oneTangle_middle, hE]
  have e : wordMatrix S S' 3 [((1 : Fin 2), false)] * letterMatrix E E 3 ((1 : Fin 2), true) *
      wordMatrix S S' 3 [((1 : Fin 2), true)] =
      letterMatrix (S' * E * S) (S' * E * S) 3 ((1 : Fin 2), true) := by
    simp only [wordMatrix_cons, wordMatrix_nil, Matrix.mul_one]
    have e1 : letterMatrix S S' 3 ((1 : Fin 2), false) * letterMatrix E E 3 ((1 : Fin 2), true) =
        letterMatrix (S' * E) (S' * E) 3 ((1 : Fin 2), true) :=
      letterMatrix_mul_letterMatrix S S' E E _ _ (m := 3) (1 : Fin 2) false true true rfl
    rw [e1]
    exact letterMatrix_mul_letterMatrix _ _ S S' _ _ (m := 3) (1 : Fin 2) true true true rfl
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [wordMatrix_append, show (((1 : Fin 2), true) :: tailWord : List (Fin (3 - 1) × Bool)) =
    [((1 : Fin 2), true)] ++ tailWord from rfl, wordMatrix_append, ← e]
  simp only [Matrix.mul_assoc]

end LinkPoly.MortonCromwell
