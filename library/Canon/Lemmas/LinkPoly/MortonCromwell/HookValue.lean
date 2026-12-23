import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookClosed0
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookClosed1
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookClosed2
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookClosed3
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookClosing
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookCrossing0
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookCrossing1
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookCrossing2
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookCrossing3
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookPre0
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookPre1
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookPre2
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookPre3
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.HookTerm
import Canon.Lemmas.LinkPoly.MortonCromwell.ColourSum
import Canon.Lemmas.LinkPoly.MortonCromwell.TableMatrix

/-!
# The two words on the colour of the hook

On each copy of the hook the diagonal entries of the open closures of colours of the two words
differ by `69`.
-/

namespace LinkPoly.MortonCromwell

open YangBaxter Sparse

attribute [local instance] prime_oneHundredOne

/-- The crossing on the hook. -/
noncomputable def hookCrossing : Matrix (Fin 20 × Fin 20) (Fin 20 × Fin 20) (ZMod 101) :=
  colMatrix 20 (tableCol Tables.hookCross 20)

/-- The inverse crossing on the hook. -/
noncomputable def hookCrossingInv : Matrix (Fin 20 × Fin 20) (Fin 20 × Fin 20) (ZMod 101) :=
  colMatrix 20 (tableCol Tables.hookCrossInv 20)

/-- The weights on the hook. -/
def hookWeight (x : Fin 20) : ZMod 101 := colourWeight (0 + x.val)

/-- The two crossings on the hook are inverse. -/
theorem hookCrossing_mul_inv : hookCrossing * hookCrossingInv = 1 := by
  rw [hookCrossing, hookCrossingInv, ← colMatrix_one]
  exact colMatrix_mul_of_checked hookCross_inv_checked

/-- The two crossings of colours restrict to the crossings of the hook on both copies. -/
theorem restricts_hook (l : Fin 2) :
    Restricts (hookEmb l) colourCrossing hookCrossing ∧
      Restricts (hookEmb l) colourCrossingInv hookCrossingInv := by
  have h : Restricts (hookEmb l) colourCrossing hookCrossing := by
    refine restricts_colourCrossing _ _ ?_
    have h0 := crossing_apply_of_checked (o := 0) (n := 20) (by omega)
      (f := tableCol Tables.hookCross 20) (vec_eq_of_quarters (q := 100) rfl hookCross_checked0
        hookCross_checked1 hookCross_checked2 hookCross_checked3)
    fin_cases l
    · exact h0
    · exact fun x y => crossing_apply_hookCopy _ h0 x y
  exact ⟨h, restricts_colourCrossingInv _ _ _ h hookCrossing_mul_inv⟩

/-- The open closure of colours on a copy of the hook is that of the crossing of the hook. -/
theorem colourOpen_hookEmb (l : Fin 2) {w : List (Fin (4 - 1) × Bool)}
    (hw : IsSingleCycle (wordSwap w)) (a : Fin 20) :
    colourOpen w (hookEmb l a) (hookEmb l a) =
      oneTangle hookCrossing hookCrossingInv (Matrix.diagonal hookWeight) 4 w a a := by
  have hcol : ∀ x : Fin 64, colourIndex x.val = l.val ↔
      20 * l.val ≤ x.val ∧ x.val < 20 * l.val + 20 := by
    revert l
    decide +kernel
  have hμ : (fun x : Fin 20 => (colourWeight (20 * l.val + x.val) : ZMod 101)) = hookWeight := by
    funext x
    revert l x
    decide +kernel
  rw [← hμ]
  exact colourOpen_apply_emb (by omega) hcol (restricts_hook l).1 (restricts_hook l).2 hw a

/-- The closed middle piece on the hook. -/
theorem closeThird_hook : closeThird hookWeight (wordMatrix hookCrossing hookCrossingInv 3
    middleWord) = colMatrix 20 (tableCol Tables.hookClosed 20) :=
  closeThird_of_checked (μ' := fun x => colourWeight (0 + x)) (fun _ => rfl)
    (colMatrix_mul_of_checked hookCrossSq_checked)
    (colMatrix_mul_of_checked hookCrossInvSq_checked)
    (vec_eq_of_quarters (q := 100) rfl hookPre_checked0 hookPre_checked1 hookPre_checked2
      hookPre_checked3)
    (vec_eq_of_quarters (q := 100) rfl hookClosed_checked0 hookClosed_checked1 hookClosed_checked2
      hookClosed_checked3)

/-- The conjugate of the closed middle piece is itself plus the table of the difference. -/
theorem conj_hookClosed :
    hookCrossingInv * colMatrix 20 (tableCol Tables.hookClosed 20) * hookCrossing =
      colMatrix 20 (tableCol Tables.hookDiff 20) + colMatrix 20 (tableCol Tables.hookClosed 20) := by
  refine pairMatrix_injective (Matrix.ext fun i j => ?_)
  rw [Matrix.mul_assoc, pairMatrix_mul, pairMatrix_mul, hookCrossing, hookCrossingInv,
    col_mul_app (col_colMatrix _ _) ((col_colMatrix _ _).mul (col_colMatrix _ _) 9) i j]
  refine (of_checkCols hookDiff_checked j.val (Nat.zero_le _) (by omega) i.val).trans ?_
  rw [vec_append, ← col_colMatrix 20 _ i j, ← col_colMatrix 20 _ i j]
  rfl

/-- The sum of the contributions, in the field. -/
theorem cast_hookTermSum (lo n : ℕ) :
    (hookTermSum lo n : ZMod 101) = ∑ i ∈ Finset.range n, (hookTerm (lo + i) : ZMod 101) := by
  induction n with
  | zero => simp [hookTermSum]
  | succ n ih =>
    rw [hookTermSum, ZMod.natCast_mod, Nat.cast_add, ih, Finset.sum_range_succ]

/-- The weighted sum of the diagonal coefficients of the difference at the first label is `69`. -/
theorem sum_hookDiff :
    ∑ g : Fin 2 → Fin 20, (∏ i, hookWeight (g i)) *
      (letterMatrix (colMatrix 20 (tableCol Tables.hookCrossSq 20))
          (colMatrix 20 (tableCol Tables.hookCrossSq 20)) 3 ((0 : Fin 2), true) *
        letterMatrix (colMatrix 20 (tableCol Tables.hookDiff 20))
          (colMatrix 20 (tableCol Tables.hookDiff 20)) 3 ((1 : Fin 2), true) *
        wordMatrix hookCrossing hookCrossingInv 3 tailWord) (Fin.cons 0 g) (Fin.cons 0 g) = 69 := by
  rw [← (finFunctionFinEquiv (m := 20) (n := 2)).symm.sum_comp]
  calc _ = ∑ j : Fin (20 ^ 2), (hookTerm (0 + j.val) : ZMod 101) := ?_
    _ = (hookTermSum 0 400 : ℕ) := by
      rw [cast_hookTermSum, Fin.sum_univ_eq_sum_range (fun i => (hookTerm (0 + i) : ZMod 101)),
        show 20 ^ 2 = 400 by norm_num]
    _ = 69 := by rw [hookTermSum_checked, Nat.cast_ofNat]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : 20 * j.val < 20 ^ 3 := by
    have := j.isLt
    simp only [Nat.reducePow] at this ⊢
    omega
  rw [zero_add, hookTerm, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul,
    cast_diagonalTerm 13 tailWord (col_colMatrix 20 _) (col_colMatrix 20 _) (col_colMatrix 20 _)
      (col_colMatrix 20 _) ⟨20 * j.val, hj⟩, codeMatrix_apply]
  have hd : ∀ i : Fin 2, (((finFunctionFinEquiv (m := 20) (n := 2)).symm j) i).val =
      j.val / 20 ^ i.val % 20 := fun i => finFunctionFinEquiv_symm_apply_val j i
  have hk : (finFunctionFinEquiv (m := 20) (n := 3)).symm ⟨20 * j.val, hj⟩ =
      Fin.cons 0 ((finFunctionFinEquiv (m := 20) (n := 2)).symm j) := by
    rw [Equiv.symm_apply_eq]
    refine Fin.ext ?_
    rw [finFunctionFinEquiv_apply, Fin.sum_univ_three]
    have h2 : j.val = j.val % 20 + 20 * (j.val / 20 % 20) := by
      have := j.isLt
      simp only [Nat.reducePow] at this
      omega
    have h1 : ∀ f : Fin 2 → Fin 20, (Fin.cons 0 f : Fin 3 → Fin 20) 0 = 0 ∧
        (Fin.cons 0 f : Fin 3 → Fin 20) 1 = f 0 ∧ (Fin.cons 0 f : Fin 3 → Fin 20) 2 = f 1 :=
      fun f => ⟨rfl, rfl, rfl⟩
    simp [h1, hd]
    omega
  rw [hk, Fin.prod_univ_two]
  congr 1
  have h0 : j.val / 20 % 20 = j.val / 20 := Nat.mod_eq_of_lt (by
    have := j.isLt
    simp only [Nat.reducePow] at this
    omega)
  simp [hookWeight, hd, h0]

/-- A sum in the middle letter comes out of a weighted sum of diagonal coefficients. -/
theorem sum_middle_add {n : ℕ} (D E : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101))
    (μ : (Fin 2 → Fin n) → ZMod 101)
    (W W' : Matrix (Fin 3 → Fin n) (Fin 3 → Fin n) (ZMod 101))
    (c : (Fin 2 → Fin n) → Fin 3 → Fin n) :
    ∑ g, μ g * (W * letterMatrix (D + E) (D + E) 3 ((1 : Fin 2), true) * W') (c g) (c g) =
      (∑ g, μ g * (W * letterMatrix E E 3 ((1 : Fin 2), true) * W') (c g) (c g)) +
      (∑ g, μ g * (W * letterMatrix D D 3 ((1 : Fin 2), true) * W') (c g) (c g)) := by
  rw [letterMatrix_add]
  simp only [mul_add, add_mul, Matrix.add_apply, Finset.sum_add_distrib]
  rw [add_comm]

/-- **The difference on the hook.** -/
theorem colourOpen_hook_sub (l : Fin 2) (a : Fin 20) :
    colourOpen kinoshitaTerasakaWord (hookEmb l a) (hookEmb l a) =
      colourOpen conwayWord (hookEmb l a) (hookEmb l a) + 69 := by
  rw [colourOpen_hook_apply _ l a 0, colourOpen_hook_apply conwayWord l a 0,
    colourOpen_hookEmb l isSingleCycle_kinoshitaTerasakaWord,
    colourOpen_hookEmb l isSingleCycle_conwayWord, oneTangle_conwayWord _ _ _ closeThird_hook,
    oneTangle_kinoshitaTerasakaWord _ _ _ closeThird_hook, conj_hookClosed, sum_middle_add]
  refine congrArg₂ (· + ·) rfl ?_
  have hhead : wordMatrix hookCrossing hookCrossingInv 3 headWord =
      letterMatrix (colMatrix 20 (tableCol Tables.hookCrossSq 20))
        (colMatrix 20 (tableCol Tables.hookCrossSq 20)) 3 ((0 : Fin 2), true) := by
    simp only [headWord, wordMatrix_cons, wordMatrix_nil, Matrix.mul_one]
    exact letterMatrix_mul_letterMatrix _ _ _ _ _ _ (m := 3) (0 : Fin 2) true true true
      (colMatrix_mul_of_checked hookCrossSq_checked)
  rw [hhead]
  exact sum_hookDiff

end LinkPoly.MortonCromwell
