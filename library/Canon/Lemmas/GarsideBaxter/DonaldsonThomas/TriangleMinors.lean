import Canon.Lemmas.FockGoncharov.Atlas.TripleNormalForm
import Canon.Lemmas.FockGoncharov.DualFlag
import Mathlib.Tactic.LinearCombination

/-!
# Contiguous minors and the dual of a triangle of flags

A generic triple of flags is, up to coordinates, the standard flag, the opposite flag and the flag
of a lower triangular matrix `M`. Its minors are then the minors of `M` on consecutive rows and
the first columns, those of the dual triple are minors on consecutive columns and the last rows,
and neighbouring contiguous minors satisfy the relation of Desnanot and Jacobi, which is the
octahedron relation of Goncharov and Shen's tetrahedron.

## Main statements

* `GarsideBaxter.blockMinor_condensation`: the relation of Desnanot and Jacobi.
* `GarsideBaxter.exists_lowerTriangular_normalForm`: the normal form of a generic triple.
* `GarsideBaxter.frameMinor_normalForm`: the minors of the triple.
* `GarsideBaxter.frameMinor_dual_normalForm`: the minors of the dual triple.
* `GarsideBaxter.isDualFlag_normalForm`: its flags are the dual flags.
-/

open Matrix FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter

variable {K : Type*} [Field K] {m : ℕ}

/-- The minor of an array on the rows `i, …, i + c - 1` and the columns `j, …, j + c - 1`. -/
def blockMinor (M : ℕ → ℕ → K) (i j c : ℕ) : K :=
  (Matrix.of fun p q : Fin c => M (i + p) (j + q)).det

/-- The empty minor is one. -/
@[simp]
theorem blockMinor_zero (M : ℕ → ℕ → K) (i j : ℕ) : blockMinor M i j 0 = 1 :=
  det_fin_zero

/-- The entries of a matrix as an array, zero outside. -/
def entryArray (M : Matrix (Fin m) (Fin m) K) (i j : ℕ) : K :=
  if h : i < m ∧ j < m then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The sign of the minor that takes `b` vectors from the opposite flag and `c` others. -/
def windowSign (b c : ℕ) : K :=
  (-1) ^ (b.choose 2 + b * c)

/-! ### Determinants over a window of coordinates -/

/-- The matrix of the reversed frame. -/
private theorem coe_revFrame :
    ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      Matrix.of fun i j => if j = i.rev then 1 else 0 :=
  rfl

/-- The columns of the reversed standard frame. -/
private theorem colVec_revFrame {r : ℕ} (hr : r < m) :
    colVec ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r =
      colVec (1 : Matrix (Fin m) (Fin m) K) (m - 1 - r) := by
  ext i
  simp only [colVec, dif_pos hr, dif_pos (show m - 1 - r < m by omega), coe_revFrame,
    transpose_apply, of_apply, one_apply]
  refine if_congr ?_ rfl rfl
  simp only [Fin.ext_iff, Fin.val_rev]
  omega

/-- The standard vectors and the opposite ones from the other end. -/
private theorem rowsDet_std_rev {a b : ℕ} (h : a + b = m) :
    rowsDet (prefixCols (1 : Matrix (Fin m) (Fin m) K) a ++
      prefixCols ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) b) =
        (-1) ^ b.choose 2 := by
  induction b generalizing a with
  | zero =>
    rw [add_zero] at h
    subst h
    rw [prefixCols_zero, List.append_nil, Nat.choose_eq_zero_of_lt (by omega), pow_zero, rowsDet]
    refine (congrArg Matrix.det (Matrix.ext fun i j => ?_)).trans det_one
    simp only [rowsMatrix, of_apply, prefixCols_getD _ i.2, colVec, dif_pos i.2, transpose_apply]
    simp [one_apply, eq_comm]
  | succ b ih =>
    rw [prefixCols_succ (revFrame : GL (Fin m) K).val, colVec_revFrame (by omega),
      show m - 1 - b = a by omega]
    have h1 := rowsDet_append_comm (prefixCols (1 : Matrix (Fin m) (Fin m) K) a)
      (prefixCols ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) b)
      [colVec (1 : Matrix (Fin m) (Fin m) K) a] [] (by simp; omega)
    simp only [List.append_nil, length_prefixCols, List.length_singleton, mul_one] at h1
    rw [h1, ← List.append_assoc, ← prefixCols_succ, ih (a := a + 1) (by omega),
      Nat.choose_succ_succ', Nat.choose_one_right, pow_add]

/-- A determinant with standard vectors at both ends is the minor in between. -/
theorem rowsDet_window {a b c : ℕ} (h : a + b + c = m) (v : ℕ → Fin m → K) :
    rowsDet (prefixCols (1 : Matrix (Fin m) (Fin m) K) a ++
      (prefixCols ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) b ++
        (List.range c).map v)) =
      windowSign b c *
        (Matrix.of fun p q : Fin c => v p ⟨a + q, by omega⟩).det := by
  set N : Matrix (Fin m) (Fin m) K := Matrix.of fun i j =>
    if a ≤ (j : ℕ) ∧ (j : ℕ) < a + c then v ((j : ℕ) - a) i else if i = j then 1 else 0 with hN
  have hcol : ∀ r, r < m → (r < a ∨ a + c ≤ r) →
      N *ᵥ colVec (1 : Matrix (Fin m) (Fin m) K) r = colVec (1 : Matrix (Fin m) (Fin m) K) r := by
    intro r hr hout
    ext i
    simp only [colVec, dif_pos hr, mulVec, dotProduct, transpose_apply, one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hN, of_apply]
    rw [if_neg (show ¬(a ≤ r ∧ r < a + c) by omega)]
  have hmid : ∀ p, p < c → N *ᵥ colVec (1 : Matrix (Fin m) (Fin m) K) (a + p) = v p := by
    intro p hp
    ext i
    simp only [colVec, dif_pos (show a + p < m by omega), mulVec, dotProduct, transpose_apply,
      one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hN,
      of_apply]
    rw [if_pos (show a ≤ a + p ∧ a + p < a + c by omega), Nat.add_sub_cancel_left]
  set mid := (List.range c).map fun p => colVec (1 : Matrix (Fin m) (Fin m) K) (a + p) with hmidl
  have hlist : prefixCols (1 : Matrix (Fin m) (Fin m) K) a ++
      (prefixCols ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) b ++
        (List.range c).map v) =
      (prefixCols (1 : Matrix (Fin m) (Fin m) K) a ++
        (prefixCols ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) b ++ mid)).map
          (N *ᵥ ·) := by
    simp only [List.map_append, hmidl, prefixCols, List.map_map]
    congr 1
    · exact List.map_congr_left fun r hr =>
        (hcol r (by simp at hr; omega) (Or.inl (List.mem_range.1 hr))).symm
    congr 1
    · refine List.map_congr_left fun r hr => ?_
      have hr' := List.mem_range.1 hr
      simp only [Function.comp]
      rw [colVec_revFrame (by omega), hcol _ (by omega) (by omega)]
    · exact List.map_congr_left fun p hp => (hmid p (List.mem_range.1 hp)).symm
  rw [hlist, rowsDet_map_mulVec]
  have hdet : N.det = (Matrix.of fun p q : Fin c => v p ⟨a + q, by omega⟩).det := by
    rw [Matrix.twoBlockTriangular_det' N (fun i : Fin m => a ≤ (i : ℕ) ∧ (i : ℕ) < a + c)]
    rotate_left
    · intro i hi j hj
      simp only [hN, of_apply]
      rw [if_neg (show ¬(a ≤ (j : ℕ) ∧ (j : ℕ) < a + c) by omega), if_neg]
      rintro rfl
      exact hj hi
    have hone : (N.toSquareBlockProp fun i : Fin m => ¬(a ≤ (i : ℕ) ∧ (i : ℕ) < a + c)) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [toSquareBlockProp_def, hN, of_apply, hj, one_apply]
    rw [hone, det_one, mul_one]
    let e : Fin c ≃ {i : Fin m // a ≤ (i : ℕ) ∧ (i : ℕ) < a + c} :=
      { toFun := fun p => ⟨⟨a + p, by omega⟩, by simp⟩
        invFun := fun i => ⟨(i.1 : ℕ) - a, by omega⟩
        left_inv := fun p => Fin.ext (by simp)
        right_inv := fun i => Subtype.ext (Fin.ext (by have := i.2.1; simp; omega)) }
    rw [← det_submatrix_equiv_self e, ← det_transpose]
    congr 1
    ext p q
    simp [e, toSquareBlockProp_def, hN]
  rw [hdet, mul_comm]
  congr 1
  -- move the middle standard vectors to their places
  have h1 := rowsDet_append_comm (prefixCols (1 : Matrix (Fin m) (Fin m) K) a)
    (prefixCols ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) b) mid []
    (by simp [hmidl]; omega)
  have h2 : prefixCols (1 : Matrix (Fin m) (Fin m) K) a ++ mid =
      prefixCols (1 : Matrix (Fin m) (Fin m) K) (a + c) := by
    simp only [hmidl, prefixCols, List.range_add, List.map_append, List.map_map]
    rfl
  simp only [List.append_nil, length_prefixCols, hmidl, List.length_map, List.length_range] at h1
  rw [hmidl, h1, ← List.append_assoc, ← hmidl, h2, rowsDet_std_rev (by omega), windowSign,
    pow_add, mul_comm]

/-! ### The relation of Desnanot and Jacobi -/

/-- **The relation of Desnanot and Jacobi** between neighbouring contiguous minors. -/
theorem blockMinor_condensation (M : ℕ → ℕ → K) (i j c : ℕ) :
    blockMinor M i j (c + 2) * blockMinor M (i + 1) (j + 1) c =
      blockMinor M i j (c + 1) * blockMinor M (i + 1) (j + 1) (c + 1) -
        blockMinor M i (j + 1) (c + 1) * blockMinor M (i + 1) j (c + 1) := by
  -- the Plücker relation in `K ^ (c + 2)` for two standard vectors and the columns
  let col : ℕ → Fin (c + 2) → K := fun r p => M (i + p) (j + r)
  let p : Fin (c + 2) → K := colVec (1 : Matrix _ _ K) 0
  let q : Fin (c + 2) → K :=
    colVec ((revFrame : GL (Fin (c + 2)) K) : Matrix (Fin (c + 2)) (Fin (c + 2)) K) 0
  let r : Fin (c + 2) → K := col 0
  let w : Fin (c + 2) → K := col (c + 1)
  let l : List (Fin (c + 2) → K) := (List.range c).map fun k => col (k + 1)
  have hl : l.length = c := by simp [l]
  have W : ∀ (a b k s : ℕ), a + b + k = c + 2 →
      rowsDet (prefixCols (1 : Matrix (Fin (c + 2)) (Fin (c + 2)) K) a ++
        (prefixCols ((revFrame : GL (Fin (c + 2)) K) : Matrix (Fin (c + 2)) (Fin (c + 2)) K) b ++
          (List.range k).map fun t => col (s + t))) =
        windowSign b k * blockMinor M (i + a) (j + s) k := fun a b k s hk => by
    rw [rowsDet_window hk, blockMinor, ← det_transpose]
    congr 2
    ext x y
    simp [col, Nat.add_assoc]
  have hr : ∀ k, (List.range (k + 1)).map (fun t => col (0 + t)) =
      r :: (List.range k).map fun t => col (t + 1) := fun k => by
    simp [List.range_succ_eq_map, r, Function.comp_def]
  have hw : (List.range (c + 1)).map (fun t => col (1 + t)) = l ++ [w] := by
    simp [List.range_succ, l, w, Nat.add_comm]
  have hl' : (List.range c).map (fun t => col (1 + t)) = l := by
    simp [l, Nat.add_comm]
  have sq : ((-1 : K) ^ c) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have epq : rowsDet (l ++ [p, q]) = (-1) ^ c * blockMinor M (i + 1) (j + 1) c := by
    have h1 := rowsDet_append_comm [] l [p, q] [] (by simp [hl])
    have h2 := W 1 1 c 1 (by omega)
    rw [hl'] at h2
    simp only [List.nil_append, List.append_nil, hl, List.length_cons, List.length_nil] at h1
    simp only [prefixCols_succ, prefixCols_zero, List.nil_append, List.cons_append] at h2
    rw [h1]
    show (-1) ^ (c * (0 + 1 + 1)) * rowsDet (p :: q :: l) = _
    rw [h2, windowSign]
    simp [pow_mul, sq]
  have erw : rowsDet (l ++ [r, w]) = (-1) ^ c * blockMinor M i j (c + 2) := by
    have h1 := rowsDet_move [] l [w] r (by simp [hl])
    have h2 := W 0 0 (c + 2) 0 (by omega)
    rw [hr, show (List.range (c + 1)).map (fun t => col (t + 1)) = l ++ [w] by
      simp [← hw, Nat.add_comm]] at h2
    simp only [List.nil_append, hl] at h1
    simp only [prefixCols_zero, List.nil_append, windowSign, Nat.add_zero] at h2
    rw [h2] at h1
    simp only [Nat.choose_zero_succ, zero_mul, add_zero, pow_zero, one_mul] at h1
    rw [h1, ← mul_assoc, ← sq, sq]
    linear_combination (-rowsDet (l ++ r :: [w])) * sq
  have epw : rowsDet (l ++ [p, w]) = (-1) ^ c * blockMinor M (i + 1) (j + 1) (c + 1) := by
    have h1 := rowsDet_move [] l [w] p (by simp [hl])
    have h2 := W 1 0 (c + 1) 1 (by omega)
    rw [hw] at h2
    simp only [List.nil_append, hl] at h1
    simp only [prefixCols_succ, prefixCols_zero, List.nil_append, List.cons_append,
      windowSign] at h2
    rw [show rowsDet (p :: (l ++ [w])) = blockMinor M (i + 1) (j + 1) (c + 1) by simpa using h2]
      at h1
    rw [h1, ← mul_assoc, ← sq, sq]
    linear_combination (-rowsDet (l ++ p :: [w])) * sq
  have eqw : rowsDet (l ++ [q, w]) = -blockMinor M i (j + 1) (c + 1) := by
    have h1 := rowsDet_move [] l [w] q (by simp [hl])
    have h2 := W 0 1 (c + 1) 1 (by omega)
    rw [hw] at h2
    simp only [List.nil_append, hl] at h1
    simp only [prefixCols_succ, prefixCols_zero, List.nil_append, List.cons_append,
      windowSign, Nat.add_zero] at h2
    rw [show rowsDet (q :: (l ++ [w])) = (-1) ^ (c + 1) * blockMinor M i (j + 1) (c + 1) by
      simpa using h2, pow_succ] at h1
    linear_combination (-(-1 : K) ^ c) * h1 +
      (-rowsDet (l ++ q :: [w]) - blockMinor M i (j + 1) (c + 1)) * sq
  have epr : rowsDet (l ++ [p, r]) = blockMinor M (i + 1) j (c + 1) := by
    have h1 := rowsDet_move [] l [r] p (by simp [hl])
    have h3 := rowsDet_move [p] l [] r (by simp [hl]; omega)
    have h2 := W 1 0 (c + 1) 0 (by omega)
    rw [hr] at h2
    simp only [List.nil_append, hl, List.append_nil, List.singleton_append] at h1 h3
    simp only [prefixCols_succ, prefixCols_zero, List.nil_append, List.cons_append,
      windowSign] at h2
    rw [show rowsDet (p :: r :: l) = blockMinor M (i + 1) j (c + 1) by simpa [l] using h2] at h3
    linear_combination (-(-1 : K) ^ c) * h1 + (-(1 : K)) * h3 +
      (-rowsDet (l ++ p :: [r])) * sq
  have eqr : rowsDet (l ++ [q, r]) = (-1) ^ (c + 1) * blockMinor M i j (c + 1) := by
    have h1 := rowsDet_move [] l [r] q (by simp [hl])
    have h3 := rowsDet_move [q] l [] r (by simp [hl]; omega)
    have h2 := W 0 1 (c + 1) 0 (by omega)
    rw [hr] at h2
    simp only [List.nil_append, hl, List.append_nil, List.singleton_append] at h1 h3
    simp only [prefixCols_succ, prefixCols_zero, List.nil_append, List.cons_append,
      windowSign, Nat.add_zero] at h2
    rw [show rowsDet (q :: r :: l) = (-1) ^ (c + 1) * blockMinor M i j (c + 1) by
      simpa [l] using h2] at h3
    linear_combination (-(-1 : K) ^ c) * h1 + (-(1 : K)) * h3 +
      (-rowsDet (l ++ q :: [r])) * sq
  have hlen : l.length + 2 = c + 2 := by rw [hl]
  have erp : rowsDet (l ++ [r, p]) = -rowsDet (l ++ [p, r]) :=
    rowsDet_swap l [] r p (by omega)
  have hrel : rowsDet (l ++ [p, q]) * rowsDet (l ++ [r, w]) +
      rowsDet (l ++ [q, r]) * rowsDet (l ++ [p, w]) +
      rowsDet (l ++ [r, p]) * rowsDet (l ++ [q, w]) = 0 := by
    by_cases h1 : rowsDet (l ++ [p, q]) = 0
    · by_cases h2 : rowsDet (l ++ [q, r]) = 0
      · by_cases h3 : rowsDet (l ++ [r, p]) = 0
        · simp [h1, h2, h3]
        · linear_combination rowsDet_plucker l hlen r p q w h3
      · linear_combination rowsDet_plucker l hlen q r p w h2
    · exact rowsDet_plucker l hlen p q r w h1
  rw [erp, epq, erw, epw, eqw, epr, eqr, pow_succ] at hrel
  linear_combination hrel +
    (-(blockMinor M (i + 1) (j + 1) c * blockMinor M i j (c + 2)) +
      blockMinor M i j (c + 1) * blockMinor M (i + 1) (j + 1) (c + 1)) * sq

/-! ### The minors of the normal form -/

/-- The minors of the standard flag, the opposite flag and the flag of `M`. -/
theorem frameMinor_normalForm (M : Matrix (Fin m) (Fin m) K) {a b c : ℕ} (h : a + b + c = m) :
    frameMinor ![1, ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), M] a b c =
      windowSign b c * blockMinor (entryArray M) a 0 c := by
  have hw := rowsDet_window (K := K) h (colVec M)
  rw [blockMinor, ← det_transpose]
  simp only [frameMinor, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons,
    prefixCols] at hw ⊢
  rw [hw]
  congr 2
  ext p q
  have hp : (p : ℕ) < m := by omega
  have hq : a + (q : ℕ) < m := by omega
  simp [entryArray, colVec, hp, hq]

/-- The matrix of the reversing permutation is the reversed standard frame. -/
private theorem permGL_revPerm :
    (permGL Fin.revPerm : GL (Fin m) K) = revFrame := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp only [permGL, coe_revFrame, submatrix_apply, one_apply, id, Fin.revPerm_apply, of_apply]
  exact if_congr (by rw [← Fin.rev_eq_iff, eq_comm]) rfl rfl

/-- The reversal of the last `a` of a list of vectors. -/
private theorem rowsDet_reverse_range (v : ℕ → Fin m → K) :
    ∀ (a : ℕ) (l : List (Fin m → K)), l.length + a ≤ m →
      rowsDet (l ++ (List.range a).map fun t => v (a - 1 - t)) =
        (-1) ^ a.choose 2 * rowsDet (l ++ (List.range a).map v)
  | 0, l, _ => by simp
  | a + 1, l, h => by
    have e : (List.range (a + 1)).map (fun t => v (a + 1 - 1 - t)) =
        v a :: (List.range a).map fun t => v (a - 1 - t) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      exact List.map_congr_left fun t _ => by simp only [Function.comp]; congr 1; omega
    have h1 := rowsDet_move l ((List.range a).map fun t => v t) [] (v a) (by simp; omega)
    have ih := rowsDet_reverse_range v a (l ++ [v a]) (by simp; omega)
    simp only [List.append_assoc, List.singleton_append, List.append_nil, List.length_map,
      List.length_range] at h1 ih
    rw [e, ih, h1, Nat.choose_succ_succ', Nat.choose_one_right, List.range_succ, List.map_append,
      pow_add]
    simp only [List.map_cons, List.map_nil]
    ring

/-- The dual flags of the normal form. -/
theorem isDualFlag_normalForm (M : GL (Fin m) K) :
    IsDualFlag ((1 : GL (Fin m) K) : Flag K m) (revFrame : GL (Fin m) K) ∧
      IsDualFlag ((revFrame : GL (Fin m) K) : Flag K m) ((1 : GL (Fin m) K) : Flag K m) ∧
      IsDualFlag (M : Flag K m) (contragredientGL M * revFrame : GL (Fin m) K) := by
  have h1 := isDualFlag_contragredientGL (1 : GL (Fin m) K)
  rw [map_one, one_mul, permGL_revPerm] at h1
  have h2 := isDualFlag_contragredientGL M
  rw [permGL_revPerm] at h2
  exact ⟨h1, h1.symm, h2⟩

/-- The minors of the dual triple of the normal form: the minors of `M` on the last rows. -/
theorem frameMinor_dual_normalForm (M : GL (Fin m) K)
    (hM : (M : Matrix (Fin m) (Fin m) K).IsLowerTriangular) {a b c : ℕ} (h : a + b + c = m) :
    (M : Matrix (Fin m) (Fin m) K).det *
        frameMinor ![((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), 1,
          ((contragredientGL M * revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)] a b c =
      (-1) ^ (a * (b + c) + a.choose 2) * windowSign c a *
        HigherTeichmuller.diagProd (M : Matrix (Fin m) (Fin m) K) b *
          blockMinor (entryArray (M : Matrix (Fin m) (Fin m) K)) (m - a) b a := by
  set R : Matrix (Fin m) (Fin m) K := ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  set A : Matrix (Fin m) (Fin m) K := (M : Matrix (Fin m) (Fin m) K)ᵀ with hA
  set X := (List.range a).map (colVec (A * R)) with hX
  have hcontra : A *
      ((contragredientGL M * revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = R := by
    rw [hA, Units.val_mul, ← Matrix.mul_assoc]
    show (M : Matrix (Fin m) (Fin m) K)ᵀ * ((M⁻¹ : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K)ᵀ * R = R
    rw [← transpose_mul, Units.inv_mul, transpose_one, one_mul]
  have hupper : A.IsUpperTriangular := hM.transpose
  rw [frameMinor, ← det_transpose, ← hA]
  simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  rw [← rowsDet_map_mulVec, List.map_append, List.map_append, ← prefixCols_mul, ← prefixCols_mul,
    ← prefixCols_mul, hcontra, mul_one]
  have h0 := rowsDet_prefixCols_mul (1 : Matrix (Fin m) (Fin m) K) A hupper b
    (prefixCols (A * R) a) (prefixCols R c) (by simp; omega)
  rw [one_mul] at h0
  rw [h0]
  have h1 := rowsDet_append_comm [] (prefixCols (A * R) a)
    (prefixCols (1 : Matrix (Fin m) (Fin m) K) b ++ prefixCols R c) [] (by simp; omega)
  simp only [List.nil_append, List.append_nil, List.length_append, length_prefixCols,
    List.append_assoc] at h1
  rw [h1]
  have hdiag : HigherTeichmuller.diagProd A b =
      HigherTeichmuller.diagProd (M : Matrix (Fin m) (Fin m) K) b := by
    simp [HigherTeichmuller.diagProd, hA]
  -- the rows of `M` from the last one
  let v : ℕ → Fin m → K := fun t q => entryArray (M : Matrix (Fin m) (Fin m) K) (m - a + t) q
  have hv : prefixCols (A * R) a = (List.range a).map fun t => v (a - 1 - t) := by
    refine List.map_congr_left fun t ht => funext fun q => ?_
    have ht' := List.mem_range.1 ht
    simp only [colVec, dif_pos (show t < m by omega), transpose_apply, Matrix.mul_apply, R,
      coe_revFrame, of_apply, mul_ite, mul_one, mul_zero, v, entryArray]
    rw [Finset.sum_eq_single (⟨m - 1 - t, by omega⟩ : Fin m), if_pos, dif_pos ⟨by omega, q.2⟩]
    · simp only [hA, transpose_apply, Fin.eta]
      exact congrArg (fun k => (M : Matrix (Fin m) (Fin m) K) k q) (Fin.ext
        (show m - 1 - t = m - a + (a - 1 - t) by omega))
    · exact Fin.ext (by simp [Fin.val_rev]; omega)
    · intro k _ hk
      rw [if_neg]
      intro e
      apply hk
      have := congrArg Fin.val e
      rw [Fin.val_rev] at this
      exact Fin.ext (by simp at this ⊢; omega)
    · simp
  rw [hv, ← List.append_assoc, rowsDet_reverse_range v a _ (by simp; omega), List.append_assoc,
    rowsDet_window (show b + c + a = m by omega) v, hdiag, pow_add]
  have hblk : (Matrix.of fun p q : Fin a => v p ⟨b + q, by omega⟩).det =
      blockMinor (entryArray (M : Matrix (Fin m) (Fin m) K)) (m - a) b a := rfl
  rw [hblk]
  ring

/-- The contiguous minors of a lower triangular matrix on the diagonal. -/
theorem blockMinor_diagonal_mul (M : Matrix (Fin m) (Fin m) K) (hM : M.IsLowerTriangular)
    {i c : ℕ} (h : i + c ≤ m) :
    blockMinor (entryArray M) i i c * HigherTeichmuller.diagProd M i =
      HigherTeichmuller.diagProd M (i + c) := by
  rw [blockMinor, det_of_isLowerTriangular, HigherTeichmuller.diagProd_eq_prod M h,
    HigherTeichmuller.diagProd_eq_prod M (by omega : i ≤ m), Fin.prod_univ_add,
    mul_comm]
  · congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [of_apply, entryArray, dif_pos (show i + (r : ℕ) < m ∧ i + (r : ℕ) < m by omega)]
    rfl
  · intro x y hxy
    have hlt : (x : ℕ) < y := hxy
    simp only [of_apply, entryArray]
    split_ifs with h'
    · exact hM (show (⟨i + x, h'.1⟩ : Fin m) < ⟨i + y, h'.2⟩ from Fin.mk_lt_mk.2 (by omega))
    · rfl

/-- A generic triple of flags is, up to coordinates, the standard flag, the opposite flag and
the flag of a lower triangular matrix. -/
theorem exists_lowerTriangular_normalForm (G : Fin 3 → Flag K m) (hG : IsGenericTriple G) :
    ∃ (u : PGL(m, K)) (M : GL (Fin m) K), (M : Matrix (Fin m) (Fin m) K).IsLowerTriangular ∧
      u • G 0 = ((1 : GL (Fin m) K) : Flag K m) ∧
      u • G 1 = ((revFrame : GL (Fin m) K) : Flag K m) ∧ u • G 2 = (M : Flag K m) := by
  have hg : IsGenericFrames fun i => ((Quotient.out (G i) : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) := by
    rw [isGenericFrames_iff]
    simpa using hG
  have hs := fun i => smul_eq_tableFrames (fun i => Quotient.out (G i)) hg i
  simp only [QuotientGroup.out_eq'] at hs
  refine ⟨_, _, ?_, hs 0, hs 1, hs 2⟩
  rw [tableFrames_two]
  have hlow : (edgeMatrix (tableFactor m (frameVertexRatio fun i =>
      ((Quotient.out (G i) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))) :
        Matrix (Fin m) (Fin m) K).IsLowerTriangular :=
    fun i j hij => tableRow_eq_zero (Or.inr (by simpa using hij))
  let := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 (det_edgeMatrix_ne_zero
    (isFullTable_tableFactor (frameVertexRatio_ne_zero hg))))
  exact blockTriangular_inv_of_blockTriangular hlow

end GarsideBaxter
