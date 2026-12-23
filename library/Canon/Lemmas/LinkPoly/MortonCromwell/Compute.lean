import Canon.Lemmas.LinkPoly.MortonCromwell.Colour
import Canon.Lemmas.LinkPoly.MortonCromwell.Sparse

/-!
# The evaluation of the state sums by the kernel

Functions that evaluate, on sparse vectors modulo `101`, the matrices of braid words, the two
stages of closing the middle piece and one diagonal term of the difference of the two state sums,
with the lemmas saying what they compute.
-/

namespace LinkPoly.MortonCromwell

open YangBaxter Sparse

/-- The number `101` is prime. -/
theorem prime_oneHundredOne : Fact (Nat.Prime 101) := ⟨by decide +kernel⟩

/-- The member of a list at a position, the empty list beyond its end. -/
noncomputable def member {α : Type} (l : List (List α)) : ℕ → List α :=
  List.rec (fun _ => []) (fun a _ ih k => Bool.rec (ih (k - 1)) a (Nat.beq k 0)) l

/-- A column of a table: the `j % w`-th member of the row `j / w`, decoded. -/
noncomputable def tableCol (T : List (List (List ℕ))) (w j : ℕ) : List (ℕ × ℕ) :=
  List.rec [] (fun e _ ih => (e / 128, e % 128) :: ih) (member (member T (j / w)) (j % w))

/-- The columns of the `R`-matrix of `sl_4` at `s = 2` modulo `101`. -/
def crossCol (k : ℕ) : List (ℕ × ℕ) :=
  match Nat.beq (k % 4) (k / 4) with
  | true => [(k, 2)]
  | false => match Nat.blt (k / 4) (k % 4) with
    | true => [(k / 4 + 4 * (k % 4), 1), (k, 52)]
    | false => [(k / 4 + 4 * (k % 4), 1)]

/-- The columns of its inverse. -/
def crossInvCol (k : ℕ) : List (ℕ × ℕ) :=
  match Nat.beq (k % 4) (k / 4) with
  | true => [(k, 51)]
  | false => match Nat.blt (k % 4) (k / 4) with
    | true => [(k / 4 + 4 * (k % 4), 1), (k, 49)]
    | false => [(k / 4 + 4 * (k % 4), 1)]

/-- The matrix on pairs of colours with the columns of a function. -/
def colMatrix (n : ℕ) (f : ℕ → List (ℕ × ℕ)) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101) :=
  fun x y => vec 101 (f (y.1.val + n * y.2.val)) (x.1.val + n * x.2.val)

/-- The matrix of a function on pairs has its columns. -/
theorem col_colMatrix (n : ℕ) (f : ℕ → List (ℕ × ℕ)) : Col (pairMatrix (colMatrix n f)) f := by
  intro i j
  simp [pairMatrix, colMatrix, Fin.modNat, Fin.divNat, Nat.mod_add_div]

/-- The columns of the operator of a letter. -/
noncomputable def letterCol {m : ℕ} (n : ℕ) (g g' : ℕ → List (ℕ × ℕ)) (x : Fin (m - 1) × Bool) :
    ℕ → List (ℕ × ℕ) :=
  lift (n ^ x.1.val) (n * n) (bif x.2 then g else g')

/-- A word applied to a sparse vector, the last letter first. -/
noncomputable def wordCol {m : ℕ} (n d : ℕ) (g g' : ℕ → List (ℕ × ℕ)) (w : List (Fin (m - 1) × Bool))
    (v : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  w.foldr (fun x u => norm 101 d (app 101 (n ^ m) (letterCol n g g' x) u)) v

/-- The columns of the product of the matrix of a word with a matrix. -/
theorem col_wordMatrix_mul {n m b : ℕ} [NeZero (n * n)]
    {R R' : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)} {g g' : ℕ → List (ℕ × ℕ)}
    (hR : Col (pairMatrix R) g) (hR' : Col (pairMatrix R') g') (d : ℕ)
    {M : Matrix (Fin (n ^ m)) (Fin b) (ZMod 101)} {f : ℕ → List (ℕ × ℕ)} (hM : Col M f)
    (w : List (Fin (m - 1) × Bool)) :
    Col (codeMatrix n m (wordMatrix R R' m w) * M) fun j => wordCol n d g g' w (f j) := by
  induction w with
  | nil => simpa [wordMatrix_nil, wordCol] using hM
  | cons x w ih =>
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => NeZero.ne (n * n) (by rw [h, zero_mul])
    have hx : Col (codeMatrix n m (letterMatrix R R' m x)) (letterCol n g g' x) := by
      rw [codeMatrix_letterMatrix]
      refine Col.digitOp (pow_pos hn _) ?_
      cases x.2 <;> assumption
    rw [wordMatrix_cons, map_mul, Matrix.mul_assoc]
    exact hx.mul ih d

/-- The columns of the tensor square of a matrix. -/
def squareCol (n : ℕ) (f : ℕ → List (ℕ × ℕ)) (j : ℕ) : List (ℕ × ℕ) :=
  tens 101 n (f (j % n)) (f (j / n))

/-- The tensor square of a matrix has these columns. -/
theorem col_square {n : ℕ} {P : Matrix (Fin n) (Fin n) (ZMod 101)} {f : ℕ → List (ℕ × ℕ)}
    (h : Col P f) :
    Col (pairMatrix fun x y : Fin n × Fin n => P x.1 y.1 * P x.2 y.2) (squareCol n f) := by
  intro i j
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => by
    have := i.isLt
    simp [e] at this
  rw [squareCol, vec_tens hn]
  simp [pairMatrix, h _ _, Fin.modNat, Fin.divNat]
  rfl

/-- The number of a pair of vectors of one colour among the pairs of all vectors. -/
def pairInColour (o n k : ℕ) : ℕ := o + k % n + 64 * (o + k / n)

/-- The image of a pair of one colour under the crossing of two cables, before and after the
change of basis. -/
noncomputable def crossSides (P : ℕ → List (ℕ × ℕ)) (o n : ℕ) (u : List (Fin (6 - 1) × Bool))
    (f : ℕ → List (ℕ × ℕ)) (j : ℕ) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  (wordCol 4 12 crossCol crossInvCol u (squareCol 64 P (pairInColour o n j)),
    app 101 (n * n) (fun k => squareCol 64 P (pairInColour o n k)) (f j))

/-- The entries whose quotient by `n` is `x`, moved to the row `c` of pairs. -/
noncomputable def select (n x c : ℕ) (v : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec [] (fun e _ ih => Bool.rec ih ((e.1 % n + n * c, e.2) :: ih) (Nat.beq (e.1 / n) x)) v

/-- The values of selected entries. -/
theorem vec_select {n : ℕ} (hn : 0 < n) (x c : ℕ) (v : List (ℕ × ℕ)) (k : ℕ) :
    vec 101 (select n x c v) k = if k / n = c then vec 101 v (k % n + n * x) else 0 := by
  induction v with
  | nil => simp [vec_nil, select]
  | cons e v ih =>
    have hs : select n x c (e :: v) = Bool.rec (select n x c v)
        ((e.1 % n + n * c, e.2) :: select n x c v) (Nat.beq (e.1 / n) x) := rfl
    rw [hs]
    by_cases hx : e.1 / n = x
    · rw [show Nat.beq (e.1 / n) x = true by simp [hx]]
      simp only
      rw [vec_cons, ih, vec_cons]
      have h1 : (e.1 % n + n * c) / n = c := by
        rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn), zero_add]
      by_cases hc : k / n = c
      · simp only [if_pos hc]
        refine congrArg (· + _) (if_congr ?_ rfl rfl)
        have := Nat.mod_add_div k n
        have := Nat.mod_add_div e.1 n
        rw [hc] at *
        rw [hx] at *
        omega
      · rw [if_neg hc, if_neg hc, if_neg fun e' => hc (by rw [← e', h1]), zero_add]
    · rw [show Nat.beq (e.1 / n) x = false from
        Bool.eq_false_iff.2 fun hb => hx (Nat.eq_of_beq_eq_true hb)]
      simp only
      rw [ih, vec_cons]
      have hne : e.1 ≠ k % n + n * x := fun e' => hx (by
        rw [e', Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn), zero_add])
      rw [if_neg hne, zero_add]

/-- The concatenation of the vectors of the numbers below `n`. -/
noncomputable def concatBelow (n : ℕ) (f : ℕ → List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  Nat.rec [] (fun i ih => List.rec ih (fun e _ r => e :: r) (f i)) n

/-- The values of a concatenation over an initial segment of the numbers. -/
theorem vec_concatBelow (n : ℕ) (f : ℕ → List (ℕ × ℕ)) (k : ℕ) :
    vec 101 (concatBelow n f) k = ∑ x : Fin n, vec 101 (f x) k := by
  induction n with
  | zero => simp [vec_nil, concatBelow]
  | succ n ih =>
    show vec 101 (List.rec (concatBelow n f) (fun e _ r => e :: r) (f n)) k = _
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih]
    induction f n with
    | nil => simp [vec_nil]
    | cons e v ihv =>
      show vec 101 (e :: _) k = _
      rw [vec_cons, ihv, vec_cons]
      ring

/-- The first stage of closing the last strand of `(1 ⊗ X) M (1 ⊗ Y)`, with `M` on the first two
strands: the contraction of `X` and `Y` over the last strand. -/
def preClose {n : ℕ} (μ : Fin n → ZMod 101)
    (X Y : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101) :=
  fun i j => ∑ x, μ x * ∑ x₁, Y (j.1, x₁) (j.2, x) * X (i.1, x) (i.2, x₁)

/-- The second stage: the contraction with the middle matrix. -/
def closeWith {n : ℕ} (Z G : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101) :=
  fun i j => ∑ c₂, ∑ c₁, G (i.2, c₁) (c₂, j.2) * Z (i.1, c₁) (j.1, c₂)

/-- The columns of `preClose`. -/
noncomputable def preCloseCol (n : ℕ) (μ : ℕ → ℕ) (X Y : ℕ → List (ℕ × ℕ)) (j : ℕ) : List (ℕ × ℕ) :=
  concatBelow n fun x =>
    app 101 (n * n)
      (fun e => match Nat.beq (e % n) (j % n) with
        | true => concatBelow n fun c => select n x c (X (c + n * (e / n)))
        | false => [])
      ((Y (j / n + n * x)).map fun e => (e.1, μ x * e.2 % 101))

/-- The columns of `closeWith`. -/
noncomputable def closeWithCol (n : ℕ) (Z G : ℕ → List (ℕ × ℕ)) (j : ℕ) : List (ℕ × ℕ) :=
  concatBelow n fun c₂ =>
    app 101 (n * n) (fun e => select n (e / n) (e % n) (Z (j % n + n * c₂))) (G (c₂ + n * (j / n)))

/-- The columns of `preClose` are computed by `preCloseCol`. -/
theorem col_preClose {n : ℕ} [NeZero n] {μ : Fin n → ZMod 101} {μ' : ℕ → ℕ}
    (hμ : ∀ x : Fin n, μ x = μ' x) (X Y : ℕ → List (ℕ × ℕ)) :
    Col (pairMatrix (preClose μ (colMatrix n X) (colMatrix n Y))) (preCloseCol n μ' X Y) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  intro i j
  obtain ⟨⟨i₂, i₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₂, j₁⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [pairMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [preClose, Prod.swap_prod_mk, colMatrix, preCloseCol, vec_concatBelow, vec_app,
    vec_scale, finProdFinEquiv_apply_val]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hj : ((j₁ : ℕ) + n * j₂) % n = j₁ ∧ ((j₁ : ℕ) + n * j₂) / n = j₂ :=
    ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₁.isLt],
      by rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j₁.isLt, zero_add]⟩
  have hi : ((i₁ : ℕ) + n * i₂) % n = i₁ ∧ ((i₁ : ℕ) + n * i₂) / n = i₂ :=
    ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i₁.isLt],
      by rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt i₁.isLt, zero_add]⟩
  rw [hμ, hj.1, hj.2, Finset.mul_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  have hk : ∀ y : Fin n, ((y : ℕ) + n * x₁) % n = y ∧ ((y : ℕ) + n * x₁) / n = x₁ := fun y =>
    ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt],
      by rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt y.isLt, zero_add]⟩
  rw [Finset.sum_eq_single j₁]
  · rw [finProdFinEquiv_apply_val, (hk j₁).1, (hk j₁).2, show Nat.beq (j₁ : ℕ) j₁ = true by simp]
    simp only [vec_concatBelow, vec_select hn, hi]
    rw [Finset.sum_eq_single i₂]
    · rw [if_pos rfl]
      ring
    · intro c _ hc
      rw [if_neg fun e => hc (Fin.ext e.symm)]
    · simp
  · intro y _ hy
    rw [finProdFinEquiv_apply_val, (hk y).1,
      show Nat.beq (y : ℕ) j₁ = false by
        cases h : Nat.beq (y : ℕ) j₁
        · rfl
        · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h)) hy]
    simp [vec_nil]
  · simp

/-- The columns of `closeWith` are computed by `closeWithCol`. -/
theorem col_closeWith {n : ℕ} [NeZero n] (Z G : ℕ → List (ℕ × ℕ)) :
    Col (pairMatrix (closeWith (colMatrix n Z) (colMatrix n G))) (closeWithCol n Z G) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  intro i j
  obtain ⟨⟨i₂, i₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₂, j₁⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [pairMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [closeWith, Prod.swap_prod_mk, colMatrix, closeWithCol, vec_concatBelow, vec_app,
    finProdFinEquiv_apply_val, vec_select hn]
  have hm : ∀ a b : Fin n, ((a : ℕ) + n * b) % n = a ∧ ((a : ℕ) + n * b) / n = b := fun a b =>
    ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt],
      by rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt a.isLt, zero_add]⟩
  simp only [hm]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_eq_single i₂]
  · rw [finProdFinEquiv_apply_val, (hm i₂ c₁).1, (hm i₂ c₁).2, if_pos rfl]
  · intro y _ hy
    rw [finProdFinEquiv_apply_val, (hm y c₁).1, if_neg fun e => hy (Fin.ext e.symm), mul_zero]
  · simp

/-- The value of a sparse vector at `K`, as a number. -/
def valueAt (K : ℕ) (v : List (ℕ × ℕ)) : ℕ :=
  v.foldr (fun e acc => match Nat.beq e.1 K with
    | true => (acc + e.2) % 101
    | false => acc) 0

/-- The number is the value. -/
theorem cast_valueAt (K : ℕ) (v : List (ℕ × ℕ)) : (valueAt K v : ZMod 101) = vec 101 v K := by
  unfold valueAt
  induction v with
  | nil => simp [vec_nil]
  | cons e v ih =>
    rw [List.foldr_cons, vec_cons, ← ih]
    cases h : Nat.beq e.1 K
    · rw [if_neg fun e' : e.1 = K => by simp [e'] at h, zero_add]
    · rw [if_pos (Nat.eq_of_beq_eq_true h)]
      simp [add_comm]

/-- The diagonal coefficient at `K` of `(Z ⊗ 1) (1 ⊗ D) W`, where `W` is a word on three
strands. -/
noncomputable def diagonalTerm (n d : ℕ) (w : List (Fin (3 - 1) × Bool)) (g g' Z D : ℕ → List (ℕ × ℕ))
    (K : ℕ) : ℕ :=
  valueAt K (app 101 (n ^ 3) (lift 1 (n * n) Z)
    ((app 101 (n ^ 3) (lift n (n * n) D) (wordCol n d g g' w [(K, 1)])).filter fun e =>
      Nat.beq (e.1 / (n * n)) (K / (n * n))))

/-- What `diagonalTerm` computes. -/
theorem cast_diagonalTerm {n : ℕ} [NeZero (n * n)] (d : ℕ) (w : List (Fin (3 - 1) × Bool))
    {R R' : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)} {g g' : ℕ → List (ℕ × ℕ)}
    (hR : Col (pairMatrix R) g) (hR' : Col (pairMatrix R') g')
    {MZ MD : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)} {Z D : ℕ → List (ℕ × ℕ)}
    (hZ : Col (pairMatrix MZ) Z) (hD : Col (pairMatrix MD) D) (k : Fin (n ^ 3)) :
    (diagonalTerm n d w g g' Z D k : ZMod 101) =
      codeMatrix n 3 (letterMatrix MZ MZ 3 ((0 : Fin 2), true) *
        letterMatrix MD MD 3 ((1 : Fin 2), true) * wordMatrix R R' 3 w) k k := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => NeZero.ne (n * n) (by rw [h, zero_mul])
  have h0 : Col (codeMatrix n 3 (letterMatrix MZ MZ 3 ((0 : Fin 2), true)))
      (lift 1 (n * n) Z) := by
    rw [codeMatrix_letterMatrix]
    simpa using Col.digitOp (N := n ^ 3) one_pos hZ
  have h1 : Col (codeMatrix n 3 (letterMatrix MD MD 3 ((1 : Fin 2), true)))
      (lift n (n * n) D) := by
    rw [codeMatrix_letterMatrix]
    simpa using Col.digitOp (N := n ^ 3) hn hD
  have hW : Col (codeMatrix n 3 (wordMatrix R R' 3 w))
      fun j => wordCol n d g g' w [(j, 1)] := by
    simpa using col_wordMatrix_mul hR hR' d col_one w
  rw [diagonalTerm, cast_valueAt, vec_app, Matrix.mul_assoc, map_mul, map_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : (codeMatrix n 3 (letterMatrix MD MD 3 ((1 : Fin 2), true)) *
      codeMatrix n 3 (wordMatrix R R' 3 w)) c k =
        vec 101 (app 101 (n ^ 3) (lift n (n * n) D) (wordCol n d g g' w [(k.val, 1)])) c := by
    rw [vec_app, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [h1 c b, hW b k, mul_comm]
  have hf : ∀ v : List (ℕ × ℕ), vec 101 (v.filter fun e =>
      Nat.beq (e.1 / (n * n)) (k.val / (n * n))) c =
        if c.val / (n * n) = k.val / (n * n) then vec 101 v c else 0 := by
    intro v
    induction v with
    | nil => simp [vec_nil]
    | cons e v ih =>
      by_cases he : e.1 / (n * n) = k.val / (n * n)
      · rw [List.filter_cons_of_pos (by simp [he]), vec_cons, ih, vec_cons]
        by_cases hec : e.1 = c.val
        · rw [hec] at he
          simp [hec, he]
        · simp [hec]
      · rw [List.filter_cons_of_neg (by simpa using he), ih, vec_cons]
        by_cases hec : e.1 = c.val
        · rw [← hec]
          simp [he]
        · simp [hec]
  rw [hf, ← hc, h0 k c]
  by_cases hck : c.val / (n * n) = k.val / (n * n)
  · rw [if_pos hck, mul_comm]
  · rw [if_neg hck, zero_mul]
    have hz : vec 101 (lift 1 (n * n) Z c) k.val = 0 := by
      rw [← h0 k c, codeMatrix_letterMatrix]
      simp [digitOp, Ne.symm hck]
    rw [hz, zero_mul]

end LinkPoly.MortonCromwell
