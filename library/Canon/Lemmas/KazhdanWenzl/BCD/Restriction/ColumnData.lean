/-
The data of the first column from the labels of a category.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Chain
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Column

/-!
# The data of the first column of a labelled category

Where the Jucys–Murphy elements commute with the idempotents of the columns `[1 ^ m]`, `m ≤ N`,
the weights and eigenvalues of the steps out of them are the data of a first column of length
`N`.

* `TubaWenzl.Tower.IsLabelled.colWeight_back`, `TubaWenzl.Tower.IsLabelled.colVal_back`: the
  step back along the column.
* `TubaWenzl.Tower.IsLabelled.isTriple`: the generating function at a column.
* `TubaWenzl.Tower.IsLabelled.exists_column_of_goodAt`: the data of a first column.
* `TubaWenzl.Tower.IsLabelled.colVal_colHook`: below the length the step to the side has the
  eigenvalue of the box `(0, 1)`.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat Filter

universe w v u

namespace TubaWenzl.Tower.IsLabelled

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {S : Set YoungDiagram} {Y : YoungDiagram → C} {P : Param k}
  {T : Tower P fun n => End (lpow (Y oneBox) n)}
  {p : ExactPairing (Y oneBox) (Y oneBox)} {γ : k} {c : T.IsLabelled p γ S}

/-- The step back up the column as a neighbour. -/
abbrev colPrev {n : ℕ} (hn : colDiagram n ∈ S) : BoxNbr S (colDiagram (n + 1)) :=
  ⟨colDiagram n, hn, (adjacent_colDiagram_succ n).symm⟩

/-- The step to the side as a neighbour. -/
abbrev colAside {n : ℕ} (h : colHook n ∈ S) : BoxNbr S (colDiagram (n + 1)) :=
  ⟨colHook n, h, adjacent_colHook n⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cup over a cap above a column meets only the step back to it. -/
theorem hsupp_colIdem {n : ℕ} (hn : colDiagram n ∈ S) (hn1 : colDiagram (n + 1) ∈ S) :
    ∀ l, l ≠ colPrev hn →
      c.colEdge (n + 1) hn1 l * (T.e n * T.incl (n + 1) (T.incl n (c.colIdem n hn))) = 0 ∧
        T.e n * T.incl (n + 1) (T.incl n (c.colIdem n hn)) * c.colEdge (n + 1) hn1 l = 0 :=
  fun l hl => e_mul_idem_eq_zero c.labelling c.power hn l.2.1
    (fun h => hl (Subtype.ext h.symm)) _ _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The weight of the step back is the inverse of that of the step down, which does not
vanish. -/
theorem colWeight_back {n : ℕ} (hn : colDiagram n ∈ S) (hn1 : colDiagram (n + 1) ∈ S)
    (hg : c.GoodAt n hn) :
    c.colWeight n hn (colDiagram (n + 1)) ≠ 0 ∧
      c.colWeight (n + 1) hn1 (colDiagram n) = (c.colWeight n hn (colDiagram (n + 1)))⁻¹ := by
  obtain ⟨h₁, h₂, -, -⟩ := (c.isSplitting n hn).back (c.isSplitting (n + 1) hn1)
    (i := colNext hn1) (hsupp_colIdem hn hn1) (c.cond_colEdge n hn (colNext hn1))
    (jm_mul_colEdge hg (colNext hn1)) (colEdge_mul_jm hg (colNext hn1))
  exact ⟨h₂, eq_inv_of_mul_eq_one_right
    (h₁ _ (c.cond_colEdge (n + 1) hn1 (colPrev hn)))⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The eigenvalue of the step back. -/
theorem colVal_back {n : ℕ} (hn : colDiagram n ∈ S) (hn1 : colDiagram (n + 1) ∈ S)
    (hg : c.GoodAt n hn) (hg1 : c.GoodAt (n + 1) hn1) :
    c.colVal (n + 1) hn1 (colDiagram n) = P.down (n + 1) := by
  obtain ⟨-, -, -, h₄⟩ := (c.isSplitting n hn).back (c.isSplitting (n + 1) hn1)
    (i := colNext hn1) (hsupp_colIdem hn hn1) (c.cond_colEdge n hn (colNext hn1))
    (jm_mul_colEdge hg (colNext hn1)) (colEdge_mul_jm hg (colNext hn1))
  refine ((c.isSplitting (n + 1) hn1).line (colPrev hn)).smul_injective ?_
  change c.colVal (n + 1) hn1 (colDiagram n) • c.colEdge (n + 1) hn1 (colPrev hn) =
    P.down (n + 1) • c.colEdge (n + 1) hn1 (colPrev hn)
  rw [← jm_mul_colEdge hg1 (colPrev hn), h₄ hg1, colVal_next hg hn1, P.conj_up]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The weight of the step to the side does not vanish if its diagram is a label. -/
theorem colWeight_colHook_ne_zero {n : ℕ} (hn : colDiagram (n + 1) ∈ S) (h : colHook n ∈ S)
    (hg : c.GoodAt (n + 1) hn) : c.colWeight (n + 1) hn (colHook n) ≠ 0 := by
  let j : BoxNbr S (colHook n) := ⟨colDiagram (n + 1), hn, (adjacent_colHook n).symm⟩
  obtain ⟨-, h₂, -, -⟩ := (c.isSplitting (n + 1) hn).back
    (isSplitting_boxRetract c.labelling c.power h
      (pushRetract (c.colRetract (n + 1) hn) (c.labelling.boxRetract hn (colAside h))))
    (i := colAside h) (j := j)
    (fun l hl => e_mul_idem_eq_zero c.labelling c.power hn l.2.1
      (fun he => hl (Subtype.ext he.symm)) _ _)
    (c.cond_colEdge (n + 1) hn (colAside h)) (jm_mul_colEdge hg (colAside h))
    (colEdge_mul_jm hg (colAside h))
  exact h₂

omit [IsAlgClosed k] [IsTensor k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A step that is none has the weight `0`. -/
theorem colWeight_eq_zero_of_notMem {n : ℕ} (hn : colDiagram n ∈ S) {μ : YoungDiagram}
    (hμ : μ ∉ S) :
    c.colWeight n hn μ = 0 :=
  dif_neg fun h => hμ h.1

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The weight of the step down from the empty diagram is the loop value. -/
theorem colWeight_zero (h0 : colDiagram 0 ∈ S) (h1 : colDiagram 1 ∈ S) :
    c.colWeight 0 h0 (colDiagram 1) = P.d := by
  refine (c.isLine 0 h0).smul_injective ?_
  change c.colWeight 0 h0 (colNext h1).1 • _ = _
  rw [← c.cond_colEdge 0 h0 (colNext h1), c.colEdge_next, c.colIdem_one, ← map_one (T.incl 0),
    T.cond_incl, c.colIdem_zero]

omit [IsAlgClosed k] [IsTensor k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The crossing on the step from `[1]` to `[2]`. -/
theorem g_mul_colEdge_one (hn : colDiagram 1 ∈ S) (h : colHook 0 ∈ S) :
    (T.g 0 : End (lpow (Y oneBox) 2)) * c.colEdge 1 hn (colAside h) =
      (P.q : k) • c.colEdge 1 hn (colAside h) := by
  refine c.power.g_mul_idem c.scale_ne _ ?_
  have key : ∀ μ, μ = twoRow →
      rSymbol k (Y oneBox) (Y oneBox) (Y μ) = (γ * P.q) • LinearMap.id := by
    rintro μ rfl
    exact c.eigenvalues.1.2
  exact key _ colHook_zero

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The eigenvalue of the step from `[1]` to `[2]`. -/
theorem colVal_one (hn : colDiagram 1 ∈ S) : c.colVal 1 hn (colHook 0) = P.q := by
  by_cases h : colHook 0 ∈ S
  swap
  · exact dif_neg fun h' => h h'.1
  let ν : BoxNbr S (colDiagram 1) := colAside h
  have hgq := g_mul_colEdge_one (c := c) hn h
  have h0 := c.colDiagram_mem_of_le hn zero_le_one
  have he : T.e 0 * c.colEdge 1 hn ν = 0 := by
    have := (e_mul_idem_eq_zero c.labelling c.power h0 h
      (colHook_ne_colDiagram 0 0).symm (c.colRetract 0 h0)
      (pushRetract (c.colRetract 1 hn) (c.labelling.boxRetract hn ν))).2
    rw [show (c.colRetract 0 h0).idem = 1 from c.colIdem_zero h0, map_one, map_one, mul_one]
      at this
    exact this
  have hj := T.jm_succ_mul_of_g_mul (n := 0) (a := 0) hgq he (by simp [jm])
  rw [jm_mul_colEdge (c.goodAt_one hn) ν] at hj
  refine ((c.isSplitting 1 hn).line ν).smul_injective ?_
  change c.colVal 1 hn ν.1 • c.colEdge 1 hn ν = (P.q : k) • c.colEdge 1 hn ν
  rw [hj]
  congr 1
  ring

variable [CharZero k]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The generating function at a column is the sum over the steps out of it. -/
theorem eventually_sum_eq_colGen : ∀ (n : ℕ) (hn : colDiagram n ∈ S),
    (∀ m ≤ n, ∀ hm, c.GoodAt m hm) → ∀ᶠ u in cofinite,
      ∑ ν : BoxNbr S (colDiagram n), c.colWeight n hn ν.1 / (u - c.colVal n hn ν.1) =
        P.colGen n u
  | 0, hn, hg => by
    have : Subsingleton (BoxNbr S (colDiagram 0)) :=
      ⟨fun x y => Subtype.ext (((adjacent_colDiagram_zero_iff _).1 x.2.2).trans
        ((adjacent_colDiagram_zero_iff _).1 y.2.2).symm)⟩
    have h1 : colDiagram 1 ∈ S := by rw [colDiagram_one]; exact c.labelling.2.1
    filter_upwards [Param.eventually_ne_cofinite (P.q : k),
      Param.eventually_ne_cofinite (P.down 0)] with u hu hd
    rw [Fintype.sum_subsingleton _ (colNext h1), colWeight_zero hn h1,
      colVal_next (hg 0 le_rfl hn) h1, P.colGen_zero hu hd, show P.up 0 = 0 from rfl, sub_zero]
  | n + 1, hn, hg => by
    have h0 := c.colDiagram_mem_of_le hn (Nat.le_succ n)
    have : ∀ m, Module.Finite k (End (lpow (Y oneBox) m)) :=
      fun m => IsLocallyFinite.finite_hom (k := k) _ _
    filter_upwards [(c.isSplitting n h0).eventually_recursion (c.isSplitting (n + 1) hn)
        (i := colNext hn) (c.cond_colEdge n h0) (jm_mul_colEdge (hg n (Nat.le_succ n) h0))
        (c.cond_colEdge (n + 1) hn) (jm_mul_colEdge (hg (n + 1) le_rfl hn)),
      eventually_sum_eq_colGen n h0 (fun m hm => hg m (by omega)), P.colGen_recursion n]
      with u hu hu' hrec
    rw [hu, hu', colVal_next (hg n (Nat.le_succ n) h0) hn]
    linear_combination -hrec

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The generating function at a column has three simple poles.** -/
theorem isTriple {n : ℕ} (hn : colDiagram (n + 1) ∈ S) (h0 : colDiagram n ∈ S)
    (hg : ∀ m ≤ n + 1, ∀ hm, c.GoodAt m hm) :
    P.IsTriple (n + 1) (c.colWeight n h0 (colDiagram (n + 1)))⁻¹
      (c.colWeight (n + 1) hn (colDiagram (n + 2))) (c.colWeight (n + 1) hn (colHook n))
      (c.colVal (n + 1) hn (colHook n)) := by
  classical
  filter_upwards [eventually_sum_eq_colGen (n + 1) hn hg] with u hu
  rw [← hu, sum_boxNbr_colDiagram h0
    (fun μ => c.colWeight (n + 1) hn μ / (u - c.colVal (n + 1) hn μ)),
    (colWeight_back h0 hn (hg n (Nat.le_succ n) h0)).2,
    colVal_back h0 hn (hg n (Nat.le_succ n) h0) (hg (n + 1) le_rfl hn)]
  congr 1
  · congr 1
    by_cases h : colDiagram (n + 2) ∈ S
    · rw [if_pos h, colVal_next (hg (n + 1) le_rfl hn) h]
    · rw [if_neg h, colWeight_eq_zero_of_notMem hn h, zero_div]
  · by_cases h : colHook n ∈ S
    · rw [if_pos h]
    · rw [if_neg h, colWeight_eq_zero_of_notMem hn h, zero_div]

omit [CharZero k] in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Two ascending steps in succession have different eigenvalues. -/
theorem colVal_colHook_ne_up {n : ℕ} (hn : colDiagram (n + 1) ∈ S) (h0 : colDiagram n ∈ S)
    (h : colHook n ∈ S) (hg : c.GoodAt n h0) (hg1 : c.GoodAt (n + 1) hn) :
    c.colVal (n + 1) hn (colHook n) ≠ P.up n := by
  intro hv
  set ν : BoxNbr S (colDiagram (n + 1)) := colAside h
  set x := c.colEdge (n + 1) hn ν with hx
  have hl := (c.isSplitting (n + 1) hn).incl_mul ν
  have hr := (c.isSplitting (n + 1) hn).mul_incl ν
  have hyl : T.incl (n + 1) (T.jm n) * x = P.up n • x := by
    conv_lhs => rw [hx, ← hl]
    rw [← mul_assoc, ← map_mul, c.jm_mul_colIdem, map_smul, smul_mul_assoc, hl]
  have hyr : x * T.incl (n + 1) (T.jm n) = P.up n • x := by
    have e : c.colIdem (n + 1) hn * T.jm n = P.up n • c.colIdem (n + 1) hn := by
      rw [← c.colEdge_next h0 hn, colEdge_mul_jm hg, colVal_next hg hn]
    conv_lhs => rw [hx, ← hr]
    rw [mul_assoc, ← map_mul, e, map_smul, mul_smul_comm, hr]
  have hjl : T.jm (n + 1) * x = P.up n • x := by
    rw [hx, jm_mul_colEdge hg1 ν]
    exact congrArg (· • _) hv
  have hjr : x * T.jm (n + 1) = P.up n • x := by
    rw [hx, colEdge_mul_jm hg1 ν]
    exact congrArg (· • _) hv
  have hEl : T.incl (n + 1) (T.incl n (c.colIdem n h0)) * x = x := by
    conv_lhs => rw [hx, ← hl, ← c.colEdge_next h0 hn]
    rw [← mul_assoc, ← map_mul, (c.isSplitting n h0).incl_mul, c.colEdge_next]
    exact hl
  have he : T.e n * x = 0 := by
    rw [← hEl, ← mul_assoc]
    exact (e_mul_idem_eq_zero c.labelling c.power h0 h
      (colHook_ne_colDiagram n n).symm _ _).2
  have hmul := congrArg (x * · * x) (T.g_mul_jm n)
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, smul_mul_assoc, mul_smul_comm] at hmul
  rw [mul_assoc x ((T.g n : End (lpow (Y oneBox) (n + 2))) * _) x,
    mul_assoc (T.g n : End (lpow (Y oneBox) (n + 2))), hyl, mul_smul_comm, mul_smul_comm,
    ← mul_assoc x (T.jm (n + 1)), hjr, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    mul_assoc x (_ * T.e n) x, mul_assoc _ (T.e n) x, he, mul_zero, mul_zero, add_zero,
    mul_assoc x _ x] at hmul
  have hxx : x * x = x := ((c.isSplitting (n + 1) hn).line ν).idem
  rw [hxx, eq_sub_iff_add_eq, add_eq_left] at hmul
  refine ((c.isSplitting (n + 1) hn).line ν).ne_zero (?_ : x = 0)
  have hne := (c.isSplitting (n + 1) hn).one_add_eta_mul_ne_zero hjl
  apply (smul_eq_zero.1 (?_ : (1 + P.eta * P.up n) • x = 0)).resolve_left hne
  rw [add_smul, one_smul, mul_smul]
  exact hmul

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The data of the first column**, where the Jucys–Murphy elements commute with its
idempotents. -/
theorem exists_column_of_goodAt {N : ℕ} (h2N : 2 ≤ N) (hN : colDiagram N ∈ S)
    (hHook : ∀ j, colDiagram (j + 2) ∈ S → colHook j ∈ S)
    (hg : ∀ m ≤ N, ∀ hm, c.GoodAt m hm) :
    ∃ C : Column P N, (colHook (N - 1) ∉ S → C.side N = 0) ∧
      (colHook (N - 1) ∈ S → C.side N ≠ 0) ∧ (colDiagram (N + 1) ∉ S → C.out N = 0) ∧
      ∀ n (hn : colDiagram (n + 1) ∈ S), n + 1 ≤ N →
        C.val (n + 1) = c.colVal (n + 1) hn (colHook n) := by
  classical
  have hmem : ∀ {m}, m ≤ N → colDiagram m ∈ S := fun hm => c.colDiagram_mem_of_le hN hm
  have h0 := hmem (Nat.zero_le N)
  have h1 := hmem (show 1 ≤ N by omega)
  let out : ℕ → k := fun n =>
    if h : colDiagram n ∈ S then c.colWeight n h (colDiagram (n + 1)) else 0
  let side : ℕ → k := fun n =>
    if h : colDiagram n ∈ S then c.colWeight n h (colHook (n - 1)) else 0
  let val : ℕ → k := fun n =>
    if h : colDiagram n ∈ S then c.colVal n h (colHook (n - 1)) else P.q
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  refine ⟨{ out := out, side := side, val := val, two_le := h2N, out_zero := ?_, val_one := ?_,
            out_ne := ?_, side_ne := ?_, step := ?_, gen := ?_ }, ?_, ?_, ?_, ?_⟩
  · exact (dif_pos h0).trans (colWeight_zero h0 h1)
  · exact (dif_pos h1).trans (colVal_one h1)
  · intro n hn
    simp only [out, dif_pos (hmem hn.le)]
    exact (colWeight_back (hmem hn.le) (hmem hn) (hg n hn.le _)).1
  · intro n h1n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp only [side, dif_pos (hmem hn.le)]
    exact colWeight_colHook_ne_zero (hmem hn.le) (hHook j (hmem hn)) (hg _ hn.le _)
  · intro n hn hs
    simp only [side, val, dif_pos (hmem hn), Nat.add_sub_cancel] at hs ⊢
    have h : colHook n ∈ S := by_contra fun h => hs (colWeight_eq_zero_of_notMem (hmem hn) h)
    exact colVal_colHook_ne_up (hmem hn) (hmem (by omega)) h (hg n (by omega) _) (hg _ hn _)
  · intro n h1n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp only [out, side, val, dif_pos (hmem hn), Nat.add_sub_cancel,
      dif_pos (hmem (show j ≤ M + 1 by omega))]
    exact isTriple (hmem hn) _ fun m hm => hg m (by omega)
  · intro h
    simp only [side, dif_pos hN, Nat.add_sub_cancel] at h ⊢
    exact colWeight_eq_zero_of_notMem hN h
  · intro h
    simp only [side, dif_pos hN, Nat.add_sub_cancel] at h ⊢
    exact colWeight_colHook_ne_zero hN h (hg _ le_rfl _)
  · intro h
    simp only [out, dif_pos hN]
    exact colWeight_eq_zero_of_notMem hN h
  · intro n hn _
    simp only [val, dif_pos hn, Nat.add_sub_cancel]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Below the length of a column the step to the side has the eigenvalue of the box
`(0, 1)`. -/
theorem colVal_colHook {N n : ℕ} (hN : colDiagram N ∈ S) (hlt : n + 1 < N)
    (hHook : ∀ j, colDiagram (j + 2) ∈ S → colHook j ∈ S)
    (hg : ∀ m ≤ N, ∀ hm, c.GoodAt m hm) (h1 : P.shifted 1 ≠ 0)
    (hn : colDiagram (n + 1) ∈ S) : c.colVal (n + 1) hn (colHook n) = P.q := by
  obtain ⟨C, -, -, -, hv⟩ := exists_column_of_goodAt (show 2 ≤ N by omega) hN hHook hg
  have h2 := P.qz_two_ne_zero_of_sq_ne c.q_sq_ne
  rw [← hv n hn hlt.le]
  refine (C.gen (n + 1) (by omega) hlt.le).val_eq ?_
  rw [P.colPoly_side]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero P.q.ne_zero (inv_ne_zero P.r.ne_zero))
    (C.shifted_two_add_one_ne h2 h1).1) (C.qz_ne_zero h2 h1 (by omega) hlt.le))
    (C.ne_zero_below h2 h1 (by omega) hlt).2

end TubaWenzl.Tower.IsLabelled
