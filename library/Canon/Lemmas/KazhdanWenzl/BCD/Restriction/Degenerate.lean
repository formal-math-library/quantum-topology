/-
The side paths of a first column at `q = ±1`.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.ColumnData

/-!
# Coinciding eigenvalues along the first column at `q = ±1`

At `q = ±1` the Jucys–Murphy element could fail to separate the step down from the column
`[1 ^ n]` from the step to the side, namely if both had the eigenvalue `-n q`. Following the two
paths to `[2, 1 ^ (n - 1)]` that avoid `[1 ^ n]` this is impossible for `4 ≤ n`, and for `n = 2`
and `n = 3` it forces that products of the labels `[2]` and `[1, 1]` miss diagrams of four boxes.

* `TubaWenzl.Tower.IsLabelled.exists_g_hookRetract`,
  `TubaWenzl.Tower.IsLabelled.exists_g_sideRetract`: the crossings on the two paths.
* `TubaWenzl.Tower.IsLabelled.hom_eq_zero_of_colVal_two`,
  `TubaWenzl.Tower.IsLabelled.hom_eq_zero_of_colVal_three`,
  `TubaWenzl.Tower.IsLabelled.colVal_ne_up`: the three conclusions.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u

namespace TubaWenzl

namespace Param

variable {k : Type w} [Field k] {P : Param k}

/-- For `η = 0` the parameter `q` squares to `1`. -/
theorem q_mul_q_of_eta (hη : P.eta = 0) : (P.q : k) * P.q = 1 := by
  rw [eta, sub_eq_zero] at hη
  nth_rw 2 [hη]
  exact mul_inv_cancel₀ P.q.ne_zero

/-- For `η = 0` the eigenvalue of the step down the first column is `-n q`. -/
theorem up_of_eta (hη : P.eta = 0) : ∀ n : ℕ, P.up n = -((n : k) * P.q)
  | 0 => by simp [up, content]
  | n + 1 => by
    have h := hη
    rw [eta, sub_eq_zero] at h
    rw [up_succ, below, up_of_eta hη n, sq, q_mul_q_of_eta hη, ← h]
    push_cast
    ring

/-- A solution of `s - s⁻¹ = η = 0` is `q` or `-q`. -/
theorem eq_q_or_neg_q {s : k} (hη : P.eta = 0) (hs : s ≠ 0) (h : s - s⁻¹ = P.eta) :
    s = P.q ∨ s = -(P.q : k) := by
  refine mul_self_eq_mul_self_iff.1 ?_
  rw [q_mul_q_of_eta hη]
  rw [hη, sub_eq_zero] at h
  nth_rw 2 [h]
  exact mul_inv_cancel₀ hs

end Param

namespace Tower

section General

variable {k : Type w} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] (T : Tower P A)

/-- For `η = 0` each crossing is its own inverse. -/
theorem g_inv_of_eta (hη : P.eta = 0) (n : ℕ) :
    (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) = T.g n := by
  have h := T.skein n
  rw [hη, zero_smul, sub_eq_zero] at h
  exact h.symm

/-- For `η = 0` the relation of a Jucys–Murphy element with a crossing on its right. -/
theorem jm_succ_mul_g_of_eta (hη : P.eta = 0) (n : ℕ) :
    T.jm (n + 1) * (T.g n : A (n + 2)) =
      (T.g n : A (n + 2)) * T.incl (n + 1) (T.jm n) + (1 - T.e n) := by
  have h := (T.jm_succ_mul_g_inv n).1
  rwa [g_inv_of_eta T hη] at h

/-- For `η = 0` the relation of a Jucys–Murphy element with a crossing on its left. -/
theorem g_mul_jm_of_eta (hη : P.eta = 0) (n : ℕ) :
    (T.g n : A (n + 2)) * T.incl (n + 1) (T.jm n) = T.jm (n + 1) * T.g n - 1 + T.e n := by
  rw [T.g_mul_jm, hη, zero_smul, zero_smul, add_zero, add_zero, map_one, one_mul]

end General

namespace IsLabelled

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {S : Set YoungDiagram} {Y : YoungDiagram → C} {P : Param k}
  {T : Tower P fun n => End (lpow (Y oneBox) n)}
  {p : ExactPairing (Y oneBox) (Y oneBox)} {γ : k} (c : T.IsLabelled p γ S)

/-- The hook after the next as a neighbour of a hook. -/
abbrev hookNext {n : ℕ} (h : colHook (n + 1) ∈ S) : BoxNbr S (colHook n) :=
  ⟨colHook (n + 1), h, adjacent_colHook_succ n⟩

/-- The hook as a summand of the tensor power, along the column. -/
noncomputable def sideRetract {n : ℕ} (hn : colDiagram (n + 1) ∈ S) (h : colHook n ∈ S) :
    Retract (Y (colHook n)) (lpow (Y oneBox) (n + 2)) :=
  pushRetract (c.colRetract (n + 1) hn) (c.labelling.boxRetract hn (colAside h))

/-- The next hook as a summand of the tensor power, along the previous one. -/
noncomputable def hookRetract {n : ℕ} (hn : colDiagram (n + 1) ∈ S) (h : colHook n ∈ S)
    (h' : colHook (n + 1) ∈ S) : Retract (Y (colHook (n + 1))) (lpow (Y oneBox) (n + 3)) :=
  pushRetract (c.sideRetract hn h) (c.labelling.boxRetract h (hookNext h'))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The idempotent of the hook absorbs that of the step to the side on both sides. -/
theorem incl_sideRetract_mul {n : ℕ} (hn : colDiagram (n + 1) ∈ S) (h : colHook n ∈ S)
    (h' : colHook (n + 1) ∈ S) :
    T.incl (n + 2) (c.sideRetract hn h).idem * (c.hookRetract hn h h').idem =
        (c.hookRetract hn h h').idem ∧
      (c.hookRetract hn h h').idem * T.incl (n + 2) (c.sideRetract hn h).idem =
        (c.hookRetract hn h h').idem :=
  ⟨(isSplitting_boxRetract c.labelling c.power h (c.sideRetract hn h)).incl_mul (hookNext h'),
    (isSplitting_boxRetract c.labelling c.power h (c.sideRetract hn h)).mul_incl (hookNext h')⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The idempotent of the column is orthogonal to that of the step to the side. -/
theorem colIdem_mul_sideRetract {n : ℕ} (hn : colDiagram (n + 2) ∈ S)
    (hn1 : colDiagram (n + 1) ∈ S) (h : colHook n ∈ S) :
    c.colIdem (n + 2) hn * (c.sideRetract hn1 h).idem = 0 := by
  have e := (c.isSplitting (n + 1) hn1).ortho (colNext hn) (colAside h)
    (fun e => colHook_ne_colDiagram _ _ (congrArg Subtype.val e).symm) 1
  rwa [mul_one, colEdge_next] at e

variable {c} [CharZero k] (hη : P.eta = 0)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hη in
/-- **The crossing on the path along the previous hook**, if the eigenvalue of the step to the
side is that of the step down. -/
theorem exists_g_hookRetract {m : ℕ} (hn : colDiagram (m + 2) ∈ S)
    (hn1 : colDiagram (m + 1) ∈ S) (h : colHook m ∈ S) (h' : colHook (m + 1) ∈ S)
    (hg1 : c.GoodAt (m + 1) hn1) (hg2 : c.GoodAt (m + 2) hn)
    (hq : c.colVal (m + 1) hn1 (colHook m) = P.q)
    (hv : c.colVal (m + 2) hn (colHook (m + 1)) = P.up (m + 2)) :
    ∃ t : k, (t = P.q ∨ t = -(P.q : k)) ∧
      (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * (c.hookRetract hn1 h h').idem =
        t • (c.hookRetract hn1 h h').idem ∧
      T.jm (m + 2) * (c.hookRetract hn1 h h').idem =
        ((P.q : k) + t) • (c.hookRetract hn1 h h').idem := by
  classical
  set pB := (c.hookRetract hn1 h h').idem with hpB
  set pA := (c.sideRetract hn h').idem with hpA
  have hlB : IsLineIdempotent k pB := isLineIdempotent_idem c.labelling h' _
  obtain ⟨hQB, hBQ⟩ := c.incl_sideRetract_mul hn1 h h'
  rw [← hpB] at hQB hBQ
  have hzQ : T.incl (m + 1) (c.colIdem (m + 1) hn1) * (c.sideRetract hn1 h).idem =
      (c.sideRetract hn1 h).idem := (c.isSplitting (m + 1) hn1).incl_mul (colAside h)
  have hzB : T.incl (m + 2) (T.incl (m + 1) (c.colIdem (m + 1) hn1)) * pB = pB := by
    conv_lhs => rw [← hQB]
    rw [← mul_assoc, ← map_mul, hzQ, hQB]
  have hsum : ∀ a, T.incl (m + 2) (T.incl (m + 1) (c.colIdem (m + 1) hn1)) * a * pB =
      pA * a * pB + pB * a * pB := fun a => by
    rw [← (c.isSplitting (m + 1) hn1).sum, map_sum, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_eq_add (colNext hn) (colAside h)
        (fun e => colHook_ne_colDiagram _ _ (congrArg Subtype.val e).symm)]
    · congr 1
      · exact incl_idem_mul_eq_child c.labelling c.power hn (c.colRetract (m + 2) hn)
          (colAside h') (c.hookRetract hn1 h h') a
      · exact incl_idem_mul_eq_child c.labelling c.power h (c.sideRetract hn1 h)
          (hookNext h') (c.hookRetract hn1 h h') a
    · intro σ _ hσ
      refine (incl_idem_mul_eq_zero c.labelling c.power σ.2.1 h' ?_ _
        (c.hookRetract hn1 h h') a).1
      rcases (adjacent_colDiagram_iff m _).1 σ.2.2 with e | e | e
      · refine e ▸ not_adjacent_of_card ?_
        rw [card_colDiagram, card_colHook]
        omega
      · exact absurd (Subtype.ext e) hσ.1
      · exact absurd (Subtype.ext e) hσ.2
    · exact fun e => absurd (Finset.mem_univ _) e
    · exact fun e => absurd (Finset.mem_univ _) e
  have heB : T.e (m + 1) * pB = 0 := by
    rw [← hzB, ← mul_assoc]
    exact (e_mul_idem_eq_zero c.labelling c.power hn1 h'
      (colHook_ne_colDiagram _ _).symm _ _).2
  have hyB : T.incl (m + 2) (T.jm (m + 1)) * pB = (P.q : k) • pB := by
    conv_lhs => rw [← hQB]
    rw [← mul_assoc, ← map_mul,
      show T.jm (m + 1) * (c.sideRetract hn1 h).idem = (P.q : k) • (c.sideRetract hn1 h).idem
        from (jm_mul_colEdge hg1 (colAside h)).trans (by rw [hq]; rfl),
      map_smul, smul_mul_assoc, hQB]
  have hAB : pA * pB = 0 := by
    have hAz : pA * T.incl (m + 2) (c.colIdem (m + 2) hn) = pA :=
      (c.isSplitting (m + 2) hn).mul_incl (colAside h')
    rw [← hAz, ← hQB, mul_assoc, ← mul_assoc (T.incl (m + 2) _), ← map_mul,
      c.colIdem_mul_sideRetract hn hn1 h, map_zero, zero_mul, mul_zero]
  have hAy : pA * T.jm (m + 2) = P.up (m + 2) • pA := by
    rw [hpA, ← hv]
    exact colEdge_mul_jm hg2 (colAside h')
  have hA : pA * (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * pB = 0 := by
    have e := congrArg (pA * · * pB) (T.g_mul_jm_of_eta hη (m + 1))
    simp only [mul_sub, mul_add, sub_mul, add_mul, mul_one, hAB] at e
    rw [mul_assoc pA (_ * T.incl (m + 2) _), mul_assoc _ (T.incl (m + 2) _), hyB,
      mul_assoc pA (T.e (m + 1)), heB, mul_zero, add_zero, sub_zero, ← mul_assoc pA (T.jm (m + 2)),
      hAy, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      ← sub_eq_zero, ← sub_smul] at e
    refine (smul_eq_zero.1 e).resolve_left ?_
    rw [Param.up_of_eta hη, sub_neg_eq_add, ← one_add_mul]
    exact mul_ne_zero (by norm_cast) P.q.ne_zero
  obtain ⟨t, ht⟩ := hlB.corner (T.g (m + 1) : End (lpow (Y oneBox) (m + 3)))
  have hg : (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * pB = t • pB := by
    calc _ = T.incl (m + 2) (T.incl (m + 1) (c.colIdem (m + 1) hn1)) *
          (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * pB := by
          rw [← (T.commute_g (m + 1) _).eq, mul_assoc, hzB]
      _ = t • pB := by rw [hsum, hA, zero_add, ht]
  have htq := (T.g_scalar_relation hlB.ne_zero hg heB)
  have htt := Param.eq_q_or_neg_q hη htq.1 htq.2
  refine ⟨t, htt, hg, ?_⟩
  rw [T.jm_succ_mul_of_g_mul hg heB hyB]
  congr 1
  have := Param.q_mul_q_of_eta hη
  rcases htt with rfl | rfl <;> linear_combination (P.q : k) * this

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hη in
/-- **The crossing one strand below on the step to the side.** -/
theorem exists_g_sideRetract {m : ℕ} (hn : colDiagram (m + 2) ∈ S)
    (hn1 : colDiagram (m + 1) ∈ S) (h0 : colHook m ∈ S) (h : colHook (m + 1) ∈ S)
    (hg2 : c.GoodAt (m + 2) hn) (hq : c.colVal (m + 2) hn (colHook (m + 1)) = P.q) :
    ∃ κ l : k, l ≠ 0 ∧ ∃ y : End (lpow (Y oneBox) (m + 3)),
      y = (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * (c.sideRetract hn h).idem -
        κ • (c.sideRetract hn h).idem ∧
      T.incl (m + 2) (c.sideRetract hn1 h0).idem * y = y ∧
      T.jm (m + 2) * y = P.up (m + 1) • y ∧
      (c.sideRetract hn h).idem * (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * y =
        l • (c.sideRetract hn h).idem := by
  classical
  set Q := (c.sideRetract hn h).idem with hQ
  set Z := (c.sideRetract hn1 h0).idem with hZ
  set y := T.incl (m + 2) Z * (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * Q with hy
  have hlQ : IsLineIdempotent k Q := isLineIdempotent_idem c.labelling h _
  have hlZ : IsLineIdempotent k Z := isLineIdempotent_idem c.labelling h0 _
  have hEQ : T.incl (m + 2) (c.colIdem (m + 2) hn) * Q = Q :=
    (c.isSplitting (m + 2) hn).incl_mul (colAside h)
  have hQE : Q * T.incl (m + 2) (c.colIdem (m + 2) hn) = Q :=
    (c.isSplitting (m + 2) hn).mul_incl (colAside h)
  have hzQ : T.incl (m + 2) (T.incl (m + 1) (c.colIdem (m + 1) hn1)) * Q = Q := by
    conv_lhs => rw [← hEQ]
    rw [← mul_assoc, ← map_mul]
    conv_lhs => rw [← c.colEdge_next hn1 hn, (c.isSplitting (m + 1) hn1).incl_mul, c.colEdge_next]
    exact hEQ
  obtain ⟨κ, hκ⟩ := hlQ.corner (T.g (m + 1) : End (lpow (Y oneBox) (m + 3)))
  have hgQ : (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * Q = κ • Q + y := by
    calc _ = T.incl (m + 2) (T.incl (m + 1) (c.colIdem (m + 1) hn1)) *
          (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * Q := by
          rw [← (T.commute_g (m + 1) _).eq, mul_assoc, hzQ]
      _ = _ := by
        rw [← (c.isSplitting (m + 1) hn1).sum, map_sum, Finset.sum_mul, Finset.sum_mul,
          Finset.sum_eq_add (colNext hn) (colAside h0)
            (fun e => colHook_ne_colDiagram _ _ (congrArg Subtype.val e).symm)]
        · congr 1
          exact (incl_idem_mul_eq_child c.labelling c.power hn (c.colRetract (m + 2) hn)
            (colAside h) (c.sideRetract hn h) _).trans hκ
        · intro σ _ hσ
          refine (incl_idem_mul_eq_zero c.labelling c.power σ.2.1 h ?_ _
            (c.sideRetract hn h) _).1
          rcases (adjacent_colDiagram_iff m _).1 σ.2.2 with e | e | e
          · refine e ▸ not_adjacent_of_card ?_
            rw [card_colDiagram, card_colHook]
            omega
          · exact absurd (Subtype.ext e) hσ.1
          · exact absurd (Subtype.ext e) hσ.2
        · exact fun e => absurd (Finset.mem_univ _) e
        · exact fun e => absurd (Finset.mem_univ _) e
  have heQ : T.e (m + 1) * Q = 0 := by
    rw [← hzQ, ← mul_assoc]
    exact (e_mul_idem_eq_zero c.labelling c.power hn1 h (colHook_ne_colDiagram _ _).symm _ _).2
  have hQy : Q * y = 0 := by
    have e : T.incl (m + 2) (c.colIdem (m + 2) hn) * T.incl (m + 2) Z = 0 := by
      rw [← map_mul, c.colIdem_mul_sideRetract hn hn1 h0, map_zero]
    calc Q * y = Q * T.incl (m + 2) (c.colIdem (m + 2) hn) * y := by rw [hQE]
      _ = Q * (T.incl (m + 2) (c.colIdem (m + 2) hn) * T.incl (m + 2) Z) *
          (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * Q := by simp only [hy, mul_assoc]
      _ = 0 := by rw [e, mul_zero, zero_mul, zero_mul]
  have hYQ : T.incl (m + 2) (T.jm (m + 1)) * Q = P.up (m + 1) • Q := by
    conv_lhs => rw [← hEQ]
    rw [← mul_assoc, ← map_mul, c.jm_mul_colIdem (m + 1) hn, map_smul, smul_mul_assoc, hEQ]
  have hjQ : T.jm (m + 2) * Q = (P.q : k) • Q :=
    (jm_mul_colEdge hg2 (colAside h)).trans (by rw [hq]; rfl)
  have hQj : Q * T.jm (m + 2) = (P.q : k) • Q :=
    (colEdge_mul_jm hg2 (colAside h)).trans (by rw [hq]; rfl)
  have hjg : T.jm (m + 2) * ((T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * Q) =
      P.up (m + 1) • (κ • Q + y) + Q := by
    rw [← mul_assoc, T.jm_succ_mul_g_of_eta hη (m + 1), add_mul, mul_assoc, hYQ, mul_smul_comm,
      hgQ, sub_mul, one_mul, heQ, sub_zero]
  have hk : ((m : k) + 2) * P.q * κ = 1 := by
    have e := congrArg (Q * ·) hjg
    simp only [mul_add, mul_smul_comm, hlQ.idem, hQy, add_zero] at e
    rw [← mul_assoc, hQj, smul_mul_assoc, ← mul_assoc, hκ, smul_smul, smul_smul] at e
    nth_rw 3 [← one_smul k Q] at e
    rw [← add_smul] at e
    have e' := hlQ.smul_injective e
    rw [Param.up_of_eta hη] at e'
    push_cast at e'
    linear_combination e'
  have hyk : y = (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * Q - κ • Q :=
    eq_sub_of_add_eq' hgQ.symm
  have hjy : T.jm (m + 2) * y = P.up (m + 1) • y := by
    rw [hyk, mul_sub, mul_smul_comm, hjg, hjQ, hgQ, add_sub_cancel_left, smul_add, smul_smul,
      smul_smul]
    have : P.up (m + 1) * κ + 1 = κ * P.q := by
      rw [Param.up_of_eta hη]
      push_cast
      linear_combination -hk
    rw [← this, add_smul, one_smul]
    abel
  have hl : Q * (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * y = (1 - κ * κ) • Q := by
    have hgg : (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * T.g (m + 1) = 1 := by
      have e := (T.g (m + 1)).mul_inv
      rwa [g_inv_of_eta T hη] at e
    rw [hyk, mul_sub, mul_smul_comm, hκ, smul_smul, sub_smul, one_smul, ← mul_assoc,
      mul_assoc Q, hgg, mul_one, hlQ.idem]
  refine ⟨κ, 1 - κ * κ, fun e => ?_, y, hyk, ?_, hjy, hl⟩
  · have hsq : ((m : k) + 2) ^ 2 = 1 := by
      have := Param.q_mul_q_of_eta hη
      linear_combination (((m : k) + 2) * P.q * κ + 1) * hk + ((m : k) + 2) ^ 2 * e +
        (-((m : k) + 2) ^ 2 * κ * κ) * this
    have : (m + 2) * (m + 2) = 1 := by rw [← sq]; exact_mod_cast hsq
    have := Nat.eq_one_of_mul_eq_one_right this
    omega
  · rw [hy, ← mul_assoc, ← mul_assoc, ← map_mul, hlZ.idem]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hη in
/-- The step down and the step to the side from a column of at least three boxes have the same
eigenvalue only at three boxes, and then the crossing is `q` on the path along `[2]`. -/
theorem eq_zero_and_g_mul {m : ℕ} (hn : colDiagram (m + 3) ∈ S) (h0 : colHook m ∈ S)
    (h : colHook (m + 1) ∈ S) (h' : colHook (m + 2) ∈ S)
    (hg : ∀ j ≤ m + 3, ∀ hj, c.GoodAt j hj) (hn2 : colDiagram (m + 2) ∈ S)
    (hn1 : colDiagram (m + 1) ∈ S) (hq : c.colVal (m + 2) hn2 (colHook (m + 1)) = P.q)
    (hv : c.colVal (m + 3) hn (colHook (m + 2)) = P.up (m + 3)) :
    m = 0 ∧ ∀ x : End (lpow (Y oneBox) (m + 4)),
      T.incl (m + 3) (T.incl (m + 2) (c.sideRetract hn1 h0).idem) * x = x →
        x * (c.hookRetract hn2 h h').idem = x →
          (T.g (m + 2) : End (lpow (Y oneBox) (m + 4))) * x = (P.q : k) • x := by
  obtain ⟨t, ht, -, hjB⟩ := exists_g_hookRetract hη hn hn2 h h' (hg _ (by omega) _)
    (hg _ le_rfl _) hq hv
  obtain ⟨κ, l, hl0, y, hyk, hZy, hjy, hQgy⟩ := exists_g_sideRetract hη hn2 hn1 h0 h
    (hg _ (by omega) _) hq
  set Z := (c.sideRetract hn1 h0).idem with hZ
  set Q := (c.sideRetract hn2 h).idem with hQ
  set pB := (c.hookRetract hn2 h h').idem with hpB
  have hlB : IsLineIdempotent k pB := isLineIdempotent_idem c.labelling h' _
  obtain ⟨hQB, -⟩ := c.incl_sideRetract_mul hn2 h h'
  rw [← hpB, ← hQ] at hQB
  set t' := pushRetract (c.hookRetract hn1 h0 h) (c.labelling.boxRetract h (hookNext h'))
    with ht'
  have hlC : IsLineIdempotent k t'.idem := isLineIdempotent_idem c.labelling h' _
  have hpath : ∀ a, T.incl (m + 3) (T.incl (m + 2) Z) * a * pB = t'.idem * a * pB := fun a => by
    rw [hZ, incl_incl_idem_mul c.labelling c.power h0 h' (c.sideRetract hn1 h0) (hookNext h)
      (fun σ hσ hadj => hσ (Subtype.ext (eq_colHook_of_adjacent σ.2.2 hadj)))
      (c.hookRetract hn2 h h') a]
    exact incl_idem_mul_eq_child c.labelling c.power h (c.hookRetract hn1 h0 h) (hookNext h')
      (c.hookRetract hn2 h h') a
  obtain ⟨lam, hlam⟩ := hlC.corner (T.g (m + 2) : End (lpow (Y oneBox) (m + 4)))
  have hspace : ∀ x, T.incl (m + 3) (T.incl (m + 2) Z) * x = x → x * pB = x →
      (T.g (m + 2) : End (lpow (Y oneBox) (m + 4))) * x = lam • x := fun x hx hxB => by
    have hCx : t'.idem * x = x := by
      conv_lhs => rw [← hxB, ← mul_assoc, ← hpath, mul_assoc, hxB, hx]
    calc _ = T.incl (m + 3) (T.incl (m + 2) Z) *
          ((T.g (m + 2) : End (lpow (Y oneBox) (m + 4))) * x) * pB := by
          rw [← mul_assoc _ _ x, ← (T.commute_g (m + 2) Z).eq, mul_assoc, mul_assoc,
            ← mul_assoc _ x pB, hx, hxB]
      _ = t'.idem * ((T.g (m + 2) : End (lpow (Y oneBox) (m + 4))) * (t'.idem * x)) * pB := by
          rw [hpath, hCx]
      _ = lam • x := by
          rw [← mul_assoc _ t'.idem x, ← mul_assoc t'.idem, ← mul_assoc t'.idem, hlam,
            smul_mul_assoc, smul_mul_assoc, hCx, hxB]
  set x := T.incl (m + 3) y * pB with hx
  have hxZ : T.incl (m + 3) (T.incl (m + 2) Z) * x = x := by
    rw [hx, ← mul_assoc, ← map_mul, hZy]
  have hxB : x * pB = x := by rw [hx, mul_assoc, hlB.idem]
  have hx0 : x ≠ 0 := fun e => by
    have e' := congrArg (T.incl (m + 3) (Q * (T.g (m + 1) : End (lpow (Y oneBox) (m + 3)))) * ·) e
    rw [mul_zero] at e'
    simp only [hx] at e'
    rw [← mul_assoc, ← map_mul, hQgy, map_smul, smul_mul_assoc, hQB, smul_eq_zero] at e'
    exact e'.elim hl0 hlB.ne_zero
  have hex : T.e (m + 2) * x = 0 := by
    rw [← hxZ, ← hxB, ← mul_assoc, ← mul_assoc]
    exact e_mul_mul_idem_eq_zero c.labelling c.power h0 h'
      (fun e => by have := congrArg YoungDiagram.card e; simp only [card_colHook] at this; omega)
      (c.sideRetract hn1 h0) (c.hookRetract hn2 h h') x
  have hYx : T.incl (m + 3) (T.jm (m + 2)) * x = P.up (m + 1) • x := by
    rw [hx, ← mul_assoc, ← map_mul, hjy, map_smul, smul_mul_assoc]
  have hjx : T.jm (m + 3) * x = ((P.q : k) + t) • x := by
    have e : x = T.incl (m + 3) (T.g (m + 1) : End (lpow (Y oneBox) (m + 3))) * pB - κ • pB := by
      rw [hx, hyk, map_sub, sub_mul, map_mul, mul_assoc, hQB, map_smul, smul_mul_assoc, hQB]
    rw [e, mul_sub, ← mul_assoc, (T.commute_jm_g (m + 1)).eq, mul_assoc, mul_smul_comm, hjB,
      mul_smul_comm, smul_sub, smul_comm]
  have hlg := T.g_scalar_relation hx0 (hspace x hxZ hxB) hex
  have hll := Param.eq_q_or_neg_q hη hlg.1 hlg.2
  have hmain : ((m : k) + 2) * P.q = lam - t := by
    have e := hjx.symm.trans (T.jm_succ_mul_of_g_mul (hspace x hxZ hxB) hex hYx)
    have e' := smul_left_injective k hx0 e
    rw [Param.up_of_eta hη] at e'
    push_cast at e'
    have := Param.q_mul_q_of_eta hη
    rcases hll with rfl | rfl <;> linear_combination e' - ((m : k) + 1) * P.q * this
  have hq0 := P.q.ne_zero
  rcases hll with rfl | rfl <;> rcases ht with rfl | rfl
  · have : ((m + 2 : ℕ) : k) = 0 := mul_right_cancel₀ hq0 (by push_cast; linear_combination hmain)
    norm_cast at this
  · refine ⟨?_, fun x hx hx' => hspace x hx hx'⟩
    have : ((m + 2 : ℕ) : k) = 2 := mul_right_cancel₀ hq0 (by push_cast; linear_combination hmain)
    norm_cast at this
    omega
  · have : ((m + 4 : ℕ) : k) = 0 := mul_right_cancel₀ hq0 (by push_cast; linear_combination hmain)
    norm_cast at this
  · have : ((m + 2 : ℕ) : k) = 0 := mul_right_cancel₀ hq0 (by push_cast; linear_combination hmain)
    norm_cast at this

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hη in
/-- From a column of at least four boxes the step down and the step to the side have different
eigenvalues. -/
theorem colVal_ne_up {m : ℕ} (hn : colDiagram (m + 4) ∈ S) (h' : colHook (m + 3) ∈ S)
    (hHook : ∀ j, colDiagram (j + 2) ∈ S → colHook j ∈ S)
    (hg : ∀ j ≤ m + 4, ∀ hj, c.GoodAt j hj) (h1 : P.shifted 1 ≠ 0) :
    c.colVal (m + 4) hn (colHook (m + 3)) ≠ P.up (m + 4) := fun hv => by
  have hn3 := c.colDiagram_mem_of_le hn (show m + 3 ≤ m + 4 by omega)
  exact Nat.succ_ne_zero m (eq_zero_and_g_mul hη (m := m + 1) hn (hHook (m + 1) hn3)
    (hHook (m + 2) hn) h' hg hn3 (c.colDiagram_mem_of_le hn (by omega))
    (colVal_colHook hn (by omega) hHook hg h1 hn3) hv).1

variable (hn2 : colDiagram 2 ∈ S) (h : colHook 0 ∈ S)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hη hn2 in
/-- If the two steps from `[1, 1]` have one eigenvalue, the crossing is `q` on all labels of
three boxes above `[2]`. -/
theorem g_mul_child_twoRow (hg2 : c.GoodAt 2 hn2)
    (hv : c.colVal 2 hn2 (colHook 1) = P.up 2) (σ : BoxNbr S (colHook 0)) (hσ : σ.1.card = 3) :
    (T.g 1 : End (lpow (Y oneBox) 3)) *
      (pushRetract (c.sideRetract (c.colDiagram_mem_of_le hn2 one_le_two) h)
        (c.labelling.boxRetract h σ)).idem =
      (P.q : k) • (pushRetract (c.sideRetract (c.colDiagram_mem_of_le hn2 one_le_two) h)
        (c.labelling.boxRetract h σ)).idem := by
  classical
  have hn1 := c.colDiagram_mem_of_le hn2 one_le_two
  set r := c.sideRetract hn1 h
  set t := pushRetract r (c.labelling.boxRetract h σ) with ht
  have hlt : IsLineIdempotent k t.idem := isLineIdempotent_idem c.labelling σ.2.1 _
  have hQt : T.incl 2 r.idem * t.idem = t.idem :=
    (isSplitting_boxRetract c.labelling c.power h r).incl_mul σ
  have h0t : T.incl 2 (T.g 0 : End (lpow (Y oneBox) 2)) * t.idem = (P.q : k) • t.idem := by
    conv_lhs => rw [← hQt]
    rw [← mul_assoc, ← map_mul,
      show (T.g 0 : End (lpow (Y oneBox) 2)) * r.idem = (P.q : k) • r.idem from
        g_mul_colEdge_one hn1 h, map_smul, smul_mul_assoc, hQt]
  suffices ∃ s : k, s ≠ 0 ∧ (T.g 1 : End (lpow (Y oneBox) 3)) * t.idem = s • t.idem by
    obtain ⟨s, hs0, hs⟩ := this
    rw [hs, T.scalar_eq_of_braid hlt.ne_zero P.q.ne_zero hs0 h0t hs]
  obtain ⟨ν, hν, hadj⟩ := σ
  by_cases hh : ν = colHook 1
  · subst hh
    obtain ⟨s, hs, hg', -⟩ := exists_g_hookRetract hη hn2 hn1 h hν (c.goodAt_one hn1) hg2
      (colVal_one hn1) hv
    refine ⟨s, ?_, hg'⟩
    rcases hs with rfl | rfl
    · exact P.q.ne_zero
    · exact neg_ne_zero.2 P.q.ne_zero
  have hcol : T.incl 2 (T.incl 1 (c.colIdem 1 hn1)) = 1 := by rw [c.colIdem_one, map_one, map_one]
  obtain ⟨s, hs⟩ := hlt.corner (T.g 1 : End (lpow (Y oneBox) 3))
  have hge : (T.g 1 : End (lpow (Y oneBox) 3)) * t.idem = s • t.idem := by
    conv_lhs => rw [← one_mul (T.g 1 : End (lpow (Y oneBox) 3)), ← hcol]
    rw [show c.colIdem 1 hn1 = (c.colRetract 1 hn1).idem from rfl,
      incl_incl_idem_mul c.labelling c.power hn1 hν (c.colRetract 1 hn1) (colAside h) ?_ t]
    · exact (incl_idem_mul_eq_child c.labelling c.power h r ⟨ν, hν, hadj⟩ t _).trans hs
    intro τ hτ hadj'
    rcases (adjacent_colDiagram_iff 0 _).1 τ.2.2 with e | e | e
    · rw [e] at hadj'
      exact not_adjacent_of_card (by rw [card_colDiagram]; change ν.card = 3 at hσ; omega) hadj'
    · rw [e, colDiagram_two] at hadj'
      rcases (adjacent_twoCol_iff ν).1 hadj' with e' | e' | e'
      · rw [e', ← colDiagram_three] at hadj
        exact not_adjacent_colHook_colDiagram 0 hadj
      · exact hh (e'.trans colHook_one.symm)
      · change ν.card = 3 at hσ
        rw [e'] at hσ
        exact absurd hσ (by decide)
    · exact hτ (Subtype.ext e)
  refine ⟨s, (T.g_scalar_relation hlt.ne_zero hge ?_).1, hge⟩
  rw [← one_mul t.idem, ← hcol, ← mul_assoc]
  exact (e_mul_idem_eq_zero c.labelling c.power hn1 hν
    (fun e => by change ν.card = 3 at hσ; rw [← e, card_colDiagram] at hσ; omega) _ _).2

omit [IsAlgClosed k] [IsTensor k C] [CharZero k] in
/-- A morphism into the product of two summands of the square, one of them an eigenspace of the
braiding, vanishes if the endomorphisms of the fourth power do that it gives. -/
theorem hom_tensor_eq_zero (c : T.IsLabelled p γ S) {W W' V : C}
    (r : Retract W (lpow (Y oneBox) 2)) (r' : Retract W' (lpow (Y oneBox) 2)) {a : k}
    (ha : rSymbol k (Y oneBox) (Y oneBox) W' = (γ * a) • LinearMap.id)
    (t : Retract V (lpow (Y oneBox) 4))
    (h0 : ∀ x : End (lpow (Y oneBox) 4), T.incl 3 (T.incl 2 r.idem) * x = x → x * t.idem = x →
      (T.g 2 : End (lpow (Y oneBox) 4)) * x = a • x → x = 0)
    (f : V ⟶ W ⊗ W') : f = 0 := by
  set i' := r'.i ≫ (λ_ (Y oneBox)).hom ▷ (Y oneBox) with hi
  have e : i' ≫ (β_ (Y oneBox) (Y oneBox)).hom = (γ * a) • i' := LinearMap.congr_fun ha i'
  set j : W ⊗ W' ⟶ lpow (Y oneBox) 4 :=
    (r.i ⊗ₘ i') ≫ (α_ (lpow (Y oneBox) 2) (Y oneBox) (Y oneBox)).inv with hj
  have hs : j ≫ (α_ (lpow (Y oneBox) 2) (Y oneBox) (Y oneBox)).hom ≫
      (r.r ⊗ₘ ((λ_ (Y oneBox)).inv ▷ (Y oneBox) ≫ r'.r)) = 𝟙 (W ⊗ W') := by
    rw [hj, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom, r.retract, hi,
      Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id]
    simp
  have hjr : j ≫ (r.r ≫ r.i) ▷ (Y oneBox) ▷ (Y oneBox) = j := by
    rw [hj, Category.assoc, ← associator_inv_naturality_left, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, r.retract_assoc, Category.comp_id]
  have hjg : j ≫ lastTwo (β_ (Y oneBox) (Y oneBox)).hom (lpow (Y oneBox) 2) = (γ * a) • j := by
    rw [hj, lastTwo, Category.assoc, Iso.inv_hom_id_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, e, tensorHom_def, tensorHom_def,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]
  have hx := h0 (End.of (t.r ≫ f ≫ j)) ?_ ?_ ?_
  · calc f = t.i ≫ (t.r ≫ f ≫ j) ≫ (α_ (lpow (Y oneBox) 2) (Y oneBox) (Y oneBox)).hom ≫
          (r.r ⊗ₘ ((λ_ (Y oneBox)).inv ▷ (Y oneBox) ≫ r'.r)) := by
          rw [Category.assoc, Category.assoc, hs, Category.comp_id, t.retract_assoc]
      _ = 0 := by
          rw [show t.r ≫ f ≫ j = 0 from hx, zero_comp, comp_zero]
  · rw [c.power.incl_eq, c.power.incl_eq]
    change (t.r ≫ f ≫ j) ≫ (r.r ≫ r.i) ▷ (Y oneBox) ▷ (Y oneBox) = t.r ≫ f ≫ j
    rw [Category.assoc, Category.assoc, hjr]
  · change (t.r ≫ t.i) ≫ t.r ≫ f ≫ j = t.r ≫ f ≫ j
    simp
  · rw [c.power.g_eq]
    change (t.r ≫ f ≫ j) ≫ (γ⁻¹ • lastTwo (β_ (Y oneBox) (Y oneBox)).hom (lpow (Y oneBox) 2)) =
      a • (t.r ≫ f ≫ j)
    rw [Linear.comp_smul, Category.assoc, Category.assoc, hjg, Linear.comp_smul,
      Linear.comp_smul, smul_smul, inv_mul_cancel_left₀ c.scale_ne]

omit [IsAlgClosed k] [IsTensor k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [CharZero k] in
/-- A label is a summand of the power with as many factors as it has boxes. -/
theorem nonempty_retract_card (c : T.IsLabelled p γ S) : ∀ (n : ℕ) {μ : YoungDiagram}, μ ∈ S →
    μ.card = n → Nonempty (Retract (Y μ) (lpow (Y oneBox) n))
  | 0, μ, _, hc => by
    obtain rfl := YoungDiagram.eq_bot_of_card_eq_zero hc
    exact ⟨Retract.ofIso c.labelling.2.2.1.some.symm⟩
  | n + 1, μ, hμ, hc => by
    obtain ⟨ν, hν, hle, hcard⟩ := c.lower μ hμ (by omega)
    obtain ⟨r⟩ := nonempty_retract_card c n hν (by omega)
    exact ⟨pushRetract r (c.labelling.boxRetract hν ⟨μ, hμ, Or.inl ⟨hle, hcard⟩⟩)⟩

include hη hn2 h in
/-- **Coinciding eigenvalues at `[1, 1]`** leave no label of four boxes in `[2] ⊗ [1, 1]`. -/
theorem hom_eq_zero_of_colVal_two (hg2 : c.GoodAt 2 hn2)
    (hv : c.colVal 2 hn2 (colHook 1) = P.up 2) {ρ : YoungDiagram} (hρ : ρ ∈ S)
    (hc : ρ.card = 4) : ∀ f : Y ρ ⟶ Y twoRow ⊗ Y twoCol, f = 0 := by
  classical
  rw [← colHook_zero, ← colDiagram_two]
  have hn1 := c.colDiagram_mem_of_le hn2 one_le_two
  obtain ⟨t⟩ := nonempty_retract_card c 4 hρ hc
  refine hom_tensor_eq_zero c (c.sideRetract hn1 h) (c.colRetract 2 hn2)
    (a := -(P.q : k)⁻¹) ?_ t fun x hl hr hg => ?_
  · rw [colDiagram_two, mul_neg, ← neg_mul]
    exact c.eigenvalues.2.1.2
  by_contra hx
  have hs := (isSplitting_boxRetract c.labelling c.power h (c.sideRetract hn1 h)).sum
  have h1x : T.incl 3 (T.g 1 : End (lpow (Y oneBox) 3)) * x = (P.q : k) • x := by
    conv_lhs => rw [← hl, ← hr]
    conv_rhs => rw [← hl, ← hr]
    simp only [← hs, map_sum, ← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : σ.1.card = 3
    · rw [← map_mul, g_mul_child_twoRow hη hn2 h hg2 hv σ hσ, map_smul, smul_mul_assoc,
        smul_mul_assoc]
    · have h' := σ.2.2
      rw [Adjacent, card_colHook] at h'
      have e0 := (incl_idem_mul_eq_zero c.labelling c.power σ.2.1 hρ
        (not_adjacent_of_card ⟨by rcases h' with ⟨-, e⟩ | ⟨-, e⟩ <;> omega,
          by rcases h' with ⟨-, e⟩ | ⟨-, e⟩ <;> omega⟩)
        (pushRetract (c.sideRetract hn1 h) (c.labelling.boxRetract h σ)) t x).1
      rw [mul_assoc _ _ x, mul_assoc _ (_ * x), e0, mul_zero, smul_zero]
  have hq := T.scalar_eq_of_braid hx P.q.ne_zero
    (neg_ne_zero.2 (inv_ne_zero P.q.ne_zero)) h1x hg
  rw [eq_neg_iff_add_eq_zero, ← (sub_eq_zero.1 hη)] at hq
  exact P.q.ne_zero (mul_left_cancel₀ two_ne_zero (by linear_combination hq))

include hη hn2 h in
/-- **Coinciding eigenvalues at `[1, 1, 1]`** leave `[2, 1, 1]` out of `[2] ⊗ [1, 1]`. -/
theorem hom_eq_zero_of_colVal_three (hn3 : colDiagram 3 ∈ S) (h1 : colHook 1 ∈ S)
    (h2 : colHook 2 ∈ S) (hHook : ∀ j, colDiagram (j + 2) ∈ S → colHook j ∈ S)
    (hg : ∀ j ≤ 3, ∀ hj, c.GoodAt j hj) (hs : P.shifted 1 ≠ 0)
    (hv : c.colVal 3 hn3 (colHook 2) = P.up 3) :
    ∀ f : Y (colHook 2) ⟶ Y twoRow ⊗ Y twoCol, f = 0 := by
  rw [← colHook_zero, ← colDiagram_two]
  have hn1 := c.colDiagram_mem_of_le hn2 one_le_two
  obtain ⟨-, key⟩ := eq_zero_and_g_mul hη (m := 0) hn3 h h1 h2 hg hn2 hn1
    (colVal_colHook hn3 (by omega) hHook hg hs hn2) hv
  refine hom_tensor_eq_zero c (c.sideRetract hn1 h) (c.colRetract 2 hn2)
    (a := -(P.q : k)⁻¹) ?_ (c.hookRetract hn2 h1 h2) fun x hl hr hgx => ?_
  · rw [colDiagram_two, mul_neg, ← neg_mul]
    exact c.eigenvalues.2.1.2
  rw [key x hl hr, ← sub_eq_zero, ← sub_smul, sub_neg_eq_add, ← (sub_eq_zero.1 hη)] at hgx
  refine (smul_eq_zero.1 hgx).resolve_left ?_
  rw [← two_mul]
  exact mul_ne_zero two_ne_zero P.q.ne_zero

end IsLabelled

end Tower

end TubaWenzl
