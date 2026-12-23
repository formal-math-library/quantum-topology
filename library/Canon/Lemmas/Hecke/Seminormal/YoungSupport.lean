/-
The seminormal support of elements that absorb the generators of the rows and columns of a
diagram.
-/
import Canon.Lemmas.Hecke.Seminormal.SkewSymmetric
import Canon.Lemmas.Young.Reading

/-!
# The seminormal support of row symmetrisers and column antisymmetrisers

Let `P` be a tableau of shape `λ` whose rows are filled one after the other and `Q` one whose
columns are filled one after the other.  If an element of the Hecke algebra absorbs from the left
the generators of consecutive entries in one row of `P` by `t`, and from the right those of
consecutive entries in one column of `Q` by `-1`, its seminormal matrix has at most one non-zero
entry, at `(P, Q)`.  A non-zero entry at `(U, V)` forces the entries to lie in rows of `U` at most
those of `P` and in columns of `V` at most those of `Q`, and only the shape `λ` allows both.

## Main results

* `YoungDiagram.eq_of_card_rows_le_of_card_cols_le`: a diagram is determined by the two dominance
  conditions.
* `YoungDiagram.Std.eq_of_row_le`, `YoungDiagram.Std.eq_of_col_le`: the reading tableaux are
  extreme.
* `HeckeAlgebraB.ContentRep.eq_of_seminormalRep_ne_zero`: the support.
-/

namespace YoungDiagram

/-- If `ν` has at least as many cells as `λ` in the first `k` rows and in the first `k` columns,
for every `k`, and as many cells in all, it is `λ`. -/
theorem eq_of_card_rows_le_of_card_cols_le {lam nu : YoungDiagram} (hcard : nu.card = lam.card)
    (hR : ∀ k, (lam.cells.filter fun x => x.1 < k).card ≤ (nu.cells.filter fun x => x.1 < k).card)
    (hC : ∀ k, (lam.cells.filter fun x => x.2 < k).card ≤
      (nu.cells.filter fun x => x.2 < k).card) :
    nu = lam := by
  classical
  have key : ∀ k, nu.rowLen k = lam.rowLen k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hsame : ∀ x : ℕ × ℕ, x.1 < k → (x ∈ nu ↔ x ∈ lam) := by
        intro x hx
        change (x.1, x.2) ∈ nu ↔ (x.1, x.2) ∈ lam
        rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, ih x.1 hx]
      rcases lt_trichotomy (nu.rowLen k) (lam.rowLen k) with hlt | heq | hgt
      · -- too few cells in the first rows
        refine absurd (hR (k + 1)) (not_le.2 (Finset.card_lt_card (Finset.ssubset_iff_of_subset
          (fun x hx => ?_) |>.2 ⟨(k, nu.rowLen k), ?_, ?_⟩)))
        · simp only [Finset.mem_filter, mem_cells] at hx ⊢
          refine ⟨?_, hx.2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hx.2 with h | h
          · exact (hsame x h).1 hx.1
          · have h1 : x.2 < nu.rowLen x.1 := mem_iff_lt_rowLen.1 hx.1
            refine (mem_iff_lt_rowLen.2 ?_ : (x.1, x.2) ∈ lam)
            rw [h] at h1 ⊢
            omega
        · simp only [Finset.mem_filter, mem_cells]
          exact ⟨mem_iff_lt_rowLen.2 hlt, Nat.lt_succ_self k⟩
        · simp only [Finset.mem_filter, mem_cells, mem_iff_lt_rowLen]
          exact fun h => lt_irrefl _ h.1
      · exact heq
      · -- too many cells beyond the column `lam.rowLen k`
        exfalso
        have h1 : (lam.cells.filter fun x => ¬ x.2 < lam.rowLen k).card <
            (nu.cells.filter fun x => ¬ x.2 < lam.rowLen k).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.2
            ⟨(k, lam.rowLen k), ?_, ?_⟩)
          · simp only [Finset.mem_filter, mem_cells] at hx ⊢
            refine ⟨(hsame x ?_).2 hx.1, hx.2⟩
            by_contra hcon
            have h2 : x.2 < lam.rowLen x.1 := mem_iff_lt_rowLen.1 hx.1
            have h3 := lam.rowLen_anti k x.1 (not_lt.1 hcon)
            omega
          · simp only [Finset.mem_filter, mem_cells]
            exact ⟨mem_iff_lt_rowLen.2 hgt, lt_irrefl _⟩
          · simp only [Finset.mem_filter, mem_cells, mem_iff_lt_rowLen]
            exact fun h => lt_irrefl _ h.1
        have h2 := Finset.card_filter_add_card_filter_not (s := lam.cells)
          (fun x => x.2 < lam.rowLen k)
        have h3 := Finset.card_filter_add_card_filter_not (s := nu.cells)
          (fun x => x.2 < lam.rowLen k)
        have h4 := hC (lam.rowLen k)
        unfold YoungDiagram.card at hcard
        omega
  exact YoungDiagram.ext (Finset.ext fun x => by
    change (x.1, x.2) ∈ nu ↔ (x.1, x.2) ∈ lam
    rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, key])

namespace Std

variable {N : ℕ}

/-- Counting cells with a property through the positions of a tableau. -/
theorem card_filter_shape (U : Std N) (p : ℕ × ℕ → Prop) [DecidablePred p] :
    (U.shape.cells.filter p).card = (Finset.univ.filter fun a => p (U.box a)).card := by
  refine (Finset.card_bij (fun a _ => U.box a) (fun a ha => ?_)
    (fun a _ b _ h => U.isStdSeq.1 h) fun x hx => ?_).symm
  · exact Finset.mem_filter.2 ⟨mem_shape.2 ⟨a, rfl⟩, (Finset.mem_filter.1 ha).2⟩
  · obtain ⟨hx, hp⟩ := Finset.mem_filter.1 hx
    obtain ⟨a, rfl⟩ := mem_shape.1 hx
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, rfl⟩

/-- A tableau whose entries lie in rows no lower than in a row reading tableau of the same shape is
that tableau. -/
theorem eq_of_row_le {U P : Std N} (hs : U.shape = P.shape)
    (hP : ∀ i j : Fin N, i < j →
      (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
    (hle : ∀ a, (U.box a).1 ≤ (P.box a).1) : U = P := by
  refine Std.ext fun a => ?_
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    obtain ⟨b, hb⟩ := mem_shape.1 (hs.symm ▸ mem_shape.2 ⟨a, rfl⟩ : P.box a ∈ U.shape)
    rcases lt_trichotomy b a with hba | rfl | hab
    · exact absurd (P.isStdSeq.1 ((ih b hba).symm.trans hb)) hba.ne
    · exact hb
    · obtain ⟨c, hc⟩ := mem_shape.1 (hs ▸ mem_shape.2 ⟨a, rfl⟩ : U.box a ∈ P.shape)
      rcases lt_trichotomy c a with hca | rfl | hac
      · exact absurd (U.isStdSeq.1 ((ih c hca).trans hc)) hca.ne
      · exact hc.symm
      · exfalso
        have h1 := hle a
        rcases hP a c hac with h | ⟨h, h'⟩
        · rw [hc] at h
          omega
        · rw [hc] at h h'
          have h2 : b ≤ a := U.le_of_box_le (by
            rw [hb]
            exact Prod.le_def.2 ⟨h.le, h'.le⟩)
          exact absurd hab (not_lt.2 h2)

/-- A tableau whose entries lie in columns no further right than in a column reading tableau of the
same shape is that tableau. -/
theorem eq_of_col_le {U P : Std N} (hs : U.shape = P.shape)
    (hP : ∀ i j : Fin N, i < j →
      (P.box i).2 < (P.box j).2 ∨ ((P.box i).2 = (P.box j).2 ∧ (P.box i).1 < (P.box j).1))
    (hle : ∀ a, (U.box a).2 ≤ (P.box a).2) : U = P := by
  have hsh : U.swapAxes.shape = P.swapAxes.shape := by
    ext x
    rw [mem_cells, mem_cells, mem_shape, mem_shape]
    have h1 : ∀ T : Std N, (∃ j, T.swapAxes.box j = x) ↔ x.swap ∈ T.shape := fun T => by
      rw [mem_shape]
      exact exists_congr fun j => Prod.swap_eq_iff_eq_swap
    rw [h1, h1, hs]
  have h := eq_of_row_le hsh (fun i j hij => hP i j hij) hle
  exact Std.ext fun j => Prod.swap_injective (congrArg (fun T : Std N => T.box j) h)

end Std

end YoungDiagram

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram TensorRep Finset

variable {R : Type*} [CommRing R] {t : Rˣ} {N : ℕ}

/-- Vanishing on one interval of positions: if a function on tableaux with `M + r` cells vanishes
where two consecutive entries of the interval from `m` to `M` have contents differing by `ε`, and
its vanishing is not changed by exchanges inside the interval, it vanishes at every tableau that
reaches such a place by exchanges of the first `M` entries. -/
theorem eq_zero_of_reflTransGen_take {M r m : ℕ} {ε : ℤ} {y : Std (M + r) → R}
    (h1 : ∀ (U : Std (M + r)) (p : Fin (M + r)) (hp : p.val + 1 < M + r), m ≤ p.val →
      p.val + 1 < M → U.content ⟨p.val + 1, hp⟩ = U.content p + ε → y U = 0)
    (h2 : ∀ (U : Std (M + r)) (p : Fin (M + r)) (hp : p.val + 1 < M + r)
      (hd : 2 ≤ |U.content ⟨p.val + 1, hp⟩ - U.content p|), m ≤ p.val → p.val + 1 < M →
      (y (U.swap p hp hd) = 0 ↔ y U = 0))
    (U : Std (M + r)) {V : Std M} {p : Fin M} (hp : p.val + 1 < M) (hmp : m ≤ p.val)
    (hR : Relation.ReflTransGen (fun A B => ∃ i h hd, m ≤ i.val ∧ B = A.swap i h hd) (U.take r) V)
    (hc : V.content ⟨p.val + 1, hp⟩ = V.content p + ε) : y U = 0 := by
  obtain ⟨W, hW, hWU⟩ : ∃ W : Std (M + r), W.take r = V ∧ (y W = 0 ↔ y U = 0) := by
    clear hc hp hmp
    induction hR with
    | refl => exact ⟨U, rfl, Iff.rfl⟩
    | tail _ hstep ih =>
      obtain ⟨i, hi, hd, hmi, rfl⟩ := hstep
      obtain ⟨W, rfl, hW⟩ := ih
      have hi' : (Fin.castAdd r i).val + 1 < M + r := by simp only [Fin.val_castAdd]; omega
      have hd' : 2 ≤ |W.content ⟨(Fin.castAdd r i).val + 1, hi'⟩ - W.content (Fin.castAdd r i)| :=
        hd
      refine ⟨W.swap (Fin.castAdd r i) hi' hd', Std.ext fun j => ?_,
        (h2 W (Fin.castAdd r i) hi' hd' hmi (by simpa using hi)).trans hW⟩
      simp only [Std.take_box, Std.swap_box]
      congr 1
      by_cases hj1 : j = i
      · rw [hj1, Equiv.swap_apply_left, Equiv.swap_apply_left]
        rfl
      · by_cases hj2 : j = ⟨i.val + 1, hi⟩
        · rw [hj2, Equiv.swap_apply_right]
          exact Equiv.swap_apply_right (Fin.castAdd r i) _
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2, Equiv.swap_apply_of_ne_of_ne]
          · exact fun e => hj1 (Fin.ext (by simpa using congrArg Fin.val e))
          · exact fun e => hj2 (Fin.ext (by simpa using congrArg Fin.val e))
  refine hWU.1 (h1 W (Fin.castAdd r p) (by simp only [Fin.val_castAdd]; omega) hmp
    (by simpa using hp) ?_)
  rw [← hW] at hc
  exact hc

/-- A function on tableaux on which the generators of consecutive points of one colour act by `t`
from the left vanishes at the tableaux with two points of one colour in one column, for a
monotone colouring. -/
theorem eq_zero_of_colour_snd_eq (ht : Admissible t) {f : Fin N → ℕ} (hf : Monotone f)
    {y : Std N → R}
    (hy : ∀ i : Fin (N - 1), f (posL i) = f (posR i) →
      (seminormalRep ht N (T ((t : R) - 1) (t : R) i)).mulVec y = (t : R) • y)
    (U : Std N) {a b : Fin N} (hab : a < b) (hfab : f a = f b)
    (hcol : (U.box a).2 = (U.box b).2) : y U = 0 := by
  obtain ⟨M, hM⟩ : ∃ M, M = b.val + 1 := ⟨_, rfl⟩
  obtain ⟨r, rfl⟩ : ∃ r, N = M + r := ⟨N - M, by omega⟩
  have hseg : ∀ (p : Fin (M + r)) (hp : p.val + 1 < M + r),
      a.val ≤ p.val → p.val + 1 < M → f p = f ⟨p.val + 1, hp⟩ := fun p hp h1 h2 =>
    le_antisymm (hf (Nat.le_succ _)) ((hf (show (⟨p.val + 1, hp⟩ : Fin _) ≤ b from
      by rw [Fin.le_def]; simp only; omega)).trans (hfab.symm.le.trans (hf (show a ≤ p from h1))))
  obtain ⟨V, p, hp, hmp, hR, hc⟩ := (U.take r).exists_reflTransGen_swap_content_pred a.val
    (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩) le_rfl hab.le
    (fun e => hab.ne (Fin.ext (by simpa using e))) hcol
  refine eq_zero_of_reflTransGen_take (m := a.val) (ε := -1) (fun W q hq hmq hqM hcW => ?_)
    (fun W q hq hd hmq hqM => ?_) U hp hmp hR (by rw [hc]; rfl)
  · have hd : W.content ⟨q.val + 1, hq⟩ - W.content q = -1 := by rw [hcW]; ring
    have e1 := congrFun (hy ⟨q.val, by omega⟩ (hseg q hq hmq hqM)) W
    rw [mulVec_eq_of_not_le ht W q hq (by rw [hd]; norm_num), Pi.smul_apply, smul_eq_mul, hd,
      diagC_neg_one ht] at e1
    have e2 : qnum t ((1 : ℕ) + 1 : ℤ) * y W = 0 := by
      rw [qnum_add_one, Nat.cast_one, qnum_one, zp_one]
      linear_combination -e1
    exact (ht 1).mul_right_eq_zero.1 e2
  · have e1 := congrFun (hy ⟨q.val, by omega⟩ (hseg q hq hmq hqM)) W
    rw [pairWeight_mul_eq_of_mulVec_eq ht W q hq hd, Pi.smul_apply, smul_eq_mul] at e1
    have e2 := ht.pairWeight_neg hd
    constructor
    · intro h0
      rw [h0, mul_zero, add_zero] at e1
      refine (ht.isUnit_pairWeight (-(W.content ⟨q.val + 1, hq⟩ - W.content q))).mul_right_eq_zero.1
        ?_
      rw [e2]
      linear_combination -e1
    · intro h0
      rw [h0, mul_zero, mul_zero, zero_add] at e1
      exact (ht.isUnit_pairWeight _).mul_right_eq_zero.1 e1

/-- The value of a row vector times the seminormal matrix of a generator. -/
theorem vecMul_seminormalRep_T (ht : Admissible t) (y : Std N → R) (W : Std N) (p : Fin N)
    (hp : p.val + 1 < N) (hd : 2 ≤ |W.content ⟨p.val + 1, hp⟩ - W.content p|) :
    Matrix.vecMul y (seminormalRep ht N (T ((t : R) - 1) (t : R) ⟨p.val, by omega⟩)) W =
      diagC t (W.content ⟨p.val + 1, hp⟩ - W.content p) * y W +
        offC t (W.content ⟨p.val + 1, hp⟩ - W.content p) * y (W.swap p hp hd) := by
  classical
  have hne : W.swap p hp hd ≠ W := fun e => by
    have h := congrFun (congrArg Std.content e) p
    rw [Std.swap_content, Equiv.swap_apply_left] at h
    rw [h, sub_self, abs_zero] at hd
    norm_num at hd
  have hL : (posL (⟨p.val, by omega⟩ : Fin (N - 1)) : Fin N) = p := rfl
  have hR : (posR (⟨p.val, by omega⟩ : Fin (N - 1)) : Fin N) = ⟨p.val + 1, hp⟩ := rfl
  simp only [Matrix.vecMul, dotProduct, seminormalRep_T_apply, hL, hR, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ W, if_pos (Finset.mem_univ _),
    Finset.sum_eq_single (W.swap p hp hd)]
  · rw [if_pos]
    · ring
    · funext j
      simp
  · intro V _ hV
    rw [if_neg]
    intro hc
    refine hV (Std.content_injective ?_)
    funext j
    rw [Std.swap_content, ← hc]
    simp
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- A row vector on which the generators of consecutive points of one colour act by `-1` from the
right vanishes at the tableaux with two points of one colour in one row, for a monotone
colouring. -/
theorem eq_zero_of_colour_fst_eq (ht : Admissible t) {g : Fin N → ℕ} (hg : Monotone g)
    {y : Std N → R}
    (hy : ∀ i : Fin (N - 1), g (posL i) = g (posR i) →
      Matrix.vecMul y (seminormalRep ht N (T ((t : R) - 1) (t : R) i)) = -y)
    (U : Std N) {a b : Fin N} (hab : a < b) (hgab : g a = g b)
    (hrow : (U.box a).1 = (U.box b).1) : y U = 0 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, M = b.val + 1 := ⟨_, rfl⟩
  obtain ⟨r, rfl⟩ : ∃ r, N = M + r := ⟨N - M, by omega⟩
  have hseg : ∀ (p : Fin (M + r)) (hp : p.val + 1 < M + r),
      a.val ≤ p.val → p.val + 1 < M → g p = g ⟨p.val + 1, hp⟩ := fun p hp h1 h2 =>
    le_antisymm (hg (Nat.le_succ _)) ((hg (show (⟨p.val + 1, hp⟩ : Fin _) ≤ b from
      by rw [Fin.le_def]; simp only; omega)).trans (hgab.symm.le.trans (hg (show a ≤ p from h1))))
  obtain ⟨V, p, hp, hmp, hR, hc⟩ := (U.take r).exists_reflTransGen_swap_content_succ a.val
    (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩) le_rfl hab.le
    (fun e => hab.ne (Fin.ext (by simpa using e))) hrow
  refine eq_zero_of_reflTransGen_take (m := a.val) (ε := 1) (fun W q hq hmq hqM hcW => ?_)
    (fun W q hq hd hmq hqM => ?_) U hp hmp hR hc
  · have e1 := congrFun (hy ⟨q.val, by omega⟩ (hseg q hq hmq hqM)) W
    have hL : (posL (⟨q.val, by omega⟩ : Fin (M + r - 1)) : Fin _) = q := rfl
    have hRR : (posR (⟨q.val, by omega⟩ : Fin (M + r - 1)) : Fin _) = ⟨q.val + 1, hq⟩ := rfl
    have hd : W.content ⟨q.val + 1, hq⟩ - W.content q = 1 := by rw [hcW]; ring
    simp only [Matrix.vecMul, dotProduct, seminormalRep_T_apply, hL, hRR, mul_ite, mul_zero,
      Pi.neg_apply, hd, offC_of_not_le t (show ¬ (2 : ℤ) ≤ |1| by norm_num), ite_self,
      add_zero] at e1
    rw [Finset.sum_ite_eq Finset.univ W, if_pos (Finset.mem_univ _)] at e1
    exact ht.eq_zero_of_diagC_one (by linear_combination e1)
  · have e1 := congrFun (hy ⟨q.val, by omega⟩ (hseg q hq hmq hqM)) W
    rw [vecMul_seminormalRep_T ht y W q hq hd, Pi.neg_apply] at e1
    have e2 : IsUnit (offC t (W.content ⟨q.val + 1, hq⟩ - W.content q)) := by
      rw [offC_of_le t hd]
      exact ht.isUnit_one_sub_qinv hd
    constructor
    · intro h0
      rw [h0, mul_zero, add_zero] at e1
      refine (ht.isUnit_diagC_add_one_of_le hd).mul_right_eq_zero.1 ?_
      linear_combination e1
    · intro h0
      rw [h0, mul_zero, neg_zero, zero_add] at e1
      exact e2.mul_right_eq_zero.1 e1

/-- If no two points of one colour are in one column, each point is at most as low as its colour. -/
theorem fst_le_colour {f : Fin N → ℕ} (hf : Monotone f) (U : Std N)
    (h : ∀ a b, a < b → f a = f b → (U.box a).2 ≠ (U.box b).2) (a : Fin N) :
    (U.box a).1 ≤ f a := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    by_cases h0 : 0 < (U.box a).1
    · obtain ⟨c, hca, hc⟩ := U.isStdSeq.2.1 a h0
      have h1 := ih c hca
      have h2 : f c ≠ f a := fun e => h c a hca e (by rw [hc])
      have h3 := hf hca.le
      rw [hc] at h1
      simp only at h1
      omega
    · omega

/-- If no two points of one colour are in one row, each point is at most as far right as its
colour. -/
theorem snd_le_colour {g : Fin N → ℕ} (hg : Monotone g) (U : Std N)
    (h : ∀ a b, a < b → g a = g b → (U.box a).1 ≠ (U.box b).1) (a : Fin N) :
    (U.box a).2 ≤ g a :=
  fst_le_colour hg U.swapAxes h a

/-- **The support.** An element that absorbs the rows of `P` from the left by `t` and the columns
of `Q` from the right by `-1` has a seminormal matrix with no non-zero entry but at `(P, Q)`. -/
theorem eq_of_seminormalRep_ne_zero (ht : Admissible t) {P Q : Std N}
    (hP : ∀ i j : Fin N, i < j →
      (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
    (hQ : ∀ i j : Fin N, i < j →
      (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
    (hPQ : P.shape = Q.shape) {Z : HeckeAlgebraB R ((t : R) - 1) t N}
    (hA : ∀ i : Fin (N - 1), (P.box (posL i)).1 = (P.box (posR i)).1 →
      T ((t : R) - 1) (t : R) i * Z = (t : R) • Z)
    (hB : ∀ i : Fin (N - 1), (Q.box (posL i)).2 = (Q.box (posR i)).2 →
      Z * T ((t : R) - 1) (t : R) i = -Z)
    {U V : Std N} (h : seminormalRep ht N Z U V ≠ 0) : U = P ∧ V = Q := by
  classical
  have hf : Monotone fun a => (P.box a).1 := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | hab
    · exact le_rfl
    · rcases hP a b hab with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
  have hg : Monotone fun a => (Q.box a).2 := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | hab
    · exact le_rfl
    · rcases hQ a b hab with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
  have hrow : ∀ a, (U.box a).1 ≤ (P.box a).1 := fst_le_colour hf U fun a b hab hfab hcol => h
    (eq_zero_of_colour_snd_eq ht hf (y := fun W => seminormalRep ht N Z W V) (fun i hi => by
      funext W
      have := congrFun (congrFun (congrArg (seminormalRep ht N) (hA i hi)) W) V
      rw [map_mul, map_smul, Matrix.mul_apply] at this
      exact this) U hab hfab hcol)
  have hcol : ∀ a, (V.box a).2 ≤ (Q.box a).2 := snd_le_colour hg V fun a b hab hgab hr => h
    (eq_zero_of_colour_fst_eq ht hg (y := fun W => seminormalRep ht N Z U W) (fun i hi => by
      funext W
      have := congrFun (congrFun (congrArg (seminormalRep ht N) (hB i hi)) U) W
      rw [map_mul, map_neg, Matrix.mul_apply] at this
      exact this) V hab hgab hr)
  have hUV : U.shape = V.shape := not_not.1 fun e => h (seminormalRep_apply_of_shape_ne ht Z U V e)
  have hshape : U.shape = P.shape := by
    refine eq_of_card_rows_le_of_card_cols_le
      (show U.shape.cells.card = P.shape.cells.card by rw [U.card_shape, P.card_shape])
      (fun k => ?_) (fun k => ?_)
    · rw [Std.card_filter_shape, Std.card_filter_shape]
      exact Finset.card_le_card fun a ha => Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hrow a).trans_lt (Finset.mem_filter.1 ha).2⟩
    · rw [hUV, hPQ, Std.card_filter_shape, Std.card_filter_shape]
      exact Finset.card_le_card fun a ha => Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hcol a).trans_lt (Finset.mem_filter.1 ha).2⟩
  exact ⟨Std.eq_of_row_le hshape hP hrow,
    Std.eq_of_col_le (hUV.symm.trans (hshape.trans hPQ)) hQ hcol⟩

end ContentRep

end HeckeAlgebraB
