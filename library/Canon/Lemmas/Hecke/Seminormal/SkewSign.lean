/-
Sign vectors for the last strands in the seminormal representation of the Hecke algebra.
-/
import Canon.Lemmas.Hecke.Seminormal.Matrix
import Canon.Lemmas.Young.StandardTake

/-!
# Skew sign vectors of the seminormal representation

Let `t` be an admissible unit of a commutative ring `R`, and let the Hecke algebra on `N` strands
act on the functions on the standard tableaux with `N` cells by its seminormal matrices. A
*skew sign vector* for the strands from `m` on is a function `y` on which every generator
`T_i` with `m ≤ i` acts by `-1`: a sign vector for the Hecke algebra of the last `N - m`
strands (`IsSkewSign`). Such a vector vanishes at the tableaux singled out by `IsSkewSupported`.

## Main results

* `YoungDiagram.Std.exists_reflTransGen_swap_content_succ`: if two of the cells of a standard
  tableau at the positions from `m` on lie in one row, exchanges of consecutive entries at
  positions from `m` on lead to a tableau with two consecutive entries, at positions from `m`
  on, side by side in one row.
* `HeckeAlgebraB.ContentRep.IsSkewSupported.eq_zero_iff_of_shape_eq`: the coefficients of a
  skew sign vector at two tableaux of the same shape with the same first `m` cells vanish
  together.
* `HeckeAlgebraB.ContentRep.IsSkewSupported.eq_of_fst_box_eq`: a tableau at which a skew sign
  vector does not vanish has its cells from the position `m` on in pairwise different rows.
* `HeckeAlgebraB.ContentRep.IsSkewSign.mul_eq_mul_of_shape_eq`: two skew sign vectors are
  proportional on the tableaux of a given shape with given first `m` cells.
* `HeckeAlgebraB.ContentRep.isSkewSign_col`: the columns of a matrix on which the seminormal
  matrices of the generators `T_i` with `m ≤ i` act by `-1` from the left are skew sign vectors.

The first statement is proved by a downward induction on `m`. If two of the cells from the
position `m` on are in one row, one of them is at the position `m`. Either a later cell can be
moved to the position `m` by exchanges of consecutive entries, which brings the two cells to
later positions; or every later cell lies weakly to the right of and below the cell `A` at the
position `m`, and then the right neighbour of `A` can be moved to the position `m + 1`.
-/

namespace YoungDiagram

namespace Std

variable {N : ℕ}

/-- In a standard tableau, of two cells in one row the one with the smaller entry is to the
left. -/
theorem snd_lt_snd_of_fst_eq (T : Std N) {a b : Fin N} (hab : a < b)
    (h : (T.box a).1 = (T.box b).1) : (T.box a).2 < (T.box b).2 := by
  by_contra hcon
  have hle : T.box b ≤ T.box a := ⟨h.ge, not_lt.1 hcon⟩
  exact absurd hab (not_lt.2 (T.le_of_box_le hle))

/-- Downward induction for `exists_reflTransGen_swap_content_succ`. -/
private theorem exists_reflTransGen_swap_content_succ_aux :
    ∀ (n m : ℕ), N - m = n → ∀ (U : Std N) (a b : Fin N), m ≤ a.val → a < b →
      (U.box a).1 = (U.box b).1 →
      ∃ (V : Std N) (p : Fin N) (hp : p.val + 1 < N), m ≤ p.val ∧
        Relation.ReflTransGen (fun A B => ∃ i h hd, m ≤ i.val ∧ B = A.swap i h hd) U V ∧
        V.content ⟨p.val + 1, hp⟩ = V.content p + 1 := by
  intro n
  induction n with
  | zero =>
    intro m hn U a b ha hab _
    have h1 := b.isLt
    have h2 : a.val < b.val := hab
    omega
  | succ n ih =>
    intro m hn U a b ha hab hrow
    have ih' : ∀ (U : Std N) (a b : Fin N), m + 1 ≤ a.val → a < b →
        (U.box a).1 = (U.box b).1 →
        ∃ (V : Std N) (p : Fin N) (hp : p.val + 1 < N), m ≤ p.val ∧
          Relation.ReflTransGen (fun A B => ∃ i h hd, m ≤ i.val ∧ B = A.swap i h hd) U V ∧
          V.content ⟨p.val + 1, hp⟩ = V.content p + 1 := by
      intro U a b ha hab hrow
      obtain ⟨V, p, hp, hmp, hR, hc⟩ := ih (m + 1) (by omega) U a b ha hab hrow
      exact ⟨V, p, hp, by omega, Relation.ReflTransGen.mono
        (fun A B ⟨i, h, hd, hmi, hB⟩ => ⟨i, h, hd, by omega, hB⟩) _ _ hR, hc⟩
    by_cases ham : m + 1 ≤ a.val
    · exact ih' U a b ham hab hrow
    have ham' : a.val = m := by omega
    have hab' : a.val < b.val := hab
    have hcol := U.snd_lt_snd_of_fst_eq hab hrow
    by_cases hC : ∃ q : Fin N, m < q.val ∧
        ∀ i : Fin N, m ≤ i.val → i < q → 2 ≤ |U.content q - U.content i|
    · -- a later cell moves to the position `m`; the two cells of one row are then later
      obtain ⟨q, hmq, hq⟩ := hC
      obtain ⟨U', hR, hbox, hpre, hshape⟩ :=
        U.exists_reflTransGen_swap_box_eq m q hmq.le hq
      obtain ⟨a', ha'⟩ : ∃ a', U'.box a' = U.box a :=
        Std.mem_shape.1 (hshape ▸ Std.mem_shape.2 ⟨a, rfl⟩)
      obtain ⟨b', hb'⟩ : ∃ b', U'.box b' = U.box b :=
        Std.mem_shape.1 (hshape ▸ Std.mem_shape.2 ⟨b, rfl⟩)
      have hqb : q ≠ b := by
        rintro rfl
        -- the left neighbour of the cell at `q` is at a position from `m` on
        obtain ⟨i, hiq, hi⟩ := U.isStdSeq.2.2 q (by omega)
        have hai : a ≤ i := U.le_of_box_le (by
          rw [hi]
          exact ⟨hrow.le, by simp only; omega⟩)
        have hai' : a.val ≤ i.val := hai
        have h2 := hq i (by omega) hiq
        have hc : U.content q - U.content i = 1 := by
          simp only [Std.content, hi]
          have h0 : 0 < (U.box q).2 := by omega
          push_cast [Nat.cast_sub h0]
          ring
        rw [hc] at h2
        norm_num at h2
      have key : ∀ c c' : Fin N, m ≤ c.val → q ≠ c → U'.box c' = U.box c → m + 1 ≤ c'.val := by
        intro c c' hc hqc hc'
        by_contra hcon
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (not_le.1 hcon)) with h1 | h1
        · have h3 : c' = c := U.isStdSeq.1 ((hpre c' h1).symm.trans hc')
          rw [h3] at h1
          omega
        · have e : c' = ⟨m, lt_of_le_of_lt hmq.le q.isLt⟩ := Fin.ext h1
          rw [e, hbox] at hc'
          exact hqc (U.isStdSeq.1 hc')
      have ha'm := key a a' ha (fun e => by rw [e] at hmq; omega) ha'
      have hb'm := key b b' (by omega) hqb hb'
      have hne : a' ≠ b' := by
        rintro rfl
        exact hab.ne (U.isStdSeq.1 (ha'.symm.trans hb'))
      have hrow' : (U'.box a').1 = (U'.box b').1 := by rw [ha', hb', hrow]
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨V, p, hp, hmp, hR', hc⟩ := ih' U' a' b' ha'm h hrow'
        exact ⟨V, p, hp, hmp, hR.trans hR', hc⟩
      · obtain ⟨V, p, hp, hmp, hR', hc⟩ := ih' U' b' a' hb'm h hrow'.symm
        exact ⟨V, p, hp, hmp, hR.trans hR', hc⟩
    · -- every cell from the position `m` on lies weakly to the right of and below the cell at `m`
      push Not at hC
      have hmin : ∀ (k : ℕ) (q : Fin N), q.val = k → m ≤ q.val → U.box a ≤ U.box q := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ihk =>
          intro q hqk hmq
          rcases Nat.eq_or_lt_of_le hmq with h1 | h1
          · have e : q = a := Fin.ext (by omega)
            rw [e]
          · obtain ⟨i, hmi, hiq, hlt⟩ := hC q h1
            have hiq' : i.val < q.val := hiq
            have hd : |U.content q - U.content i| ≤ 1 := by omega
            rcases le_or_le_of_abs_content_sub_le_one (x := U.box i) (y := U.box q) hd
              with hle | hle
            · exact (ihk i.val (by omega) i rfl hmi).trans hle
            · exact absurd hiq (not_lt.2 (U.le_of_box_le hle))
      -- the right neighbour of the cell at `m` is a cell of the tableau, at a later position `p`
      have hX : ((U.box a).1, (U.box a).2 + 1) ∈ U.shape :=
        U.shape.up_left_mem (le_of_eq hrow) (by omega : (U.box a).2 + 1 ≤ (U.box b).2)
          (Std.mem_shape.2 ⟨b, rfl⟩)
      obtain ⟨p, hp⟩ := Std.mem_shape.1 hX
      have hap : a < p := by
        have hle : a ≤ p := U.le_of_box_le (by
          rw [hp]
          exact ⟨le_rfl, Nat.le_succ _⟩)
        refine lt_of_le_of_ne hle ?_
        rintro rfl
        have h1 := congrArg Prod.snd hp
        simp at h1
      have hap' : a.val < p.val := hap
      have hmp : m + 1 ≤ p.val := by omega
      -- it moves to the position `m + 1`
      have hdp : ∀ i : Fin N, m + 1 ≤ i.val → i < p → 2 ≤ |U.content p - U.content i| := by
        intro i hmi hip
        by_contra hcon
        have hd : |U.content p - U.content i| ≤ 1 := by
          have := not_le.1 hcon
          omega
        rcases le_or_le_of_abs_content_sub_le_one (x := U.box i) (y := U.box p) hd with hle | hle
        · have hai := hmin i.val i rfl (by omega)
          rw [hp] at hle
          have h1 : (U.box i).1 = (U.box a).1 := le_antisymm hle.1 hai.1
          have h2 : (U.box a).2 ≤ (U.box i).2 := hai.2
          have h3 : (U.box i).2 ≤ (U.box a).2 + 1 := hle.2
          rcases Nat.eq_or_lt_of_le h2 with h4 | h4
          · have e : i = a := U.isStdSeq.1 (Prod.ext h1 h4.symm)
            rw [e] at hmi
            omega
          · have e0 : U.box i = ((U.box a).1, (U.box a).2 + 1) :=
              Prod.ext h1 (by simp only; omega)
            exact hip.ne (U.isStdSeq.1 (e0.trans hp.symm))
        · exact absurd hip (not_lt.2 (U.le_of_box_le hle))
      obtain ⟨U', hR, hbox, hpre, -⟩ := U.exists_reflTransGen_swap_box_eq (m + 1) p hmp hdp
      have ha1 : a.val + 1 < N := by
        have := p.isLt
        omega
      refine ⟨U', a, ha1, ham'.ge, Relation.ReflTransGen.mono
        (fun A B ⟨i, h, hd, hmi, hB⟩ => ⟨i, h, hd, by omega, hB⟩) _ _ hR, ?_⟩
      have e1 : U'.box ⟨a.val + 1, ha1⟩ = U.box p := by
        have e : (⟨a.val + 1, ha1⟩ : Fin N) = ⟨m + 1, lt_of_le_of_lt hmp p.isLt⟩ :=
          Fin.ext (by simp only; omega)
        rw [e, hbox]
      have e2 : U'.box a = U.box a := hpre a (by omega)
      simp only [Std.content, e1, e2, hp]
      push_cast
      ring

/-- **Two cells in one row.** If two of the cells of a standard tableau at the positions from
`m` on lie in one row, a chain of exchanges of consecutive entries at positions from `m` on
leads to a tableau in which two consecutive entries, at positions from `m` on, are side by side
in one row. -/
theorem exists_reflTransGen_swap_content_succ (U : Std N) (m : ℕ) {a b : Fin N}
    (ha : m ≤ a.val) (hb : m ≤ b.val) (hne : a ≠ b) (hrow : (U.box a).1 = (U.box b).1) :
    ∃ (V : Std N) (p : Fin N) (hp : p.val + 1 < N), m ≤ p.val ∧
      Relation.ReflTransGen (fun A B => ∃ i h hd, m ≤ i.val ∧ B = A.swap i h hd) U V ∧
      V.content ⟨p.val + 1, hp⟩ = V.content p + 1 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact exists_reflTransGen_swap_content_succ_aux (N - m) m rfl U a b ha h hrow
  · exact exists_reflTransGen_swap_content_succ_aux (N - m) m rfl U b a hb h hrow.symm

end Std

end YoungDiagram

namespace HeckeAlgebraB

namespace ContentRep

open TensorRep YoungDiagram

variable {R : Type*} [CommRing R] {N : ℕ} {t : Rˣ}

/-- The vanishing pattern of the sign vectors for the strands from `m` on: the function `y` on
the standard tableaux with `N` cells vanishes at the tableaux in which two consecutive entries,
at positions from `m` on, are side by side in one row, and the exchange of two consecutive
entries at positions from `m` on does not change whether `y` vanishes. -/
structure IsSkewSupported (m : ℕ) (y : Std N → R) : Prop where
  /-- The function vanishes at a tableau in which two consecutive entries, at positions from
  `m` on, are side by side in one row. -/
  eq_zero_of_content_succ : ∀ (U : Std N) (p : Fin N) (hp : p.val + 1 < N), m ≤ p.val →
    U.content ⟨p.val + 1, hp⟩ = U.content p + 1 → y U = 0
  /-- The values at a tableau and at the tableau with two consecutive entries, at positions
  from `m` on, exchanged vanish together. -/
  swap_eq_zero_iff : ∀ (U : Std N) (p : Fin N) (hp : p.val + 1 < N)
    (hd : 2 ≤ |U.content ⟨p.val + 1, hp⟩ - U.content p|), m ≤ p.val →
    (y (U.swap p hp hd) = 0 ↔ y U = 0)

namespace IsSkewSupported

variable {m : ℕ} {y : Std N → R}

/-- The values of a skew supported function at two tableaux joined by a chain of exchanges of
consecutive entries at positions from `m` on vanish together. -/
theorem eq_zero_iff_of_reflTransGen (hy : IsSkewSupported m y) {U V : Std N}
    (h : Relation.ReflTransGen (fun A B => ∃ i h hd, m ≤ i.val ∧ B = A.swap i h hd) U V) :
    y U = 0 ↔ y V = 0 := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨i, h, hd, hmi, rfl⟩ := hstep
    exact ih.trans (hy.swap_eq_zero_iff _ i h hd hmi).symm

/-- **Coefficients on a skew shape.** The values of a skew supported function at two standard
tableaux of the same shape with the same first `m` cells vanish together. -/
theorem eq_zero_iff_of_shape_eq (hy : IsSkewSupported m y) {U V : Std N}
    (hs : U.shape = V.shape) (hk : ∀ j : Fin N, j.val < m → U.box j = V.box j) :
    y U = 0 ↔ y V = 0 :=
  hy.eq_zero_iff_of_reflTransGen (Std.connected U V m hs hk)

/-- **Skew sign vectors live on vertical strips.** If a skew supported function does not vanish
at a standard tableau, the cells of the tableau at the positions from `m` on lie in pairwise
different rows. -/
theorem eq_of_fst_box_eq (hy : IsSkewSupported m y) {U : Std N} (hU : y U ≠ 0) {a b : Fin N}
    (ha : m ≤ a.val) (hb : m ≤ b.val) (hab : (U.box a).1 = (U.box b).1) : a = b := by
  by_contra hne
  obtain ⟨V, p, hp, hmp, hR, hc⟩ := U.exists_reflTransGen_swap_content_succ m ha hb hne hab
  exact hU ((hy.eq_zero_iff_of_reflTransGen hR).2 (hy.eq_zero_of_content_succ V p hp hmp hc))

/-- If a skew supported function does not vanish at a standard tableau with `m + n` cells, the
last `n` cells of the tableau lie in pairwise different rows. -/
theorem tailBox_fst_injective {n : ℕ} {y : Std (m + n) → R} (hy : IsSkewSupported m y)
    {U : Std (m + n)} (hU : y U ≠ 0) : Function.Injective fun j : Fin n => (U.tailBox m j).1 :=
  fun _ _ h => Fin.natAdd_injective _ _
    (hy.eq_of_fst_box_eq hU (Nat.le_add_right _ _) (Nat.le_add_right _ _) h)

end IsSkewSupported

/-- At an admissible parameter, `t ^ d / [d] + 1 = [d + 1] / [d]` is a unit unless `d` is `0`
or `-1`. -/
theorem Admissible.isUnit_diagC_add_one (ht : Admissible t) {d : ℤ} (hd : d ≠ 0)
    (hd' : d ≠ -1) : IsUnit (diagC t d + 1) := by
  have h1 := ht.qinv_mul hd
  have h2 : diagC t d + 1 = qinv t d * qnum t (d + 1) := by
    rw [diagC, qnum_add_one]
    linear_combination -h1
  rw [h2]
  exact (IsUnit.of_mul_eq_one _ h1).mul (ht.isUnit_qnum (by omega))

/-- At an admissible parameter, `t ^ d / [d] + 1` is a unit when `|d| ≥ 2`. -/
theorem Admissible.isUnit_diagC_add_one_of_le (ht : Admissible t) {d : ℤ} (hd : 2 ≤ |d|) :
    IsUnit (diagC t d + 1) := by
  refine ht.isUnit_diagC_add_one ?_ ?_ <;>
  · rintro rfl
    norm_num at hd

/-- At an admissible parameter `t`, an element on which the diagonal coefficient `t` of two
entries side by side in one row acts by `-1` vanishes: `t + 1` is not a zero divisor. -/
theorem Admissible.eq_zero_of_diagC_one (ht : Admissible t) {x : R}
    (h : diagC t 1 * x = -x) : x = 0 := by
  have h2 : qnum t ((1 : ℕ) + 1 : ℤ) * x = 0 := by
    have h3 : qnum t ((1 : ℕ) + 1 : ℤ) = (t : R) + 1 := by
      rw [qnum_add_one, Nat.cast_one, qnum_one, zp_one]
      ring
    rw [h3]
    rw [diagC_one] at h
    linear_combination h
  exact (ht 1).mul_right_eq_zero.1 h2

/-- The action of the seminormal matrix of a generator on a function on the standard tableaux,
taken as a column. -/
theorem seminormalRep_T_mulVec (ht : Admissible t) (i : Fin (N - 1)) (y : Std N → R)
    (U : Std N) :
    (seminormalRep ht N (T ((t : R) - 1) (t : R) i)).mulVec y U =
      diagC t (U.content (posR i) - U.content (posL i)) * y U +
        ∑ V : Std N, if V.content ∘ Equiv.swap (posL i) (posR i) = U.content then
          offC t (V.content (posR i) - V.content (posL i)) * y V else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, seminormalRep_T_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul]
  congr 1
  rw [Finset.sum_ite_eq' Finset.univ U fun V =>
    diagC t (V.content (posR i) - V.content (posL i)) * y V, if_pos (Finset.mem_univ U)]

/-- A function `y` on the standard tableaux with `N` cells is a skew sign vector for the strands
from `m` on when every generator `T_i` with `m ≤ i` of the Hecke algebra on `N` strands acts on
it, taken as a column, by `-1` through the seminormal matrices. -/
def IsSkewSign (ht : Admissible t) (m : ℕ) (y : Std N → R) : Prop :=
  ∀ i : Fin (N - 1), m ≤ i.val →
    (seminormalRep ht N (T ((t : R) - 1) (t : R) i)).mulVec y = -y

variable {ht : Admissible t} {m : ℕ} {y : Std N → R}

/-- The relation between the coefficients of a skew sign vector at a tableau and at the tableau
with two consecutive entries, at positions from `m` on, exchanged. -/
theorem IsSkewSign.diagC_add_one_mul_add (hy : IsSkewSign ht m y) (U : Std N) (p : Fin N)
    (hp : p.val + 1 < N) (hmp : m ≤ p.val)
    (hd : 2 ≤ |U.content ⟨p.val + 1, hp⟩ - U.content p|) :
    (diagC t (U.content ⟨p.val + 1, hp⟩ - U.content p) + 1) * y U +
      offC t (U.content p - U.content ⟨p.val + 1, hp⟩) * y (U.swap p hp hd) = 0 := by
  classical
  have h := congrFun (hy ⟨p.val, by omega⟩ hmp) U
  rw [seminormalRep_T_mulVec, Pi.neg_apply] at h
  have hL : (posL (⟨p.val, by omega⟩ : Fin (N - 1)) : Fin N) = p := rfl
  have hR : (posR (⟨p.val, by omega⟩ : Fin (N - 1)) : Fin N) = ⟨p.val + 1, hp⟩ := rfl
  rw [hL, hR] at h
  rw [Finset.sum_eq_single (U.swap p hp hd)] at h
  · rw [if_pos] at h
    · rw [Std.swap_content, Std.swap_content, Equiv.swap_apply_right, Equiv.swap_apply_left]
        at h
      linear_combination h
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

/-- A skew sign vector is skew supported. -/
theorem IsSkewSign.isSkewSupported (hy : IsSkewSign ht m y) : IsSkewSupported m y where
  eq_zero_of_content_succ U p hp hmp hc := by
    classical
    have h := congrFun (hy ⟨p.val, by omega⟩ hmp) U
    rw [seminormalRep_T_mulVec, Pi.neg_apply] at h
    have hL : (posL (⟨p.val, by omega⟩ : Fin (N - 1)) : Fin N) = p := rfl
    have hR : (posR (⟨p.val, by omega⟩ : Fin (N - 1)) : Fin N) = ⟨p.val + 1, hp⟩ := rfl
    rw [hL, hR] at h
    rw [Finset.sum_eq_zero] at h
    · have h1 : U.content ⟨p.val + 1, hp⟩ - U.content p = 1 := by rw [hc]; ring
      rw [h1, add_zero] at h
      exact ht.eq_zero_of_diagC_one h
    · intro V _
      split_ifs with hV
      · have h1 : V.content ⟨p.val + 1, hp⟩ - V.content p = -1 := by
          have e1 := congrFun hV p
          have e2 := congrFun hV ⟨p.val + 1, hp⟩
          simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
            at e1 e2
          rw [e1, e2, hc]
          ring
        rw [h1, offC_of_not_le t (by norm_num), zero_mul]
      · rfl
  swap_eq_zero_iff U p hp hd hmp := by
    have h := hy.diagC_add_one_mul_add U p hp hmp hd
    have hu1 := ht.isUnit_diagC_add_one_of_le hd
    have hd' : 2 ≤ |U.content p - U.content ⟨p.val + 1, hp⟩| := by rwa [abs_sub_comm]
    have hu2 : IsUnit (offC t (U.content p - U.content ⟨p.val + 1, hp⟩)) := by
      rw [offC_of_le t hd']
      exact ht.isUnit_one_sub_qinv hd'
    constructor
    · intro h0
      rw [h0, mul_zero, add_zero] at h
      exact hu1.mul_right_eq_zero.1 h
    · intro h0
      rw [h0, mul_zero, zero_add] at h
      exact hu2.mul_right_eq_zero.1 h

variable {z : Std N → R}

theorem IsSkewSign.sub (hy : IsSkewSign ht m y) (hz : IsSkewSign ht m z) :
    IsSkewSign ht m (y - z) := fun i hi => by
  rw [Matrix.mulVec_sub, hy i hi, hz i hi, neg_sub_neg, neg_sub]

theorem IsSkewSign.smul (c : R) (hy : IsSkewSign ht m y) : IsSkewSign ht m (c • y) :=
  fun i hi => by
    rw [Matrix.mulVec_smul, hy i hi, smul_neg]

/-- **Skew sign vectors on a skew shape are proportional.** Two skew sign vectors for the
strands from `m` on are proportional on the standard tableaux of a given shape with given first
`m` cells. -/
theorem IsSkewSign.mul_eq_mul_of_shape_eq (hy : IsSkewSign ht m y) (hz : IsSkewSign ht m z)
    {U V : Std N} (hs : U.shape = V.shape) (hk : ∀ j : Fin N, j.val < m → U.box j = V.box j) :
    y U * z V = z U * y V := by
  have h := ((hz.smul (y U)).sub (hy.smul (z U))).isSkewSupported.eq_zero_iff_of_shape_eq hs hk
  have h0 : y U * z V - z U * y V = 0 := h.1 (by simp [mul_comm])
  exact sub_eq_zero.1 h0

/-- The columns of a matrix on which the seminormal matrices of the generators `T_i` with
`m ≤ i` act by `-1` from the left are skew sign vectors for the strands from `m` on. -/
theorem isSkewSign_col (ht : Admissible t) {m : ℕ} {A : Matrix (Std N) (Std N) R}
    (h : ∀ i : Fin (N - 1), m ≤ i.val →
      seminormalRep ht N (T ((t : R) - 1) (t : R) i) * A = -A) (V : Std N) :
    IsSkewSign ht m fun U => A U V := by
  intro i hi
  funext U
  have h1 := congrFun (congrFun (h i hi) U) V
  rwa [Matrix.mul_apply] at h1

end ContentRep

end HeckeAlgebraB
