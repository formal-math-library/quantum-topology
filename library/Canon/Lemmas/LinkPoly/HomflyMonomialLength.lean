import Canon.LinkPoly.HomflyPolynomial
import Canon.Lemmas.Complexity.MonomialBound
import Canon.Lemmas.Diagram.CircleCount

/-!
# The list of monomials of the HOMFLY-PT polynomial has polynomial length

The HOMFLY-PT polynomial of an oriented diagram with `n` crossings and `ℓ` components without
crossings is the sum of the terms of the leaves of the decision tree of Kauffman's skein-template
algorithm.  The tree has depth at most `2 * n` and forks at most once at each level, so it has
at most `2 ^ (2 * n)` leaves; a leaf has made at most `2 * n` splices, has changed the writhe by
at most `4 * n` and has at most `ℓ + 2 * n` components.  Its term
`± z ^ t * a ^ w * ((a - a⁻¹) * z⁻¹) ^ (c - 1)` is one power of `z` times a Laurent polynomial
in `a` with binomial coefficients.  Hence every monomial `a ^ i * z ^ j` of the polynomial has
`|i|, |j| ≤ 6 * n + ℓ` and a coefficient of absolute value at most `2 ^ (4 * n + ℓ)`, and the word
`Complexity.monomialCode` that lists the monomials has length at most a polynomial in `n + ℓ`.
A machine that asks an oracle for the polynomial thus receives an answer of polynomial length.

## Main definitions and results

* `LinkPoly.leavesBounded_skeinTemplateLeaves`: the bounds on the leaves of the decision tree.
* `LinkPoly.monomialBounded_homflyPT`: the bounds on the monomials of the HOMFLY-PT polynomial.
* `LinkPoly.exists_polynomial_length_monomialCode_homflyPT_le`: the length of the list of
  monomials of the HOMFLY-PT polynomial is bounded by a polynomial in the number of crossings
  plus the number of components without crossings.
-/

namespace LinkPoly

open Diagram LaurentPolynomial Complexity

/-! ### The leaves of the decision tree -/

/-- The list `L` of leaves has at most `m` members, and each of them has made at most `k`
splices more than `l`, has a writhe that differs from that of `l` by at most `2 * k` and has at
most `k` components more than `l`. -/
def LeavesBounded (m k : ℕ) (l : ℕ × ℕ × ℤ × ℕ) (L : List (ℕ × ℕ × ℤ × ℕ)) : Prop :=
  L.length ≤ m ∧
    ∀ x ∈ L, x.1 ≤ l.1 + k ∧ (x.2.2.1 - l.2.2.1).natAbs ≤ 2 * k ∧ x.2.2.2 ≤ l.2.2.2 + k

/-- The leaves below a partial walk that may still walk along `fuel` arcs: there are at most
`2 ^ fuel` of them, and each has made at most `fuel` splices more, has changed the writhe by at
most `2 * fuel` more and has closed at most `fuel` components more than the partial walk. -/
theorem leavesBounded_skeinTemplateLeavesAux (D : PD) (o : D.Orientation) (ord : List D.Dart) :
    ∀ (fuel : ℕ) (sp vis : List D.Crossing) (tr : List D.Dart) (d : D.Dart)
      (l : ℕ × ℕ × ℤ × ℕ),
      LeavesBounded (2 ^ fuel) fuel l (skeinTemplateLeavesAux D o ord fuel sp vis tr d l) := by
  intro fuel
  induction fuel with
  | zero =>
    intro sp vis tr d l
    rw [skeinTemplateLeavesAux]
    exact ⟨Nat.zero_le _, fun x hx => absurd hx List.not_mem_nil⟩
  | succ fuel ih =>
    intro sp vis tr d l
    -- the continuation after one arc
    have hgo : ∀ (sp' : List D.Crossing) (d' : D.Dart) (l' : ℕ × ℕ × ℤ × ℕ),
        l'.1 ≤ l.1 + 1 → (l'.2.2.1 - l.2.2.1).natAbs ≤ 2 → l'.2.2.2 = l.2.2.2 →
        LeavesBounded (2 ^ fuel) (fuel + 1) l
          (if d' ∈ d :: tr then
            match firstFreeDart D o ord (d :: tr) with
            | some d'' =>
              skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d''
                (l'.1, l'.2.1, l'.2.2.1, l'.2.2.2 + 1)
            | none => [(l'.1, l'.2.1, l'.2.2.1, l'.2.2.2 + 1)]
          else skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d' l') := by
      intro sp' d' l' h₁ h₂ h₃
      have hrec : ∀ (d'' : D.Dart) (l'' : ℕ × ℕ × ℤ × ℕ), l''.1 = l'.1 → l''.2.2.1 = l'.2.2.1 →
          l''.2.2.2 ≤ l'.2.2.2 + 1 → LeavesBounded (2 ^ fuel) (fuel + 1) l
            (skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d'' l'') := by
        intro d'' l'' e₁ e₂ e₃
        obtain ⟨hlen, hx⟩ := ih sp' ((D.edge d).1 :: vis) (d :: tr) d'' l''
        refine ⟨hlen, fun x hx' => ?_⟩
        obtain ⟨a₁, a₂, a₃⟩ := hx x hx'
        refine ⟨by omega, ?_, by omega⟩
        rw [e₂] at a₂
        omega
      split_ifs with hmem
      · cases firstFreeDart D o ord (d :: tr) with
        | some d'' => exact hrec _ _ rfl rfl le_rfl
        | none =>
          refine ⟨Nat.one_le_two_pow, fun x hx => ?_⟩
          rw [List.mem_singleton] at hx
          subst hx
          refine ⟨(?_ : l'.1 ≤ _), (?_ : (l'.2.2.1 - l.2.2.1).natAbs ≤ _),
            (?_ : l'.2.2.2 + 1 ≤ _)⟩ <;> omega
      · exact hrec _ _ rfl rfl (Nat.le_succ _)
    have happ : ∀ L L' : List (ℕ × ℕ × ℤ × ℕ), LeavesBounded (2 ^ fuel) (fuel + 1) l L →
        LeavesBounded (2 ^ fuel) (fuel + 1) l L' →
        LeavesBounded (2 ^ (fuel + 1)) (fuel + 1) l (L ++ L') := by
      intro L L' h h'
      refine ⟨?_, fun x hx => ?_⟩
      · rw [List.length_append, pow_succ]
        have := h.1
        have := h'.1
        omega
      · rcases List.mem_append.1 hx with hx | hx
        · exact h.2 x hx
        · exact h'.2 x hx
    have hmono : ∀ L : List (ℕ × ℕ × ℤ × ℕ), LeavesBounded (2 ^ fuel) (fuel + 1) l L →
        LeavesBounded (2 ^ (fuel + 1)) (fuel + 1) l L := fun L h =>
      ⟨h.1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)), h.2⟩
    have hsign := D.sign_eq_one_or o (D.edge d).1
    rw [skeinTemplateLeavesAux]
    by_cases hsp : (D.edge d).1 ∈ sp
    · rw [if_pos hsp]
      exact hmono _ (hgo sp _ _ (Nat.le_succ _) (by simp) rfl)
    · rw [if_neg hsp]
      by_cases hvis : (D.edge d).1 ∈ vis ∨ D.isOver (D.edge d) = true
      · rw [if_pos hvis]
        exact hmono _ (hgo sp _ _ (Nat.le_succ _) (by simp) rfl)
      · rw [if_neg hvis]
        refine happ _ _ (hgo sp _ _ (Nat.le_succ _) ?_ rfl) (hgo _ _ _ le_rfl ?_ rfl)
        · change (l.2.2.1 - 2 * D.sign o (D.edge d).1 - l.2.2.1).natAbs ≤ 2
          rcases hsign with h | h <;> rw [h] <;> omega
        · change (l.2.2.1 - D.sign o (D.edge d).1 - l.2.2.1).natAbs ≤ 2
          rcases hsign with h | h <;> rw [h] <;> omega

/-- **The leaves of the decision tree of the skein-template algorithm.** A diagram with `n`
crossings and `ℓ` components without crossings has at most `2 ^ (2 * n)` leaves, and each leaf
has made at most `2 * n` splices, has changed the writhe by at most `4 * n` and has at most
`ℓ + 2 * n` components. -/
theorem leavesBounded_skeinTemplateLeaves (D : PD) (o : D.Orientation) (ord : List D.Dart) :
    LeavesBounded (2 ^ (D.numCrossings + D.numCrossings)) (D.numCrossings + D.numCrossings)
      (0, 0, 0, D.loops) (skeinTemplateLeaves D o ord) := by
  unfold skeinTemplateLeaves
  cases firstFreeDart D o (ord ++ D.dartList) [] with
  | some d => exact leavesBounded_skeinTemplateLeavesAux D o _ _ _ _ _ _ _
  | none =>
    refine ⟨Nat.one_le_two_pow, fun x hx => ?_⟩
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_add_right _ _⟩

/-! ### The terms of the leaves -/

/-- The coefficients of `(a - a⁻¹) ^ k` have absolute value at most `2 ^ k`, and its monomials
have exponents of absolute value at most `k`. -/
theorem coeff_sub_pow_bound (k : ℕ) (i : ℤ) :
    ((((T 1 - T (-1) : LaurentPolynomial ℤ)) ^ k).coeff i).natAbs ≤ 2 ^ k ∧
      ((((T 1 - T (-1) : LaurentPolynomial ℤ)) ^ k).coeff i ≠ 0 → i.natAbs ≤ k) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, ← T_zero, T_apply]
    split_ifs with h
    · exact ⟨le_rfl, fun _ => by omega⟩
    · exact ⟨Nat.zero_le _, fun h' => absurd rfl h'⟩
  | succ k ih =>
    have e : ((T 1 - T (-1) : LaurentPolynomial ℤ) ^ (k + 1)).coeff i =
        ((T 1 - T (-1) : LaurentPolynomial ℤ) ^ k).coeff (i - 1) -
          ((T 1 - T (-1) : LaurentPolynomial ℤ) ^ k).coeff (i + 1) := by
      rw [pow_succ, mul_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T, T,
        AddMonoidAlgebra.coeff_mul_single_apply, AddMonoidAlgebra.coeff_mul_single_apply,
        mul_one, mul_one, neg_neg, ← sub_eq_add_neg]
    rw [e]
    obtain ⟨h₁, h₁'⟩ := ih (i - 1)
    obtain ⟨h₂, h₂'⟩ := ih (i + 1)
    refine ⟨(Int.natAbs_sub_le _ _).trans ?_, fun h => ?_⟩
    · rw [pow_succ]
      omega
    · by_cases h0 : ((T 1 - T (-1) : LaurentPolynomial ℤ) ^ k).coeff (i - 1) = 0
      · rw [h0, zero_sub, neg_ne_zero] at h
        have := h₂' h
        omega
      · have := h₁' h0
        omega

/-- The term of a leaf with `t` splices, writhe change `w` and `c` components: its monomials
`a ^ i * z ^ j` have `|j| ≤ t + c` and `|i| ≤ |w| + c`, and its coefficients have absolute value
at most `2 ^ c`. -/
theorem monomialBounded_leafTerm (t tm : ℕ) (w : ℤ) (c N : ℕ) (ht : t + c ≤ N)
    (hw : w.natAbs + c ≤ N) :
    MonomialBounded N (2 ^ c)
      ((-1) ^ tm * T (t : ℤ) * C (T w : LaurentPolynomial ℤ) *
        (C (T 1 - T (-1) : LaurentPolynomial ℤ) * T (-1)) ^ (c - 1)) := by
  have e : ((-1) ^ tm * T (t : ℤ) * C (T w : LaurentPolynomial ℤ) *
      (C (T 1 - T (-1) : LaurentPolynomial ℤ) * T (-1)) ^ (c - 1) :
        LaurentPolynomial (LaurentPolynomial ℤ)) =
      C ((-1) ^ tm * (T w * (T 1 - T (-1)) ^ (c - 1))) * T ((t : ℤ) - ((c - 1 : ℕ) : ℤ)) := by
    simp only [mul_pow, T_pow, T_sub, map_mul, map_pow, map_neg, map_one, mul_neg_one]
    ring
  have hshift : ∀ (f : LaurentPolynomial ℤ) (i : ℤ), (T w * f).coeff i = f.coeff (i - w) :=
    fun f i => by rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]
  rw [e, ← single_eq_C_mul_T]
  intro j i
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hj
  · obtain ⟨h₁, h₂⟩ := coeff_sub_pow_bound (c - 1) (i - w)
    have hpow : 2 ^ (c - 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le c 1)
    have key : (((-1 : LaurentPolynomial ℤ) ^ tm *
        (T w * (T 1 - T (-1)) ^ (c - 1))).coeff i).natAbs =
        (((T 1 - T (-1) : LaurentPolynomial ℤ) ^ (c - 1)).coeff (i - w)).natAbs := by
      rcases neg_one_pow_eq_or (LaurentPolynomial ℤ) tm with h | h
      · rw [h, one_mul, hshift]
      · rw [h, neg_one_mul, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, Int.natAbs_neg,
          hshift]
    refine ⟨key ▸ h₁.trans hpow, fun h => ?_⟩
    have h' : ((T 1 - T (-1) : LaurentPolynomial ℤ) ^ (c - 1)).coeff (i - w) ≠ 0 := by
      rw [← Int.natAbs_ne_zero, ← key, Int.natAbs_ne_zero]
      exact h
    have := h₂ h'
    omega
  · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact ⟨Nat.zero_le _, fun h => absurd rfl h⟩

/-! ### The polynomial -/

/-- **The monomials of the HOMFLY-PT polynomial.** For an oriented diagram with `n` crossings and
`ℓ` components without crossings, every monomial `a ^ i * z ^ j` of the HOMFLY-PT polynomial has
`|i|, |j| ≤ 6 * n + ℓ`, and every coefficient has absolute value at most `2 ^ (4 * n + ℓ)`. -/
theorem monomialBounded_homflyPT (D : PD) (o : D.Orientation) :
    MonomialBounded (6 * D.numCrossings + D.loops) (2 ^ (4 * D.numCrossings + D.loops))
      (homflyPT D o) := by
  obtain ⟨hlen, hleaf⟩ := leavesBounded_skeinTemplateLeaves D o []
  rw [homflyPT, skeinTemplateSum]
  have hsum := MonomialBounded.list_sum (N := 6 * D.numCrossings + D.loops)
    (A := 2 ^ (D.loops + (D.numCrossings + D.numCrossings)))
    (l := (skeinTemplateLeaves D o []).map fun (t, tm, w, c) =>
      (-1) ^ tm * T (t : ℤ) * C (T w : LaurentPolynomial ℤ) *
        (C (T 1 - T (-1) : LaurentPolynomial ℤ) * T (-1)) ^ (c - 1)) (fun q hq => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
      obtain ⟨h₁, h₂, h₃⟩ := hleaf x hx
      obtain ⟨t, tm, w, c⟩ := x
      change t ≤ 0 + (D.numCrossings + D.numCrossings) at h₁
      change (w - 0).natAbs ≤ 2 * (D.numCrossings + D.numCrossings) at h₂
      change c ≤ D.loops + (D.numCrossings + D.numCrossings) at h₃
      rw [sub_zero] at h₂
      exact (monomialBounded_leafTerm t tm w c _ (by omega) (by omega)).mono
        (Nat.pow_le_pow_right (by norm_num) h₃))
  refine hsum.mono ?_
  rw [List.length_map]
  calc (skeinTemplateLeaves D o []).length * 2 ^ (D.loops + (D.numCrossings + D.numCrossings))
      ≤ 2 ^ (D.numCrossings + D.numCrossings) *
          2 ^ (D.loops + (D.numCrossings + D.numCrossings)) := Nat.mul_le_mul_right _ hlen
    _ = 2 ^ (4 * D.numCrossings + D.loops) := by
      rw [← pow_add]
      congr 1
      ring

/-- **The list of monomials of the HOMFLY-PT polynomial has polynomial length.** The word
`Complexity.monomialCode` that writes the HOMFLY-PT polynomial of an oriented diagram by the list
of its monomials has length at most a polynomial, of degree three, in the number of crossings
plus the number of components without crossings. -/
theorem exists_polynomial_length_monomialCode_homflyPT_le :
    ∃ B : Polynomial ℕ, ∀ (D : PD) (o : D.Orientation),
      (monomialCode (homflyPT D o)).length ≤ B.eval (D.numCrossings + D.loops) := by
  refine ⟨Polynomial.C 3 * (Polynomial.C 12 * Polynomial.X + Polynomial.C 1) ^ 2 *
    (Polynomial.C 6 * Polynomial.X + Polynomial.C 4), fun D o => ?_⟩
  have h := (monomialBounded_homflyPT D o).length_monomialCode_le
    (e := 6 * D.numCrossings + D.loops + 1)
    (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
    (Nat.pow_lt_pow_right (by norm_num) (by omega))
  refine h.trans ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X]
  generalize D.numCrossings = n
  generalize D.loops = ℓ
  have h₁ : 2 * (6 * n + ℓ) + 1 ≤ 12 * (n + ℓ) + 1 := by omega
  have h₂ : 6 * n + ℓ + 1 + 3 ≤ 6 * (n + ℓ) + 4 := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h₁ 2)) h₂

end LinkPoly
