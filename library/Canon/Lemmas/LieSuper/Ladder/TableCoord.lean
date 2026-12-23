import Canon.Lemmas.LieSuper.Ladder.Table

/-!
# Tables of structure constants from coordinates

The list programs of `Canon.Lemmas.LieSuper.Ladder.Table` take the brackets of the vectors of a
homogeneous basis and the dual vectors as integer combinations of the basis. This file derives
these from two formulas in coordinates, which are proved once for all vectors instead of once
for each pair of basis vectors: the coordinates of a bracket `[x, y]` and the value `B x y` of
the form, as bilinear expressions in the coordinates of `x` and `y` with integer coefficients.

## Main definitions

* `LieSuperalgebraB.LadderTable.bilin`: the bilinear expression of a list of triples
  `(a, b, c)` on two coordinate vectors, `∑ c • (u a * v b)`.
* `LieSuperalgebraB.LadderTable.coeffPair`: the sum of the coefficients of such a list at a pair
  of places.
* `LieSuperalgebraB.LadderTable.coordTable`: the table of the brackets of the basis vectors from
  the coordinate formula of the bracket.

## Main results

* `LieSuperalgebraB.LadderTable.bracket_basis_eq_comb`: the brackets of the basis vectors are
  the combinations of the table `coordTable`.
* `LieSuperalgebraB.LadderTable.dualVec_eq_smul_comb`: the dual vectors are the combinations of
  lists that invert the Gram matrix of the coordinate formula of the form, up to a common
  denominator.
-/

namespace LieSuperalgebraB

namespace LadderTable

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] {n : ℕ}
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The bilinear expression `∑ c • (u a * v b)` in two coordinate vectors `u` and `v`, over the
triples `(a, b, c)` of a list of pairs of places with integer coefficients. -/
def bilin {R : Type*} [Ring R] (t : List (Fin n × Fin n × ℤ)) (u v : Fin n → R) : R :=
  (t.map fun e => e.2.2 • (u e.1 * v e.2.1)).sum

/-- The sum of the coefficients of a list of triples `(a, b, c)` at the pair of places `(a, j)`,
written for the kernel. -/
noncomputable def coeffPair (t : List (Fin n × Fin n × ℤ)) (a j : ℕ) : ℤ :=
  t.rec 0 fun e _ r => cond (Nat.beq e.1 a) (cond (Nat.beq e.2.1 j) (Int.add e.2.2 r) r) r

/-- The coefficients at a pair of places, with one more triple. -/
theorem coeffPair_cons (e : Fin n × Fin n × ℤ) (t : List (Fin n × Fin n × ℤ)) (a j : ℕ) :
    coeffPair (e :: t) a j = (if (e.1 : ℕ) = a ∧ (e.2.1 : ℕ) = j then e.2.2 else 0) +
      coeffPair t a j := by
  change cond (Nat.beq e.1 a) (cond (Nat.beq e.2.1 j) (e.2.2 + coeffPair t a j) (coeffPair t a j))
    (coeffPair t a j) = _
  rcases h1 : Nat.beq e.1 a
  · rw [if_neg fun h => Nat.ne_of_beq_eq_false h1 h.1, zero_add, cond_false]
  · rcases h2 : Nat.beq e.2.1 j
    · rw [if_neg fun h => Nat.ne_of_beq_eq_false h2 h.2, zero_add, cond_true, cond_false]
    · rw [if_pos ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩, cond_true, cond_true]

/-- The coefficients at a pair of places vanish when the second place is not below `n`. -/
theorem coeffPair_of_le (t : List (Fin n × Fin n × ℤ)) (a : ℕ) {j : ℕ} (hj : n ≤ j) :
    coeffPair t a j = 0 := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    have h : ¬((e.1 : ℕ) = a ∧ (e.2.1 : ℕ) = j) := fun h => (e.2.1.2.trans_le hj).ne h.2
    rw [coeffPair_cons, ih, if_neg h, add_zero]

/-- The bilinear expression of a list on the coordinates of two basis vectors is the sum of its
coefficients at the pair of their places. -/
theorem bilin_single (t : List (Fin n × Fin n × ℤ)) (a j : Fin n) :
    bilin t (Finsupp.single a (1 : K)) (Finsupp.single j (1 : K)) = (coeffPair t a j : K) := by
  induction t with
  | nil => simp [bilin, coeffPair]
  | cons e t ih =>
    have h : bilin (e :: t) (Finsupp.single a (1 : K)) (Finsupp.single j (1 : K)) =
        e.2.2 • ((Finsupp.single a (1 : K)) e.1 * (Finsupp.single j (1 : K)) e.2.1) +
          bilin t (Finsupp.single a (1 : K)) (Finsupp.single j (1 : K)) := by
      simp [bilin]
    rw [h, ih, coeffPair_cons, Int.cast_add, Finsupp.single_apply, Finsupp.single_apply]
    simp only [Fin.val_inj, @eq_comm _ e.1 a, @eq_comm _ e.2.1 j]
    split_ifs <;> simp_all

/-- The table of the brackets of the basis vectors, from the bilinear expressions `cob m` of the
coordinates of a bracket: the coefficients at a pair of places, without the zeros. -/
noncomputable def coordTable (cob : ℕ → List (Fin n × Fin n × ℤ)) (a j : ℕ) : List (ℕ × ℤ) :=
  ((List.range n).map fun m => (m, coeffPair (cob m) a j)).filter (·.2 ≠ 0)

/-- **The table of the brackets from coordinates.** If the coordinates of every bracket
`[x, y]` in the basis `w` are the bilinear expressions `cob m` in the coordinates of `x` and
`y`, then the bracket of two basis vectors is the combination of the basis that `coordTable`
lists. -/
theorem bracket_basis_eq_comb (w : g.HomogeneousBasis (Fin n))
    (cob : ℕ → List (Fin n × Fin n × ℤ))
    (hrepr : ∀ (x y : L) (m : Fin n),
      w.basis.repr (g.bracket x y) m = bilin (cob m) (w.basis.repr x) (w.basis.repr y))
    (a j : Fin n) :
    g.bracket (w.basis a) (w.basis j) = comb (extend w.basis) (coordTable cob a j) := by
  rw [coordTable, comb_filter, comb, List.map_map, ← sum_fin_eq_sum_range n]
  refine (w.basis.sum_repr _).symm.trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [hrepr, Module.Basis.repr_self, Module.Basis.repr_self, bilin_single, Function.comp_apply,
    extend_val, Int.cast_smul_eq_zsmul]

/-- **The dual vectors from coordinates.** If the form is the bilinear expression `gram` in the
coordinates of the basis `w`, and the lists `DL c` of integer coefficients invert the matrix of
`gram` up to the factor `d`, then the vector dual to `w c` is `d⁻¹` times the combination of the
basis that `DL c` lists. -/
theorem dualVec_eq_smul_comb (h : g.IsMetrized B) (w : g.HomogeneousBasis (Fin n))
    (gram : List (Fin n × Fin n × ℤ)) (DL : ℕ → List (ℕ × ℤ)) (d : ℤ)
    (hform : ∀ x y : L, B x y = bilin gram (w.basis.repr x) (w.basis.repr y))
    (hDL : ∀ j c : Fin n,
      ((DL c).map fun f => f.2 * coeffPair gram j f.1).sum = if j = c then d else 0)
    (hd : (d : K) ≠ 0) (c : Fin n) :
    dualVec B w.basis c = (d : K)⁻¹ • comb (extend w.basis) (DL c) := by
  have hG := h.isUnit_det_toMatrix w.basis
  have hgram : ∀ (j : Fin n) (s : ℕ),
      B (w.basis j) (extend w.basis s) = (coeffPair gram j s : K) := by
    intro j s
    by_cases hs : s < n
    · have h1 : extend w.basis s = w.basis ⟨s, hs⟩ := extend_val w.basis ⟨s, hs⟩
      rw [h1, hform, Module.Basis.repr_self, Module.Basis.repr_self, bilin_single]
    · rw [extend_of_le w.basis (Nat.not_lt.1 hs), map_zero,
        coeffPair_of_le gram j (Nat.not_lt.1 hs), Int.cast_zero]
  have hpair : ∀ j : Fin n, B (w.basis j) (comb (extend w.basis) (DL c)) =
      ((if j = c then d else 0 : ℤ) : K) := by
    intro j
    have h1 := map_comb (B (w.basis j)).toAddMonoidHom (extend w.basis) (DL c)
    simp only [LinearMap.toAddMonoidHom_coe, hgram] at h1
    rw [← hDL j c, h1]
    induction DL c with
    | nil => simp
    | cons f s ih => simp [ih]
  have hX := sum_form_smul_dualVec hG ((d : K)⁻¹ • comb (extend w.basis) (DL c))
  rw [← hX]
  simp only [map_smul, hpair, smul_eq_mul]
  rw [Finset.sum_eq_single c]
  · rw [if_pos rfl, inv_mul_cancel₀ hd, one_smul]
  · intro j _ hj
    rw [if_neg hj, Int.cast_zero, mul_zero, zero_smul]
  · intro hc
    exact absurd (Finset.mem_univ c) hc

end LadderTable

end LieSuperalgebraB
