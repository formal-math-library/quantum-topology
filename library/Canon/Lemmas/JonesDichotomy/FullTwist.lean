import Canon.Lemmas.JonesDichotomy.GenericPlat

/-!
# The full twist in the generic path model

In the generic path model at a unit `A`, with loop value `-A² - A⁻²`, the full twist of the first
`m` strands is diagonal in the basis of walks: it multiplies a walk that visits the vertex `v`
after `m` steps by `A ^ (v² - 1 - 3m)`, that is by `A ^ (a (a + 2) - 3m)` at the height
`a = v - 1`. No Lagrange projector and no minimal polynomial of the twist is needed.

The full twist is written as the product of the Jucys–Murphy words
`σ_{k-1} ⋯ σ_1 σ_0 σ_0 σ_1 ⋯ σ_{k-1}`, in which the strand at the place `k` runs once around the
strands before it. The matrix of this word is the diagonal matrix of the values of the step of a
walk from the place `k` to the place `k + 1`: `A ^ (2v - 2)` for a step up from the vertex `v`
and `A ^ (-2v - 2)` for a step down. This follows by induction from one identity between the
matrix `A + A⁻¹ e_i` of a crossing and two such diagonal matrices, which in turn rests on the
relation `(A ^ (2z) - A ^ (-2z)) λ_{z+1} = (A ^ (-2z-2) - A ^ (2z+2)) λ_z` between the weights
of neighbouring vertices. Only the hypotheses of the Temperley–Lieb relations are used: the
weights of the vertices `1, …, r - 1` do not vanish and the walks have fewer than `r` steps.

## Main definitions

* `JonesRep.Generic.stepValue A v v'`: the value of a step from the vertex `v` to `v'`.
* `JonesRep.Generic.stepMatrix A r n ℓ j`: the diagonal matrix of the step values at the place
  `j`.
* `JonesRep.Generic.twistValue A m v`: the scalar `A ^ (v² - 1 - 3m)`.
* `JonesRep.Generic.jmWord n k hk`: the Jucys–Murphy word at the place `k`.
* `JonesRep.Generic.fullTwistWord n m hm`: the full twist on the first `m` strands.

## Main statements

* `JonesRep.Generic.braid_mul_stepMatrix_mul_braid`: the Jucys–Murphy step
  `(A + A⁻¹ e_i) D_i (A + A⁻¹ e_i) = D_{i+1}`.
* `JonesRep.Generic.wordMatrix_jmWord`: the matrix of a Jucys–Murphy word.
* `JonesRep.Generic.wordMatrix_fullTwistWord`: the full twist is diagonal, with the values
  `twistValue`.
* `JonesRep.Generic.wordMatrix_mul_invRev`, `JonesRep.Generic.wordMatrix_invRev_mul`: the matrix
  of the inverse word is the inverse matrix.
* `JonesRep.Generic.wordMatrix_flatten_replicate_invRev_fullTwistWord_four`: `k` inverse full
  twists of four strands have the matrix `A ^ (12k) (P₀ + Y ^ k P₁ + Y ^ (3k) P₂)`, `Y = A⁻⁸`,
  with the diagonal projections to the walks at the vertices `1`, `3`, `5` after four steps.
-/

namespace JonesRep.Generic

open Matrix

variable {K : Type*} [Field K] {r n ℓ : ℕ} {A δ : K}

/-! ### The weights and the powers of `A` -/

/-- The weights of two neighbouring vertices in terms of the powers of `A`, for
`δ = -A² - A⁻²`: `(A ^ (2z) - A ^ (-2z)) λ_{z+1} = (A ^ (-2z-2) - A ^ (2z+2)) λ_z`. -/
theorem pow_sub_pow_mul_weight_succ (hA : A ≠ 0) (hδ : δ = -A ^ 2 - A⁻¹ ^ 2) (z : ℕ) :
    (A ^ (2 * z) - A⁻¹ ^ (2 * z)) * weight δ (z + 1) =
      (A⁻¹ ^ (2 * z + 2) - A ^ (2 * z + 2)) * weight δ z := by
  have hAB : A * A⁻¹ = 1 := mul_inv_cancel₀ hA
  generalize A⁻¹ = B at hAB hδ ⊢
  induction z with
  | zero => simp [weight_zero]
  | succ z ih =>
    have hw : weight δ (z + 1 + 1) = δ * weight δ (z + 1) - weight δ z := by
      have := weight_add δ z
      linear_combination this
    rw [hw]
    linear_combination (-1 : K) * ih +
      (B ^ (2 * z) - A ^ (2 * z)) * weight δ (z + 1) * (A * B + 1) * hAB +
      (A ^ (2 * z) * A ^ 2 - B ^ (2 * z) * B ^ 2) * weight δ (z + 1) * hδ

/-- The value attached to a step of a walk from the vertex `v` to the vertex `v'`: `A ^ (2v - 2)`
for a step up and `A ^ (-2v - 2)` for a step down. -/
def stepValue (A : K) (v v' : ℕ) : K :=
  if v' = v + 1 then A ^ (2 * (v : ℤ) - 2) else A ^ (-(2 * (v : ℤ)) - 2)

/-- The value of a step up, with natural powers. -/
theorem stepValue_succ (hA : A ≠ 0) (v : ℕ) :
    stepValue A v (v + 1) = A ^ (2 * v) * A⁻¹ ^ 2 := by
  unfold stepValue
  rw [if_pos rfl, zpow_sub₀ hA, div_eq_mul_inv, inv_pow]
  norm_cast

/-- The value of a step down, with natural powers. -/
theorem stepValue_of_ne (v : ℕ) {v' : ℕ} (h : v' ≠ v + 1) :
    stepValue A v v' = A⁻¹ ^ (2 * v + 2) := by
  unfold stepValue
  rw [if_neg h, show -(2 * (v : ℤ)) - 2 = -((2 * v + 2 : ℕ) : ℤ) by push_cast; ring,
    _root_.zpow_neg, zpow_natCast, inv_pow]

/-- The sum over the neighbours of a vertex of the step values times the weights. -/
theorem sum_adj_stepValue_mul_weight (hA : A ≠ 0) (hδ : δ = -A ^ 2 - A⁻¹ ^ 2) {a : ℕ}
    (h0 : a ≠ 0) (ha : a + 1 < r) :
    ∑ v : Fin r, (if Adj v a then stepValue A a v * weight δ v else 0) =
      -(A ^ (2 * a) + A⁻¹ ^ (2 * a)) * weight δ a := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  rw [Fin.sum_univ_eq_sum_range
    (fun v => if Adj v (j + 1) then stepValue A (j + 1) v * weight δ v else 0) r]
  have key : ∀ v ∈ Finset.range r,
      (if Adj v (j + 1) then stepValue A (j + 1) v * weight δ v else 0) =
        (if v = j then A⁻¹ ^ (2 * (j + 1) + 2) * weight δ v else 0) +
          (if v = j + 2 then A ^ (2 * (j + 1)) * A⁻¹ ^ 2 * weight δ v else 0) := by
    intro v _
    by_cases h1 : v = j
    · subst h1
      rw [if_pos rfl, if_neg (show ¬ v = v + 2 by omega), add_zero]
      by_cases hv : v = 0
      · subst hv; simp [weight_zero]
      · rw [if_pos ⟨hv, Or.inl rfl⟩, stepValue_of_ne _ (by omega)]
    · by_cases h2 : v = j + 2
      · subst h2
        rw [if_neg h1, if_pos rfl, zero_add, if_pos ⟨by omega, Or.inr rfl⟩, stepValue_succ hA]
      · rw [if_neg h1, if_neg h2, if_neg, add_zero]
        rintro ⟨_, h3 | h3⟩ <;> omega
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 (by omega)), if_pos (Finset.mem_range.2 (by omega))]
  have hc := pow_sub_pow_mul_weight_succ hA hδ (j + 1)
  have hw := weight_add δ j
  have hAB : A * A⁻¹ = 1 := mul_inv_cancel₀ hA
  generalize A⁻¹ = B at hc hAB hδ ⊢
  linear_combination B ^ (2 * (j + 1)) * B ^ 2 * hw + B ^ 2 * hc +
    B ^ (2 * (j + 1)) * B ^ 2 * weight δ (j + 1) * hδ -
    (A ^ (2 * (j + 1)) + B ^ (2 * (j + 1))) * (A * B + 1) * weight δ (j + 1) * hAB

/-- Between two generators at the same place, a diagonal matrix that depends on the vertices at
the sites `k` and `k + 1` becomes a scalar that depends on the vertex at the site `k`. -/
theorem bigTL_mul_diagonal_mul_apply (k : ℕ) (hk : k + 2 ≤ n) (g : ℕ → ℕ → K) (c : K)
    (p q : Fin (n + 1) → Fin r)
    (hc : ∑ v : Fin r, (if Adj v (q ⟨k, by omega⟩) then
        g (q ⟨k, by omega⟩) v * weight δ v else 0) = c * weight δ (q ⟨k, by omega⟩))
    (hw : weight δ (q ⟨k, by omega⟩ : ℕ) ≠ 0) :
    (bigTL δ r n k hk *
        Matrix.diagonal (fun x : Fin (n + 1) → Fin r =>
          g (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩)) *
        bigTL δ r n k hk) p q = c * bigTL δ r n k hk p q := by
  have e : (bigTL δ r n k hk *
        Matrix.diagonal (fun x : Fin (n + 1) → Fin r =>
          g (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩)) *
        bigTL δ r n k hk) p q =
      ∑ v, (bigTL δ r n k hk * Matrix.diagonal (fun x : Fin (n + 1) → Fin r =>
          g (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩))) p (Function.update q ⟨k + 1, by omega⟩ v) *
        amp δ r n k hk q v :=
    mul_siteOp_apply _ _ _ _ _
  rw [e]
  simp only [Matrix.mul_diagonal, bigTL_apply_update, update_mk_apply]
  simp only [amp, bigTL_apply]
  simp only [show ¬ k = k + 1 by omega, show ¬ k + 2 = k + 1 by omega, if_false, if_true]
  set a : ℕ := (q ⟨k, by omega⟩ : ℕ) with ha
  set c' : ℕ := (q ⟨k + 2, by omega⟩ : ℕ) with hc'
  set bp : Fin r := p ⟨k + 1, by omega⟩ with hbp
  set bq : Fin r := q ⟨k + 1, by omega⟩ with hbq
  have hagree : ∀ v : Fin r, (∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 →
      p j = if (j : ℕ) = k + 1 then v else q j) ↔
        ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → p j = q j := by
    intro v
    constructor
    · intro h j hj; rw [h j hj, if_neg hj]
    · intro h j hj; rw [h j hj, if_neg hj]
  simp only [hagree]
  by_cases h : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → p j = q j
  · simp only [if_pos h]
    unfold kern
    by_cases hcond : a = c' ∧ Adj bp a ∧ Adj bq a
    · rw [if_pos hcond]
      have hterm : ∀ v : Fin r,
          (if a = c' ∧ Adj (bp : ℕ) a ∧ Adj (v : ℕ) a then weight δ bp / weight δ a else 0) *
              g a v *
            (if a = c' ∧ Adj (v : ℕ) a ∧ Adj (bq : ℕ) a then weight δ v / weight δ a else 0) =
          (if Adj (v : ℕ) a then g a v * weight δ v else 0) *
            (weight δ bp / (weight δ a * weight δ a)) := by
        intro v
        by_cases hv : Adj (v : ℕ) a
        · rw [if_pos ⟨hcond.1, hcond.2.1, hv⟩, if_pos ⟨hcond.1, hv, hcond.2.2⟩, if_pos hv]
          field_simp
        · rw [if_neg (fun hh => hv hh.2.2), if_neg hv, zero_mul, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl (fun v _ => hterm v), ← Finset.sum_mul, hc]
      field_simp
    · rw [if_neg hcond, mul_zero]
      apply Finset.sum_eq_zero
      intro v _
      by_cases h1 : a = c' ∧ Adj (bp : ℕ) a ∧ Adj (v : ℕ) a
      · rw [if_neg (show ¬ (a = c' ∧ Adj (v : ℕ) a ∧ Adj (bq : ℕ) a) from
          fun h3 => hcond ⟨h1.1, h1.2.1, h3.2.2⟩), mul_zero]
      · rw [if_neg h1, zero_mul, zero_mul]
  · simp only [if_neg h, zero_mul, mul_zero, Finset.sum_const_zero]

/-! ### The Jucys–Murphy step -/

/-- The diagonal matrix on walks whose entry at a walk is the value of its step from the place
`j` to the place `j + 1`. -/
def stepMatrix (A : K) (r n ℓ j : ℕ) : Matrix (Path r n ℓ) (Path r n ℓ) K :=
  Matrix.diagonal fun p => stepValue A (p.vertex j) (p.vertex (j + 1))

/-- A diagonal matrix has no entry from a walk to a sequence that is not a walk. -/
theorem isBlock_diagonal {X : Type*} [DecidableEq X] (P : X → Prop) (f : X → K) :
    IsBlock P (Matrix.diagonal f) := by
  intro x y hx hy
  exact Matrix.diagonal_apply_ne _ fun h => hy (h ▸ hx)

/-- The restriction of a diagonal matrix to walks is diagonal. -/
theorem restr_diagonal (f : (Fin (n + 1) → Fin r) → K) :
    restr ℓ (Matrix.diagonal f) = Matrix.diagonal fun p : Path r n ℓ => f p.1 := by
  ext p q
  unfold restr
  by_cases h : p = q
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ fun h' => h (Subtype.ext h')]

/-- Between two copies of the generator `e_i`, the matrix of the step values at the place `i`
becomes a diagonal matrix that depends on the vertex at the place `i` only. -/
theorem tl_mul_stepMatrix_mul_tl (hA : A ≠ 0) (hδ : δ = -A ^ 2 - A⁻¹ ^ 2) (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (i : Fin (n - 1)) :
    tl δ r n ℓ i * stepMatrix A r n ℓ i * tl δ r n ℓ i =
      tl δ r n ℓ i * Matrix.diagonal fun p : Path r n ℓ =>
        -(A ^ (2 * p.vertex i) + A⁻¹ ^ (2 * p.vertex i)) := by
  have hi : (i : ℕ) + 2 ≤ n := by omega
  have hD : stepMatrix A r n ℓ i = restr ℓ (Matrix.diagonal fun x : Fin (n + 1) → Fin r =>
      stepValue A (x ⟨i, by omega⟩) (x ⟨i + 1, by omega⟩)) := by
    rw [restr_diagonal]
    unfold stepMatrix
    congr 1
    funext p
    rw [p.vertex_eq (by omega : (i : ℕ) < n + 1), p.vertex_eq (by omega : (i : ℕ) + 1 < n + 1)]
  rw [hD, tl_eq_restr, restr_mul (bigTL_isBlock i hi ℓ),
    restr_mul ((bigTL_isBlock i hi ℓ).mul (isBlock_diagonal _ _))]
  ext p q
  rw [Matrix.mul_diagonal]
  have hle := isPath_val_le q.2 i (by omega)
  have h := bigTL_mul_diagonal_mul_apply (δ := δ) i hi (stepValue A)
    (-(A ^ (2 * (q.1 ⟨i, by omega⟩ : ℕ)) + A⁻¹ ^ (2 * (q.1 ⟨i, by omega⟩ : ℕ)))) p.1 q.1
    (sum_adj_stepValue_mul_weight hA hδ (IsPath.val_ne_zero q.2 _) (by omega))
    (weight_isPath_ne_zero hw q.2 _)
  rw [q.vertex_eq (by omega : (i : ℕ) < n + 1), mul_comm]
  exact h

/-- **The Jucys–Murphy step.** Conjugating the matrix of the step values at the place `i` by the
matrix `A + A⁻¹ e_i` of the crossing at the place `i` gives the matrix of the step values at the
place `i + 1`. -/
theorem braid_mul_stepMatrix_mul_braid (hA : A ≠ 0) (hδ : δ = -A ^ 2 - A⁻¹ ^ 2) (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (i : Fin (n - 1)) :
    (A • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) + A⁻¹ • tl δ r n ℓ i) * stepMatrix A r n ℓ i *
        (A • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) + A⁻¹ • tl δ r n ℓ i) =
      stepMatrix A r n ℓ (i + 1) := by
  have hi : (i : ℕ) + 2 ≤ n := by omega
  have hAB : A * A⁻¹ = 1 := mul_inv_cancel₀ hA
  have hE := tl_mul_stepMatrix_mul_tl (ℓ := ℓ) hA hδ hr hw i
  have expand : (A • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) + A⁻¹ • tl δ r n ℓ i) *
        stepMatrix A r n ℓ i *
        (A • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) + A⁻¹ • tl δ r n ℓ i) =
      (A * A) • stepMatrix A r n ℓ i +
        (stepMatrix A r n ℓ i * tl δ r n ℓ i + tl δ r n ℓ i * stepMatrix A r n ℓ i) +
        (A⁻¹ * A⁻¹) • (tl δ r n ℓ i * stepMatrix A r n ℓ i * tl δ r n ℓ i) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul]
    rw [hAB, inv_mul_cancel₀ hA, one_smul, one_smul]
    abel
  rw [expand, hE]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, stepMatrix,
    Matrix.diagonal_mul, Matrix.diagonal_apply]
  have hpi := p.vertex_eq (by omega : (i : ℕ) < n + 1)
  have hp1 := p.vertex_eq (by omega : (i : ℕ) + 1 < n + 1)
  have hp2 := p.vertex_eq (by omega : (i : ℕ) + 1 + 1 < n + 1)
  have hqi := q.vertex_eq (by omega : (i : ℕ) < n + 1)
  have hq1 := q.vertex_eq (by omega : (i : ℕ) + 1 < n + 1)
  have hq2 := q.vertex_eq (by omega : (i : ℕ) + 2 < n + 1)
  have sp1 : p.vertex i + 1 = p.vertex (i + 1) ∨ p.vertex (i + 1) + 1 = p.vertex i := by
    rw [hpi, hp1]; exact p.step (by omega)
  have sp2 : p.vertex (i + 1) + 1 = p.vertex (i + 1 + 1) ∨
      p.vertex (i + 1 + 1) + 1 = p.vertex (i + 1) := by
    rw [hp1, hp2]; exact p.step (by omega)
  have sq1 : q.vertex i + 1 = q.vertex (i + 1) ∨ q.vertex (i + 1) + 1 = q.vertex i := by
    rw [hqi, hq1]; exact q.step (by omega)
  have hq0 : q.vertex i ≠ 0 := by rw [hqi]; exact q.val_ne_zero _
  have hqr : q.vertex i < r := by rw [hqi]; exact q.val_lt _
  have htl : tl δ r n ℓ i p q =
      if (∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) ∧ q.vertex i = q.vertex (i + 2) then
        weight δ (p.vertex (i + 1)) / weight δ (q.vertex i) else 0 := rfl
  have hzi : (∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) → p.vertex i = q.vertex i := by
    intro hag
    rw [hpi, hqi]; exact congrArg Fin.val (hag _ (by simp))
  have hz2 : (∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) →
      p.vertex (i + 1 + 1) = q.vertex (i + 2) := by
    intro hag
    rw [hp2, hq2]; exact congrArg Fin.val (hag _ (by simp))
  have hpq : (∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) →
      p.vertex (i + 1) = q.vertex (i + 1) → p = q := by
    intro hag h
    apply Subtype.ext
    funext j
    by_cases hj : (j : ℕ) = i + 1
    · have : j = ⟨i + 1, by omega⟩ := Fin.ext hj
      rw [this]
      apply Fin.ext
      rw [← hp1, ← hq1, h]
    · exact hag j hj
  have hpq' : p = q → p.vertex (i + 1) = q.vertex (i + 1) := fun h => by rw [h]
  have hpq'' : p = q → p.vertex i = q.vertex i := fun h => by rw [h]
  have hpq₂ : p = q → p.vertex (i + 1 + 1) = q.vertex (i + 2) := fun h => by rw [h]
  clear hpi hp1 hp2 hqi hq1 hq2
  generalize p.vertex i = zp at *
  generalize p.vertex (i + 1) = ap at *
  generalize p.vertex (i + 1 + 1) = wp at *
  generalize q.vertex i = zq at *
  generalize q.vertex (i + 1) = aq at *
  generalize q.vertex (i + 2) = wq at *
  rw [htl]
  by_cases hag : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
  · obtain rfl : zp = zq := hzi hag
    obtain rfl : wp = wq := hz2 hag
    by_cases hz : zp = wp
    · rw [if_pos (And.intro hag hz), div_eq_mul_inv]
      have hL : weight δ zp * (weight δ zp)⁻¹ = 1 :=
        mul_inv_cancel₀ (hw _ (Nat.pos_of_ne_zero hq0) hqr)
      subst hz
      generalize (weight δ zp)⁻¹ = Li at hL ⊢
      rcases sp1 with ha | ha <;> rcases sq1 with hb | hb
      · -- both walks step up
        have e : p = q := hpq hag (by omega)
        subst ha
        rw [if_pos e, if_pos e, stepValue_succ hA, ← hb, stepValue_succ hA,
          stepValue_of_ne (zp + 1) (by omega)]
        have hc := pow_sub_pow_mul_weight_succ hA hδ zp
        generalize A⁻¹ = B at hc hAB hδ ⊢
        linear_combination (Li * B ^ 2) * hc +
          (B ^ 2 * (B ^ (2 * zp) * B ^ 2 - A ^ (2 * zp) * A ^ 2)) * hL
      · -- `p` steps up, `q` steps down
        have e : p ≠ q := fun h => by have := hpq' h; omega
        subst ha
        rw [if_neg e, if_neg e, stepValue_succ hA, stepValue_of_ne zp (by omega)]
        ring
      · -- `p` steps down, `q` steps up
        have e : p ≠ q := fun h => by have := hpq' h; omega
        subst hb
        rw [if_neg e, if_neg e, stepValue_succ hA, stepValue_of_ne zp (by omega)]
        ring
      · -- both walks step down
        have e : p = q := hpq hag (by omega)
        obtain rfl : aq = ap := by omega
        subst ha
        rw [if_pos e, if_pos e, stepValue_succ hA, stepValue_of_ne (aq + 1) (by omega)]
        have hc := pow_sub_pow_mul_weight_succ hA hδ aq
        generalize A⁻¹ = B at hc hAB hδ ⊢
        linear_combination (-Li * B ^ 2) * hc + (B ^ 2 * (A ^ (2 * aq) - B ^ (2 * aq))) * hL +
          B ^ 2 * B ^ (2 * aq) * (A * B + 1) * hAB
    · rw [if_neg (fun h : (∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) ∧ zp = wp =>
        hz h.2)]
      simp only [mul_zero, zero_mul, add_zero]
      by_cases e : p = q
      · rw [if_pos e, if_pos e]
        rcases sp1 with ha | ha <;> rcases sp2 with hb | hb
        · subst ha
          subst hb
          rw [stepValue_succ hA, stepValue_succ hA]
          ring
        · omega
        · omega
        · rw [stepValue_of_ne _ (by omega), stepValue_of_ne _ (by omega), ← ha]
          generalize A⁻¹ = B at hAB ⊢
          linear_combination B ^ (2 * ap + 2) * (A * B + 1) * hAB
      · rw [if_neg e, if_neg e, mul_zero]
  · have e : p ≠ q := fun h => hag fun j _ => by rw [h]
    rw [if_neg (fun h : (∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) ∧ zq = wq =>
      hag h.1), if_neg e, if_neg e]
    simp

/-! ### The value of the full twist -/

/-- The matrix of the step values at the place `0` is the identity: every walk starts at the
vertex `1` with a step up. -/
theorem stepMatrix_zero (hn : 1 ≤ n) : stepMatrix A r n ℓ 0 = 1 := by
  unfold stepMatrix
  rw [← Matrix.diagonal_one]
  congr 1
  funext p
  have h0 : p.vertex 0 = 1 := by
    rw [p.vertex_eq (by omega)]
    exact p.2.1
  have h1 : p.vertex (0 + 1) = 2 := by
    have hs := p.step (by omega : 0 < n)
    have hne := p.val_ne_zero ⟨0 + 1, by omega⟩
    have h0' : (p.1 ⟨0, by omega⟩ : ℕ) = 1 := p.2.1
    rw [p.vertex_eq (by omega : 0 + 1 < n + 1)]
    omega
  rw [h0, h1]
  simp [stepValue]

/-- The scalar by which the full twist on the first `m` strands acts on the walks that visit the
vertex `v` after `m` steps: `A ^ (v² - 1 - 3m)`, that is `A ^ (a (a + 2) - 3m)` at the height
`a = v - 1`. -/
def twistValue (A : K) (m v : ℕ) : K :=
  A ^ ((v : ℤ) ^ 2 - 1 - 3 * m)

/-- The values of the full twists on `m` and on `m + 1` strands differ by the value of the step
from the place `m` to the place `m + 1`. -/
theorem twistValue_mul_stepValue (hA : A ≠ 0) (m : ℕ) {v v' : ℕ} (h : v + 1 = v' ∨ v' + 1 = v) :
    twistValue A m v * stepValue A v v' = twistValue A (m + 1) v' := by
  unfold twistValue stepValue
  rcases h with h | h
  · subst h
    rw [if_pos rfl, ← zpow_add₀ hA]
    congr 1
    push_cast
    ring
  · subst h
    rw [if_neg (by omega), ← zpow_add₀ hA]
    congr 1
    push_cast
    ring

/-- The value of the full twist does not vanish. -/
theorem twistValue_ne_zero (hA : A ≠ 0) (m v : ℕ) : twistValue A m v ≠ 0 :=
  zpow_ne_zero _ hA

/-! ### Words -/

/-- The loop value of a unit, with the inverse taken in the field. -/
theorem loop_eq (A : Kˣ) : loop A = -(A : K) ^ 2 - (A : K)⁻¹ ^ 2 := by
  unfold loop
  rw [Units.val_inv_eq_inv_val]

/-- The matrix of a positive letter. -/
theorem letterMatrix_true (A : Kˣ) (r n ℓ : ℕ) (i : Fin (n - 1)) :
    letterMatrix A r n ℓ (i, true) =
      (A : K) • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) + (A : K)⁻¹ • tl (loop A) r n ℓ i := by
  unfold letterMatrix
  rw [if_pos rfl, Units.val_inv_eq_inv_val]

/-- The matrix of a negative letter. -/
theorem letterMatrix_false (A : Kˣ) (r n ℓ : ℕ) (i : Fin (n - 1)) :
    letterMatrix A r n ℓ (i, false) =
      (A : K) • tl (loop A) r n ℓ i + (A : K)⁻¹ • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) := by
  unfold letterMatrix
  rw [if_neg (by simp), Units.val_inv_eq_inv_val]

/-- The matrices of a letter and of its inverse are inverse to each other. -/
theorem letterMatrix_mul_letterMatrix_not (A : Kˣ) (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0) (x : Fin (n - 1) × Bool) :
    letterMatrix A r n ℓ x * letterMatrix A r n ℓ (x.1, !x.2) = 1 := by
  obtain ⟨i, b⟩ := x
  have hAB : (A : K) * (A : K)⁻¹ = 1 := mul_inv_cancel₀ A.ne_zero
  have hE : tl (loop A) r n ℓ i * tl (loop A) r n ℓ i = loop A • tl (loop A) r n ℓ i :=
    tl_mul_self hr hw i
  have key : (A : K) * (A : K) + (A : K)⁻¹ * (A : K)⁻¹ + (A : K) * (A : K)⁻¹ * loop A = 0 := by
    rw [hAB, loop_eq]
    ring
  have h1 : ∀ a c : K, (a • tl (loop A) r n ℓ i + c • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K)) *
      (a • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) + c • tl (loop A) r n ℓ i) =
        (a * c) • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) +
          (a * a + c * c + a * c * loop A) • tl (loop A) r n ℓ i := by
    intro a c
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, hE]
    module
  have h2 : ∀ a c : K, (a • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) + c • tl (loop A) r n ℓ i) *
      (a • tl (loop A) r n ℓ i + c • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K)) =
        (a * c) • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) +
          (a * a + c * c + a * c * loop A) • tl (loop A) r n ℓ i := by
    intro a c
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, hE]
    module
  cases b
  · change letterMatrix A r n ℓ (i, false) * letterMatrix A r n ℓ (i, true) = 1
    rw [letterMatrix_true, letterMatrix_false, h1, key, zero_smul, add_zero, hAB, one_smul]
  · change letterMatrix A r n ℓ (i, true) * letterMatrix A r n ℓ (i, false) = 1
    rw [letterMatrix_true, letterMatrix_false, h2, key, zero_smul, add_zero, hAB, one_smul]

/-- The matrix of the inverse word, the letters in reverse order with their flags changed, is a
right inverse of the matrix of the word. -/
theorem wordMatrix_mul_invRev (A : Kˣ) (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0) (w : List (Fin (n - 1) × Bool)) :
    wordMatrix A r n ℓ w * wordMatrix A r n ℓ (FreeGroup.invRev w) = 1 := by
  induction w with
  | nil => rw [FreeGroup.invRev_empty, wordMatrix_nil, mul_one]
  | cons x w ih =>
    have hx : FreeGroup.invRev [x] = [(x.1, !x.2)] := rfl
    rw [FreeGroup.invRev_cons, hx, wordMatrix_cons, wordMatrix_append, wordMatrix_cons,
      wordMatrix_nil, mul_one, mul_assoc, ← mul_assoc (wordMatrix A r n ℓ w), ih, one_mul,
      letterMatrix_mul_letterMatrix_not A hr hw]

/-- The matrix of the inverse word is a left inverse of the matrix of the word. -/
theorem wordMatrix_invRev_mul (A : Kˣ) (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0) (w : List (Fin (n - 1) × Bool)) :
    wordMatrix A r n ℓ (FreeGroup.invRev w) * wordMatrix A r n ℓ w = 1 := by
  have h := wordMatrix_mul_invRev (ℓ := ℓ) A hr hw (FreeGroup.invRev w)
  rwa [FreeGroup.invRev_invRev] at h

/-- The matrix of a word repeated `k` times is the `k`-th power of its matrix. -/
theorem wordMatrix_flatten_replicate (A : Kˣ) (r n ℓ : ℕ) (w : List (Fin (n - 1) × Bool))
    (k : ℕ) :
    wordMatrix A r n ℓ (List.replicate k w).flatten = wordMatrix A r n ℓ w ^ k := by
  induction k with
  | zero => rw [List.replicate_zero, List.flatten_nil, wordMatrix_nil, pow_zero]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, wordMatrix_append, ih, pow_succ']

/-! ### The Jucys–Murphy words and the full twist -/

/-- The Jucys–Murphy word `σ_{k-1} ⋯ σ_1 σ_0 σ_0 σ_1 ⋯ σ_{k-1}`: the strand at the place `k`
runs once around the `k` strands before it. -/
def jmWord (n : ℕ) : (k : ℕ) → k < n → List (Fin (n - 1) × Bool)
  | 0, _ => []
  | k + 1, h => (⟨k, by omega⟩, true) :: (jmWord n k (by omega) ++ [(⟨k, by omega⟩, true)])

/-- The full twist on the first `m` strands as the product of the Jucys–Murphy words: every
strand runs once around the strands before it. -/
def fullTwistWord (n : ℕ) : (m : ℕ) → m ≤ n → List (Fin (n - 1) × Bool)
  | 0, _ => []
  | m + 1, h => fullTwistWord n m (by omega) ++ jmWord n m (by omega)

/-- The matrix of the Jucys–Murphy word at the place `k` is the diagonal matrix of the step
values at the place `k`. -/
theorem wordMatrix_jmWord (A : Kˣ) (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0) (k : ℕ) (hk : k < n) :
    wordMatrix A r n ℓ (jmWord n k hk) = stepMatrix (A : K) r n ℓ k := by
  induction k with
  | zero =>
    rw [jmWord, wordMatrix_nil, stepMatrix_zero (by omega)]
  | succ k ih =>
    rw [jmWord, wordMatrix_cons, wordMatrix_append, ih (by omega), wordMatrix_cons,
      wordMatrix_nil, mul_one, ← mul_assoc, letterMatrix_true]
    exact braid_mul_stepMatrix_mul_braid A.ne_zero (loop_eq A) hr hw ⟨k, by omega⟩

/-- **The full twist is diagonal in the basis of walks.** The matrix of the full twist on the
first `m` strands is the scalar `A ^ (v² - 1 - 3m)` on the walks that visit the vertex `v` after
`m` steps. -/
theorem wordMatrix_fullTwistWord (A : Kˣ) (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0) (m : ℕ) (hm : m ≤ n) :
    wordMatrix A r n ℓ (fullTwistWord n m hm) =
      Matrix.diagonal fun p : Path r n ℓ => twistValue (A : K) m (p.vertex m) := by
  induction m with
  | zero =>
    rw [fullTwistWord, wordMatrix_nil, ← Matrix.diagonal_one]
    congr 1
    funext p
    have h0 : p.vertex 0 = 1 := by
      rw [p.vertex_eq (by omega)]
      exact p.2.1
    rw [h0]
    simp [twistValue]
  | succ m ih =>
    rw [fullTwistWord, wordMatrix_append, ih (by omega), wordMatrix_jmWord A hr hw]
    unfold stepMatrix
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    apply twistValue_mul_stepValue A.ne_zero
    rw [p.vertex_eq (by omega : m < n + 1), p.vertex_eq (by omega : m + 1 < n + 1)]
    exact p.step (by omega)

/-- The matrix of the inverse of the full twist on the first `m` strands is the scalar
`A ^ (-(v² - 1 - 3m))` on the walks that visit the vertex `v` after `m` steps. -/
theorem wordMatrix_invRev_fullTwistWord (A : Kˣ) (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0) (m : ℕ) (hm : m ≤ n) :
    wordMatrix A r n ℓ (FreeGroup.invRev (fullTwistWord n m hm)) =
      Matrix.diagonal fun p : Path r n ℓ => (twistValue (A : K) m (p.vertex m))⁻¹ := by
  have h := wordMatrix_invRev_mul (ℓ := ℓ) A hr hw (fullTwistWord n m hm)
  rw [wordMatrix_fullTwistWord A hr hw] at h
  have hd : (Matrix.diagonal fun p : Path r n ℓ => twistValue (A : K) m (p.vertex m)) *
      (Matrix.diagonal fun p : Path r n ℓ => (twistValue (A : K) m (p.vertex m))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    exact mul_inv_cancel₀ (twistValue_ne_zero A.ne_zero _ _)
  calc wordMatrix A r n ℓ (FreeGroup.invRev (fullTwistWord n m hm))
      = wordMatrix A r n ℓ (FreeGroup.invRev (fullTwistWord n m hm)) *
          ((Matrix.diagonal fun p : Path r n ℓ => twistValue (A : K) m (p.vertex m)) *
            (Matrix.diagonal fun p : Path r n ℓ => (twistValue (A : K) m (p.vertex m))⁻¹)) := by
        rw [hd, mul_one]
    _ = Matrix.diagonal fun p : Path r n ℓ => (twistValue (A : K) m (p.vertex m))⁻¹ := by
        rw [← mul_assoc, h, one_mul]

/-- The matrix of `k` inverse full twists on the first `m` strands. -/
theorem wordMatrix_flatten_replicate_invRev_fullTwistWord (A : Kˣ) (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0) (m : ℕ) (hm : m ≤ n) (k : ℕ) :
    wordMatrix A r n ℓ (List.replicate k (FreeGroup.invRev (fullTwistWord n m hm))).flatten =
      Matrix.diagonal fun p : Path r n ℓ => (twistValue (A : K) m (p.vertex m))⁻¹ ^ k := by
  rw [wordMatrix_flatten_replicate, wordMatrix_invRev_fullTwistWord A hr hw, Matrix.diagonal_pow]
  rfl

/-! ### Four strands -/

/-- After four steps a walk is at one of the vertices `1`, `3`, `5`. -/
theorem vertex_four_eq (hn : 4 ≤ n) (p : Path r n ℓ) :
    p.vertex 4 = 1 ∨ p.vertex 4 = 3 ∨ p.vertex 4 = 5 := by
  have h0 : (p.1 ⟨0, by omega⟩ : ℕ) = 1 := p.2.1
  have s0 : (p.1 ⟨0, by omega⟩ : ℕ) + 1 = p.1 ⟨1, by omega⟩ ∨
      (p.1 ⟨1, by omega⟩ : ℕ) + 1 = p.1 ⟨0, by omega⟩ := p.step (by omega : 0 < n)
  have s1 : (p.1 ⟨1, by omega⟩ : ℕ) + 1 = p.1 ⟨2, by omega⟩ ∨
      (p.1 ⟨2, by omega⟩ : ℕ) + 1 = p.1 ⟨1, by omega⟩ := p.step (by omega : 1 < n)
  have s2 : (p.1 ⟨2, by omega⟩ : ℕ) + 1 = p.1 ⟨3, by omega⟩ ∨
      (p.1 ⟨3, by omega⟩ : ℕ) + 1 = p.1 ⟨2, by omega⟩ := p.step (by omega : 2 < n)
  have s3 : (p.1 ⟨3, by omega⟩ : ℕ) + 1 = p.1 ⟨4, by omega⟩ ∨
      (p.1 ⟨4, by omega⟩ : ℕ) + 1 = p.1 ⟨3, by omega⟩ := p.step (by omega : 3 < n)
  have n4 := p.val_ne_zero ⟨4, by omega⟩
  rw [p.vertex_eq (by omega : 4 < n + 1)]
  omega

/-- The inverse of the value of the full twist of four strands at the vertex `1`. -/
theorem inv_twistValue_four_one (A : K) : (twistValue A 4 1)⁻¹ = A ^ 12 := by
  unfold twistValue
  rw [← _root_.zpow_neg, ← zpow_natCast]
  congr 1

/-- The inverse of the value of the full twist of four strands at the vertex `3`. -/
theorem inv_twistValue_four_three (A : K) : (twistValue A 4 3)⁻¹ = A ^ 4 := by
  unfold twistValue
  rw [← _root_.zpow_neg, ← zpow_natCast]
  congr 1

/-- The inverse of the value of the full twist of four strands at the vertex `5`. -/
theorem inv_twistValue_four_five (A : K) : (twistValue A 4 5)⁻¹ = A⁻¹ ^ 12 := by
  unfold twistValue
  rw [inv_pow, ← zpow_natCast]
  congr 1

/-- **The full twist of four strands.** The matrix of `k` inverse full twists on the first four
strands is `A ^ (12k) (P₀ + Y ^ k P₁ + Y ^ (3k) P₂)` with `Y = A⁻⁸`, where `P₀`, `P₁`, `P₂` are
the diagonal projections to the walks that visit the vertex `1`, `3`, `5` after four steps. -/
theorem wordMatrix_flatten_replicate_invRev_fullTwistWord_four (A : Kˣ) (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0) (hn : 4 ≤ n) (k : ℕ) :
    wordMatrix A r n ℓ (List.replicate k (FreeGroup.invRev (fullTwistWord n 4 hn))).flatten =
      (A : K) ^ (12 * k) •
        ((Matrix.diagonal fun p : Path r n ℓ => if p.vertex 4 = 1 then (1 : K) else 0) +
          ((A : K)⁻¹ ^ 8) ^ k •
            (Matrix.diagonal fun p : Path r n ℓ => if p.vertex 4 = 3 then (1 : K) else 0) +
          ((A : K)⁻¹ ^ 8) ^ (3 * k) •
            Matrix.diagonal fun p : Path r n ℓ => if p.vertex 4 = 5 then (1 : K) else 0) := by
  rw [wordMatrix_flatten_replicate_invRev_fullTwistWord A hr hw]
  have hAB : (A : K) * (A : K)⁻¹ = 1 := mul_inv_cancel₀ A.ne_zero
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rcases vertex_four_eq hn p with h | h | h
    · rw [h, inv_twistValue_four_one, if_pos rfl, if_neg (by norm_num), if_neg (by norm_num)]
      ring
    · rw [h, inv_twistValue_four_three, if_neg (by norm_num), if_pos rfl, if_neg (by norm_num)]
      have e : ((A : K) * (A : K)⁻¹) ^ (8 * k) = 1 := by rw [hAB, one_pow]
      linear_combination (-((A : K) ^ (4 * k))) * e
    · rw [h, inv_twistValue_four_five, if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]
      have e : ((A : K) * (A : K)⁻¹) ^ (12 * k) = 1 := by rw [hAB, one_pow]
      linear_combination (-((A : K)⁻¹ ^ (12 * k))) * e
  · simp [Matrix.diagonal_apply_ne _ hpq]

end JonesRep.Generic
