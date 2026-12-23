import Canon.Lemmas.JonesRep.Joint
import Canon.Lemmas.JonesRep.SuGenerate

/-!
# The last braid matrix of the path model

The induction on the number of strands in the density theorem decomposes the walks of `m + 2`
steps to a vertex `s` by their last step (`JonesRep.pathSuccEquiv`). The braid matrices of the
first `m` generators respect this decomposition; this file describes the matrix of the last
generator `σ_{m+1}`, which mixes the two blocks.

* `JonesRep.Path.Agree`: two walks visit the same vertices except possibly before the last step.
* `JonesRep.braidMatrix_last_ne_zero_iff`: an entry of the last braid matrix at two distinct
  walks `P`, `Q` is nonzero exactly when they agree before the last step and are at the last
  vertex two steps before the end.
* `JonesRep.conj_diagonal_last_apply`, `JonesRep.conj_diagonal_last_eq`: the conjugate of a
  diagonal matrix by the last braid matrix.
* `JonesRep.exists_agree_vertex_eq`, `JonesRep.exists_path_vertex_eq`: existence of walks that
  agree before the last step.
* `JonesRep.card_path_ne_zero_iff`, `JonesRep.card_path_le_one`, `JonesRep.two_le_card_path`,
  `JonesRep.three_le_card_path`: the numbers of walks.
* `JonesRep.braidMatrix_succ_apply`: the other braid matrices are block diagonal.
* `JonesRep.tl_zero_apply`, `JonesRep.apply_eq_zero_of_commute_braidMatrix_zero`: the first
  braid matrix is diagonal, and what commutes with it.
-/

namespace JonesRep

open Matrix

variable {r n m s ℓ : ℕ}

/-! ### The number `A` -/

/-- `A² = -e^{-πi/r}`. -/
theorem kauffmanA_sq (r : ℕ) :
    kauffmanA r ^ 2 = -Complex.exp (((-(Real.pi / r) : ℝ) : ℂ) * Complex.I) := by
  unfold kauffmanA
  rw [mul_pow, Complex.I_sq, ← Complex.exp_nat_mul, neg_one_mul]
  congr 2
  push_cast
  ring

/-- For a real number `x` the number `A x + A⁻¹` does not vanish. -/
theorem kauffmanA_mul_add_inv_ne_zero (hr : 2 ≤ r) (x : ℝ) :
    kauffmanA r * (x : ℂ) + (kauffmanA r)⁻¹ ≠ 0 := by
  intro h
  have hA := kauffmanA_ne_zero r
  have h1 : kauffmanA r ^ 2 * (x : ℂ) + 1 = 0 := by
    have : kauffmanA r * (kauffmanA r * (x : ℂ) + (kauffmanA r)⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_add, mul_inv_cancel₀ hA] at this
    rw [← this]; ring
  rw [kauffmanA_sq] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [neg_mul, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.one_re, Complex.zero_re, Complex.add_im, Complex.neg_im, Complex.mul_im, zero_add,
    Complex.one_im, add_zero, Complex.zero_im, Real.cos_neg, Real.sin_neg] at hre him
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : 0 < Real.sin (Real.pi / r) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
  have hx : x = 0 := by
    rcases mul_eq_zero.1 (by linarith : Real.sin (Real.pi / r) * x = 0) with h | h
    · exact absurd h hpos.ne'
    · exact h
  rw [hx] at hre
  simp at hre

/-- For a real number `x` the number `A⁻¹ x + A` does not vanish. -/
theorem kauffmanA_inv_mul_add_ne_zero (hr : 2 ≤ r) (x : ℝ) :
    (kauffmanA r)⁻¹ * (x : ℂ) + kauffmanA r ≠ 0 := by
  intro h
  apply kauffmanA_mul_add_inv_ne_zero hr x
  have h2 := congrArg star h
  rw [star_add, star_mul', star_inv₀, star_kauffmanA, inv_inv, star_zero] at h2
  rw [← h2]
  simp

/-! ### Vertices of walks -/

/-- Two walks that visit the same vertices are equal. -/
theorem Path.ext_vertex {p q : Path r n ℓ} (h : ∀ j, j < n + 1 → p.vertex j = q.vertex j) :
    p = q := by
  apply Subtype.ext
  funext j
  apply Fin.ext
  have hj := h j j.2
  rwa [p.vertex_eq j.2, q.vertex_eq j.2] at hj

/-- The last vertex of a walk. -/
theorem Path.vertex_last (p : Path r n ℓ) : p.vertex n = ℓ := by
  rw [p.vertex_eq (Nat.lt_succ_self n)]
  exact p.2.2.1

/-- A walk never visits `0`. -/
theorem Path.vertex_ne_zero (p : Path r n ℓ) {j : ℕ} (h : j < n + 1) : p.vertex j ≠ 0 := by
  rw [p.vertex_eq h]
  exact p.val_ne_zero _

/-- A walk stays below `r`. -/
theorem Path.vertex_lt (p : Path r n ℓ) {j : ℕ} (h : j < n + 1) : p.vertex j < r := by
  rw [p.vertex_eq h]
  exact p.val_lt _

/-- Consecutive vertices of a walk differ by one. -/
theorem Path.vertex_step (p : Path r n ℓ) {k : ℕ} (h : k < n) :
    p.vertex k + 1 = p.vertex (k + 1) ∨ p.vertex (k + 1) + 1 = p.vertex k := by
  rw [p.vertex_eq (by omega : k < n + 1), p.vertex_eq (by omega : k + 1 < n + 1)]
  exact p.step h

/-- The weights of the vertices of a walk are positive. -/
theorem Path.weight_vertex_pos (p : Path r n ℓ) {j : ℕ} (h : j < n + 1) :
    0 < weight r (p.vertex j) :=
  weight_pos (p.vertex_ne_zero h) (p.vertex_lt h)

/-! ### The last Temperley–Lieb generator -/

/-- Two walks of `m + 2` steps *agree before the last step* when they visit the same vertices
except possibly after `m + 1` steps. -/
abbrev Path.Agree (P Q : Path r (m + 2) s) : Prop :=
  ∀ j : Fin (m + 2 + 1), (j : ℕ) ≠ m + 1 → P.1 j = Q.1 j

/-- Agreeing before the last step is symmetric. -/
theorem Path.Agree.symm {P Q : Path r (m + 2) s} (h : P.Agree Q) : Q.Agree P :=
  fun j hj => (h j hj).symm

/-- Agreeing before the last step is transitive. -/
theorem Path.Agree.trans {P Q R : Path r (m + 2) s} (h : P.Agree Q) (h' : Q.Agree R) :
    P.Agree R :=
  fun j hj => (h j hj).trans (h' j hj)

/-- Walks that agree before the last step visit the same vertices at all other times. -/
theorem Path.Agree.vertex_eq {P Q : Path r (m + 2) s} (h : P.Agree Q) {j : ℕ} (hj : j ≠ m + 1) :
    P.vertex j = Q.vertex j := by
  unfold Path.vertex
  split
  · rename_i hlt
    rw [h ⟨j, hlt⟩ hj]
  · rfl

/-- Walks that agree before the last step and visit the same vertex before the last step are
equal. -/
theorem Path.Agree.eq {P Q : Path r (m + 2) s} (h : P.Agree Q)
    (h' : P.vertex (m + 1) = Q.vertex (m + 1)) : P = Q := by
  apply Subtype.ext
  funext j
  by_cases hj : (j : ℕ) = m + 1
  · apply Fin.ext
    have e : j = ⟨m + 1, by omega⟩ := Fin.ext hj
    rw [P.vertex_eq (by omega : m + 1 < m + 2 + 1), Q.vertex_eq (by omega : m + 1 < m + 2 + 1)]
      at h'
    rw [e]
    exact h'
  · exact h j hj

/-- The vertex before the last one is a neighbour of the last one. -/
theorem Path.vertex_pred_last (P : Path r (m + 2) s) :
    P.vertex (m + 1) + 1 = s ∨ P.vertex (m + 1) = s + 1 := by
  have h := P.vertex_step (by omega : m + 1 < m + 2)
  have hl : P.vertex (m + 1 + 1) = s := P.vertex_last
  omega

/-- Distinct walks that agree before the last step visit different vertices before the last
step. -/
theorem Path.Agree.vertex_ne {P Q : Path r (m + 2) s} (h : P.Agree Q) (hPQ : P ≠ Q) :
    P.vertex (m + 1) ≠ Q.vertex (m + 1) :=
  fun h' => hPQ (h.eq h')

/-- The entries of the last Temperley–Lieb generator. -/
theorem tl_last_apply (P Q : Path r (m + 2) s) :
    tl r (m + 2) s ⟨m, by omega⟩ P Q =
      if P.Agree Q ∧ Q.vertex m = s then
        Real.sqrt (weight r (P.vertex (m + 1)) * weight r (Q.vertex (m + 1))) / weight r s
      else 0 := by
  have key : tl r (m + 2) s ⟨m, by omega⟩ P Q =
      if (∀ j : Fin (m + 2 + 1), (j : ℕ) ≠ m + 1 → P.1 j = Q.1 j) ∧
          Q.vertex m = Q.vertex (m + 2) then
        Real.sqrt (weight r (P.vertex (m + 1)) * weight r (Q.vertex (m + 1))) /
          weight r (Q.vertex m)
      else 0 := rfl
  rw [key, Q.vertex_last]
  by_cases h : P.Agree Q ∧ Q.vertex m = s
  · rw [if_pos h, if_pos h, h.2]
  · rw [if_neg h, if_neg h]

/-- The entry of the last Temperley–Lieb generator at two walks is nonzero exactly when they
agree before the last step and are at the last vertex two steps before the end. -/
theorem tl_last_ne_zero_iff (P Q : Path r (m + 2) s) :
    tl r (m + 2) s ⟨m, by omega⟩ P Q ≠ 0 ↔ P.Agree Q ∧ Q.vertex m = s := by
  rw [tl_last_apply]
  constructor
  · intro h
    by_contra hh
    rw [if_neg hh] at h
    exact h rfl
  · intro h
    rw [if_pos h]
    have h1 := P.weight_vertex_pos (by omega : m + 1 < m + 2 + 1)
    have h2 := Q.weight_vertex_pos (by omega : m + 1 < m + 2 + 1)
    have h3 : 0 < weight r s := by
      have := Q.weight_vertex_pos (by omega : m + 2 < m + 2 + 1)
      rwa [Q.vertex_last] at this
    positivity

/-- The entries of a braid matrix. -/
theorem braidMatrix_apply (i : Fin (n - 1)) (p q : Path r n ℓ) :
    braidMatrix r n ℓ i p q =
      kauffmanA r * (tl r n ℓ i p q : ℂ) + (kauffmanA r)⁻¹ * (if p = q then 1 else 0) := by
  unfold braidMatrix
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]

/-- The entries of the adjoint of a braid matrix. -/
theorem star_braidMatrix_apply (i : Fin (n - 1)) (p q : Path r n ℓ) :
    star (braidMatrix r n ℓ i) p q =
      (kauffmanA r)⁻¹ * (tl r n ℓ i p q : ℂ) + kauffmanA r * (if p = q then 1 else 0) := by
  rw [star_braidMatrix]
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]

/-- The diagonal entries of a braid matrix do not vanish. -/
theorem braidMatrix_apply_self_ne_zero (hr : 2 ≤ r) (i : Fin (n - 1)) (p : Path r n ℓ) :
    braidMatrix r n ℓ i p p ≠ 0 := by
  rw [braidMatrix_apply, if_pos rfl, mul_one]
  exact kauffmanA_mul_add_inv_ne_zero hr _

/-- The diagonal entries of the adjoint of a braid matrix do not vanish. -/
theorem star_braidMatrix_apply_self_ne_zero (hr : 2 ≤ r) (i : Fin (n - 1)) (p : Path r n ℓ) :
    star (braidMatrix r n ℓ i) p p ≠ 0 := by
  rw [star_braidMatrix_apply, if_pos rfl, mul_one]
  exact kauffmanA_inv_mul_add_ne_zero hr _

/-- An entry of the last braid matrix off the diagonal is nonzero exactly when the two walks
agree before the last step and are at the last vertex two steps before the end. -/
theorem braidMatrix_last_ne_zero_iff {P Q : Path r (m + 2) s} (hPQ : P ≠ Q) :
    braidMatrix r (m + 2) s ⟨m, by omega⟩ P Q ≠ 0 ↔ P.Agree Q ∧ Q.vertex m = s := by
  rw [braidMatrix_apply, if_neg hPQ, mul_zero, add_zero, ← tl_last_ne_zero_iff]
  simp [kauffmanA_ne_zero]

/-- An entry of the adjoint of the last braid matrix off the diagonal is nonzero exactly when
the two walks agree before the last step and are at the last vertex two steps before the
end. -/
theorem star_braidMatrix_last_ne_zero_iff {P Q : Path r (m + 2) s} (hPQ : P ≠ Q) :
    star (braidMatrix r (m + 2) s ⟨m, by omega⟩) P Q ≠ 0 ↔ P.Agree Q ∧ Q.vertex m = s := by
  rw [star_braidMatrix_apply, if_neg hPQ, mul_zero, add_zero, ← tl_last_ne_zero_iff]
  simp [kauffmanA_ne_zero]

/-- Conjugating a diagonal matrix by the last braid matrix: an entry off the diagonal is a sum
of two terms. -/
theorem conj_diagonal_last_apply {P Q : Path r (m + 2) s} (hPQ : P ≠ Q)
    (b : Path r (m + 2) s → ℂ) :
    (braidMatrix r (m + 2) s ⟨m, by omega⟩ * diagonal b *
        star (braidMatrix r (m + 2) s ⟨m, by omega⟩)) P Q =
      braidMatrix r (m + 2) s ⟨m, by omega⟩ P P * b P *
          star (braidMatrix r (m + 2) s ⟨m, by omega⟩) P Q +
        braidMatrix r (m + 2) s ⟨m, by omega⟩ P Q * b Q *
          star (braidMatrix r (m + 2) s ⟨m, by omega⟩) Q Q := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  rw [← Finset.sum_subset (Finset.subset_univ {P, Q}), Finset.sum_pair hPQ]
  intro z _ hz
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  by_contra hne
  have h1 : braidMatrix r (m + 2) s ⟨m, by omega⟩ P z ≠ 0 := fun h => hne (by rw [h]; ring)
  have h2 : star (braidMatrix r (m + 2) s ⟨m, by omega⟩) z Q ≠ 0 := fun h => hne (by rw [h]; ring)
  obtain ⟨a1, -⟩ := (braidMatrix_last_ne_zero_iff (Ne.symm hz.1)).1 h1
  obtain ⟨a2, -⟩ := (star_braidMatrix_last_ne_zero_iff hz.2).1 h2
  have v1 := a1.vertex_ne (Ne.symm hz.1)
  have v2 := a2.vertex_ne hz.2
  have v3 := (a1.trans a2).vertex_ne hPQ
  have := P.vertex_pred_last
  have := Q.vertex_pred_last
  have := z.vertex_pred_last
  omega

/-- A diagonal matrix that takes the same value at any two distinct walks between which the last
braid matrix has a nonzero entry is fixed by the conjugation with the last braid matrix. -/
theorem conj_diagonal_last_eq (b : Path r (m + 2) s → ℂ)
    (hb : ∀ P Q : Path r (m + 2) s, P.Agree Q → Q.vertex m = s → b P = b Q) :
    braidMatrix r (m + 2) s ⟨m, by omega⟩ * diagonal b *
        star (braidMatrix r (m + 2) s ⟨m, by omega⟩) = diagonal b := by
  have hcomm : braidMatrix r (m + 2) s ⟨m, by omega⟩ * diagonal b =
      diagonal b * braidMatrix r (m + 2) s ⟨m, by omega⟩ := by
    ext P Q
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hPQ : P = Q
    · subst hPQ
      ring
    · by_cases h0 : braidMatrix r (m + 2) s ⟨m, by omega⟩ P Q = 0
      · rw [h0]; ring
      · obtain ⟨a, hv⟩ := (braidMatrix_last_ne_zero_iff hPQ).1 h0
        rw [hb P Q a hv]
        ring
  rw [hcomm, Matrix.mul_assoc, braidMatrix_mul_star, Matrix.mul_one]

/-! ### Partners -/

/-- A walk that is at its last vertex two steps before the end can be changed at the vertex
before the last one. -/
theorem exists_agree_vertex_eq (P : Path r (m + 2) s) (hP : P.vertex m = s) {x : ℕ} (hx0 : x ≠ 0)
    (hxr : x < r) (hx : x + 1 = s ∨ x = s + 1) :
    ∃ Q : Path r (m + 2) s, P.Agree Q ∧ Q.vertex (m + 1) = x := by
  have hm1 : m + 1 < m + 2 + 1 := by omega
  set Q : Fin (m + 2 + 1) → Fin r := Function.update P.1 ⟨m + 1, hm1⟩ ⟨x, hxr⟩ with hQ
  have hQv : ∀ j : Fin (m + 2 + 1),
      ((Q j : Fin r) : ℕ) = if (j : ℕ) = m + 1 then x else (P.1 j : ℕ) := by
    intro j
    rw [hQ, update_apply_val]
    split <;> rfl
  have hPm : (P.1 ⟨m, by omega⟩ : ℕ) = s := by
    rw [← P.vertex_eq]
    exact hP
  have hPl : (P.1 (Fin.last (m + 2)) : ℕ) = s := P.2.2.1
  have hpath : IsPath r (m + 2) s Q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hQv, if_neg (by simp)]
      exact P.2.1
    · rw [hQv, if_neg (by simp)]
      exact hPl
    · intro j
      rw [hQv]
      split
      · exact hx0
      · exact P.val_ne_zero j
    · intro j
      rw [hQv, hQv]
      have hstep := P.2.2.2.2 j
      by_cases h1 : (j : ℕ) = m + 1
      · have e : j.succ = Fin.last (m + 2) := Fin.ext (by simp [h1])
        rw [if_pos (by simpa using h1), if_neg (by simp [h1]), e, hPl]
        omega
      · by_cases h2 : (j : ℕ) = m
        · have e : j.castSucc = ⟨m, by omega⟩ := Fin.ext (by simp [h2])
          rw [if_neg (by simp [h2]), if_pos (by simp [h2]), e, hPm]
          omega
        · rw [if_neg (by simpa using h1), if_neg (by simp; omega)]
          exact hstep
  obtain ⟨Q', hQ'⟩ : ∃ Q' : Path r (m + 2) s, Q'.1 = Q := ⟨⟨Q, hpath⟩, rfl⟩
  refine ⟨Q', fun j hj => ?_, ?_⟩
  · rw [hQ', hQ, update_apply_val, if_neg hj]
  · rw [Q'.vertex_eq hm1, hQ', hQv, if_pos rfl]

/-- A walk to `s` extends by two steps, down and up, to a walk to `s`. -/
theorem exists_path_vertex_eq (w : Path r m s) (hs : 1 < s) :
    ∃ P : Path r (m + 2) s, P.vertex m = s ∧ P.vertex (m + 1) + 1 = s := by
  have hsr : s < r := by
    have := w.vertex_lt (Nat.lt_succ_self m)
    rwa [w.vertex_last] at this
  have hs1 : s - 1 < r := by omega
  have h1 : IsPath r (m + 1) (s - 1) (Fin.snoc (α := fun _ => Fin r) w.1 ⟨s - 1, hs1⟩) :=
    isPath_snoc w.2 ⟨s - 1, hs1⟩ (by simp; omega) (Or.inr (by simp; omega))
  have h2 : IsPath r (m + 2) s (Fin.snoc (α := fun _ => Fin r)
      (Fin.snoc (α := fun _ => Fin r) w.1 ⟨s - 1, hs1⟩) ⟨s, hsr⟩) :=
    isPath_snoc h1 ⟨s, hsr⟩ (by simp; omega) (Or.inl (by simp; omega))
  refine ⟨⟨_, h2⟩, ?_, ?_⟩
  · rw [vertex_snoc (⟨_, h1⟩ : Path r (m + 1) (s - 1)) ⟨s, hsr⟩ h2 (by omega : m < m + 1 + 1),
      vertex_snoc w ⟨s - 1, hs1⟩ h1 (by omega : m < m + 1), w.vertex_last]
  · rw [vertex_snoc (⟨_, h1⟩ : Path r (m + 1) (s - 1)) ⟨s, hsr⟩ h2
      (by omega : m + 1 < m + 1 + 1), vertex_snoc_last w ⟨s - 1, hs1⟩ h1]
    simp only
    omega

/-! ### The decomposition of the walks by their last step -/

/-- The walks in the first block of the decomposition by the last step come from below. -/
theorem vertex_pathSuccEquiv_symm_inl (h0 : 0 < s) (hr : s < r) (q : Path r n (s - 1)) :
    ((pathSuccEquiv r n s h0 hr).symm (Sum.inl q)).vertex n = s - 1 := by
  show Path.vertex (r := r) (n := n + 1) (ℓ := s) ⟨Fin.snoc (α := fun _ => Fin r) q.1 ⟨s, hr⟩, _⟩ n
    = s - 1
  rw [vertex_snoc q ⟨s, hr⟩ _ (Nat.lt_succ_self n), q.vertex_last]

/-- The walks in the second block of the decomposition by the last step come from above. -/
theorem vertex_pathSuccEquiv_symm_inr (h0 : 0 < s) (hr : s < r) (q : Path r n (s + 1)) :
    ((pathSuccEquiv r n s h0 hr).symm (Sum.inr q)).vertex n = s + 1 := by
  show Path.vertex (r := r) (n := n + 1) (ℓ := s) ⟨Fin.snoc (α := fun _ => Fin r) q.1 ⟨s, hr⟩, _⟩ n
    = s + 1
  rw [vertex_snoc q ⟨s, hr⟩ _ (Nat.lt_succ_self n), q.vertex_last]

section Blocks

variable {N X Y : Type*} [DecidableEq N] [DecidableEq X] [DecidableEq Y] (e : N ≃ X ⊕ Y)

omit [DecidableEq Y] in
/-- A root vector in the first block of a block decomposition is a root vector. -/
theorem submatrix_fromBlocks_suA_inl (a b : X) :
    (fromBlocks (suA a b) 0 0 (0 : Matrix Y Y ℂ)).submatrix e e =
      suA (e.symm (Sum.inl a)) (e.symm (Sum.inl b)) := by
  ext P Q
  obtain ⟨x, rfl⟩ := e.symm.surjective P
  obtain ⟨y, rfl⟩ := e.symm.surjective Q
  rcases x with x | x <;> rcases y with y | y <;> simp [suA, single_apply]

omit [DecidableEq Y] in
/-- A root vector in the first block of a block decomposition is a root vector. -/
theorem submatrix_fromBlocks_suS_inl (a b : X) :
    (fromBlocks (suS a b) 0 0 (0 : Matrix Y Y ℂ)).submatrix e e =
      suS (e.symm (Sum.inl a)) (e.symm (Sum.inl b)) := by
  ext P Q
  obtain ⟨x, rfl⟩ := e.symm.surjective P
  obtain ⟨y, rfl⟩ := e.symm.surjective Q
  rcases x with x | x <;> rcases y with y | y <;> simp [suS, single_apply, mul_add]

omit [DecidableEq Y] in
/-- A diagonal root vector in the first block of a block decomposition is one. -/
theorem submatrix_fromBlocks_suD_inl (a b : X) :
    (fromBlocks (suD a b) 0 0 (0 : Matrix Y Y ℂ)).submatrix e e =
      suD (e.symm (Sum.inl a)) (e.symm (Sum.inl b)) := by
  ext P Q
  obtain ⟨x, rfl⟩ := e.symm.surjective P
  obtain ⟨y, rfl⟩ := e.symm.surjective Q
  rcases x with x | x <;> rcases y with y | y <;> simp [suD, single_apply]

omit [DecidableEq X] in
/-- A root vector in the second block of a block decomposition is a root vector. -/
theorem submatrix_fromBlocks_suA_inr (a b : Y) :
    (fromBlocks (0 : Matrix X X ℂ) 0 0 (suA a b)).submatrix e e =
      suA (e.symm (Sum.inr a)) (e.symm (Sum.inr b)) := by
  ext P Q
  obtain ⟨x, rfl⟩ := e.symm.surjective P
  obtain ⟨y, rfl⟩ := e.symm.surjective Q
  rcases x with x | x <;> rcases y with y | y <;> simp [suA, single_apply]

omit [DecidableEq X] in
/-- A root vector in the second block of a block decomposition is a root vector. -/
theorem submatrix_fromBlocks_suS_inr (a b : Y) :
    (fromBlocks (0 : Matrix X X ℂ) 0 0 (suS a b)).submatrix e e =
      suS (e.symm (Sum.inr a)) (e.symm (Sum.inr b)) := by
  ext P Q
  obtain ⟨x, rfl⟩ := e.symm.surjective P
  obtain ⟨y, rfl⟩ := e.symm.surjective Q
  rcases x with x | x <;> rcases y with y | y <;> simp [suS, single_apply, mul_add]

omit [DecidableEq X] in
/-- A diagonal root vector in the second block of a block decomposition is one. -/
theorem submatrix_fromBlocks_suD_inr (a b : Y) :
    (fromBlocks (0 : Matrix X X ℂ) 0 0 (suD a b)).submatrix e e =
      suD (e.symm (Sum.inr a)) (e.symm (Sum.inr b)) := by
  ext P Q
  obtain ⟨x, rfl⟩ := e.symm.surjective P
  obtain ⟨y, rfl⟩ := e.symm.surjective Q
  rcases x with x | x <;> rcases y with y | y <;> simp [suD, single_apply]

end Blocks

/-! ### Counting walks -/

/-- There is a walk of `n` steps to `ℓ` exactly when `1 ≤ ℓ < r`, `ℓ ≤ n + 1` and `ℓ` has the
parity of `n + 1`. -/
theorem card_path_ne_zero_iff (hr : 3 ≤ r) (n ℓ : ℕ) :
    Fintype.card (Path r n ℓ) ≠ 0 ↔ 1 ≤ ℓ ∧ ℓ < r ∧ ℓ ≤ n + 1 ∧ (n + ℓ) % 2 = 1 := by
  induction n generalizing ℓ with
  | zero =>
    rw [card_path_zero]
    split <;> omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · subst h0
      rw [card_path_end_zero]
      omega
    · rcases Nat.lt_or_ge ℓ r with hlt | hge
      · rw [card_path_succ r n ℓ h0 hlt, ne_eq, Nat.add_eq_zero_iff, not_and_or, ← ne_eq, ← ne_eq,
          ih, ih]
        omega
      · rw [card_path_of_le _ hge]
        omega

/-- There is at most one walk of `n` steps to a vertex `ℓ ≥ n`. -/
theorem card_path_le_one (hr : 3 ≤ r) {n ℓ : ℕ} (h : n ≤ ℓ) : Fintype.card (Path r n ℓ) ≤ 1 := by
  induction n generalizing ℓ with
  | zero =>
    rw [card_path_zero]
    split <;> omega
  | succ n ih =>
    rcases Nat.lt_or_ge ℓ r with hlt | hge
    · rw [card_path_succ r n ℓ (by omega) hlt]
      have h1 := ih (ℓ := ℓ - 1) (by omega)
      have h2 : Fintype.card (Path r n (ℓ + 1)) = 0 := by
        by_contra hne
        have := (card_path_ne_zero_iff hr n (ℓ + 1)).1 hne
        omega
      omega
    · rw [card_path_of_le _ hge]
      omega

/-- For `r ≥ 5` and `n ≥ 3` there are at least two walks of `n` steps to every vertex
`ℓ ≤ n - 1` of the right parity. -/
theorem two_le_card_path (hr : 5 ≤ r) {n ℓ : ℕ} (hn : 3 ≤ n) (h1 : 1 ≤ ℓ) (hlt : ℓ < r)
    (hle : ℓ + 1 ≤ n) (hpar : (n + ℓ) % 2 = 1) : 2 ≤ Fintype.card (Path r n ℓ) := by
  induction n, hn using Nat.le_induction generalizing ℓ with
  | base =>
    have hℓ : ℓ = 2 := by omega
    subst hℓ
    have e : Fintype.card (Path r 3 2) =
        Fintype.card (Path r 2 1) + Fintype.card (Path r 2 3) :=
      card_path_succ r 2 2 (by omega) hlt
    have a1 := (card_path_ne_zero_iff (by omega : 3 ≤ r) 2 1).2 (by omega)
    have a2 := (card_path_ne_zero_iff (by omega : 3 ≤ r) 2 3).2 (by omega)
    omega
  | succ n hn ih =>
    rw [card_path_succ r n ℓ (by omega) hlt]
    rcases Nat.lt_or_ge ℓ 2 with h2 | h2
    · have hℓ : ℓ = 1 := by omega
      subst hℓ
      have := ih (ℓ := 2) (by omega) (by omega) (by omega) (by omega)
      show 2 ≤ Fintype.card (Path r n 0) + Fintype.card (Path r n 2)
      omega
    · rcases Nat.lt_or_ge (ℓ + 1) r with h3 | h3
      · have a1 := (card_path_ne_zero_iff (by omega : 3 ≤ r) n (ℓ - 1)).2 (by omega)
        have a2 := (card_path_ne_zero_iff (by omega : 3 ≤ r) n (ℓ + 1)).2 (by omega)
        omega
      · have := ih (ℓ := ℓ - 1) (by omega) (by omega) (by omega) (by omega)
        omega

/-- For `r ≥ 5` and `n ≥ 4` there are at least three walks of `n` steps to every vertex
`ℓ ≤ n - 1` of the right parity, except for `n = 4`, `ℓ = 1`. -/
theorem three_le_card_path (hr : 5 ≤ r) {n ℓ : ℕ} (hn : 4 ≤ n) (h1 : 1 ≤ ℓ) (hlt : ℓ < r)
    (hle : ℓ + 1 ≤ n) (hpar : (n + ℓ) % 2 = 1) (hne : ¬(n = 4 ∧ ℓ = 1)) :
    3 ≤ Fintype.card (Path r n ℓ) := by
  induction n, hn using Nat.le_induction generalizing ℓ with
  | base =>
    have hℓ : ℓ = 3 := by omega
    subst hℓ
    have e : Fintype.card (Path r 4 3) =
        Fintype.card (Path r 3 2) + Fintype.card (Path r 3 4) :=
      card_path_succ r 3 3 (by omega) hlt
    have a1 := two_le_card_path hr (n := 3) (ℓ := 2) le_rfl (by omega) (by omega) (by omega)
      (by omega)
    have a2 := (card_path_ne_zero_iff (by omega : 3 ≤ r) 3 4).2 (by omega)
    omega
  | succ n hn ih =>
    rw [card_path_succ r n ℓ (by omega) hlt]
    rcases Nat.lt_or_ge ℓ 2 with h2 | h2
    · have hℓ : ℓ = 1 := by omega
      subst hℓ
      have := ih (ℓ := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      show 3 ≤ Fintype.card (Path r n 0) + Fintype.card (Path r n 2)
      omega
    · rcases Nat.lt_or_ge (ℓ + 1) r with h3 | h3
      · have a1 := two_le_card_path hr (n := n) (ℓ := ℓ - 1) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        have a2 := (card_path_ne_zero_iff (by omega : 3 ≤ r) n (ℓ + 1)).2 (by omega)
        omega
      · have := ih (ℓ := ℓ - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        omega

/-! ### The braid matrices that do not involve the last step -/

/-- In the decomposition of the walks by their last step, a braid matrix that does not involve
the last step is block diagonal, with the same braid matrix one level down in the blocks. -/
theorem braidMatrix_succ_apply (hs0 : 0 < s) (hsr : s < r) (i : Fin (n - 1))
    (a b : Path r n (s - 1) ⊕ Path r n (s + 1)) :
    braidMatrix r (n + 1) s ⟨i, by omega⟩ ((pathSuccEquiv r n s hs0 hsr).symm a)
        ((pathSuccEquiv r n s hs0 hsr).symm b) =
      fromBlocks (braidMatrix r n (s - 1) i) 0 0 (braidMatrix r n (s + 1) i) a b := by
  rw [braidMatrix_apply, tl_succ_apply hs0 hsr i a b]
  rcases a with q | q <;> rcases b with q' | q' <;> simp [braidMatrix_apply]

/-! ### The first braid matrix -/

/-- The first Temperley–Lieb generator is diagonal in the basis of walks: its entry at a walk
is `λ_2 / λ_1` if the walk is back at `1` after two steps, and zero otherwise. -/
theorem tl_zero_apply (hn : 2 ≤ n) (p q : Path r n ℓ) :
    tl r n ℓ ⟨0, by omega⟩ p q =
      if p = q ∧ q.vertex 2 = 1 then weight r 2 / weight r 1 else 0 := by
  have key : tl r n ℓ ⟨0, by omega⟩ p q =
      if (∀ j : Fin (n + 1), (j : ℕ) ≠ 1 → p.1 j = q.1 j) ∧ q.vertex 0 = q.vertex 2 then
        Real.sqrt (weight r (p.vertex 1) * weight r (q.vertex 1)) / weight r (q.vertex 0)
      else 0 := rfl
  have hv0 : ∀ w : Path r n ℓ, w.vertex 0 = 1 := fun w => by
    rw [w.vertex_eq (by omega)]
    exact w.2.1
  have hv1 : ∀ w : Path r n ℓ, w.vertex 1 = 2 := fun w => by
    have h1 : w.vertex 0 + 1 = w.vertex 1 ∨ w.vertex 1 + 1 = w.vertex 0 :=
      w.vertex_step (by omega : 0 < n)
    have h2 := w.vertex_ne_zero (by omega : 1 < n + 1)
    have := hv0 w
    omega
  rw [key]
  by_cases hpq : p = q
  · subst hpq
    by_cases h2 : p.vertex 2 = 1
    · rw [if_pos ⟨fun _ _ => rfl, by rw [hv0, h2]⟩, if_pos ⟨rfl, h2⟩, hv0, hv1,
        Real.sqrt_mul_self]
      have := p.weight_vertex_pos (by omega : 1 < n + 1)
      rw [hv1] at this
      exact this.le
    · rw [if_neg (fun h => h2 (by rw [← h.2, hv0])), if_neg (fun h => h2 h.2)]
  · rw [if_neg, if_neg (fun h => hpq h.1)]
    rintro ⟨hag, -⟩
    apply hpq
    apply Subtype.ext
    funext j
    by_cases hj : (j : ℕ) = 1
    · apply Fin.ext
      have e : j = ⟨1, by omega⟩ := Fin.ext hj
      rw [e, ← p.vertex_eq (by omega : 1 < n + 1), ← q.vertex_eq (by omega : 1 < n + 1), hv1, hv1]
    · exact hag j hj

/-- The first braid matrix is diagonal in the basis of walks. -/
theorem braidMatrix_zero_apply_of_ne (hn : 2 ≤ n) {p q : Path r n ℓ} (h : p ≠ q) :
    braidMatrix r n ℓ ⟨0, by omega⟩ p q = 0 := by
  rw [braidMatrix_apply, tl_zero_apply hn, if_neg (fun hh => h hh.1), if_neg h]
  simp

/-- The diagonal entries of the first braid matrix at a walk that is back at `1` after two steps
and at a walk that is not are different. -/
theorem braidMatrix_zero_apply_self_ne (hr : 3 ≤ r) (hn : 2 ≤ n) {p q : Path r n ℓ}
    (hp : p.vertex 2 = 1) (hq : q.vertex 2 ≠ 1) :
    braidMatrix r n ℓ ⟨0, by omega⟩ p p ≠ braidMatrix r n ℓ ⟨0, by omega⟩ q q := by
  have e1 : braidMatrix r n ℓ ⟨0, by omega⟩ p p =
      kauffmanA r * ((weight r 2 / weight r 1 : ℝ) : ℂ) + (kauffmanA r)⁻¹ := by
    rw [braidMatrix_apply, tl_zero_apply hn, if_pos ⟨rfl, hp⟩, if_pos rfl, mul_one]
  have e2 : braidMatrix r n ℓ ⟨0, by omega⟩ q q = (kauffmanA r)⁻¹ := by
    rw [braidMatrix_apply, tl_zero_apply hn, if_neg (fun hh => hq hh.2), if_pos rfl, mul_one]
    simp
  rw [e1, e2]
  have h1 : 0 < weight r 1 := weight_pos (by omega) (by omega)
  have h2 : 0 < weight r 2 := weight_pos (by omega) (by omega)
  have h3 : (weight r 2 / weight r 1 : ℝ) ≠ 0 := (div_pos h2 h1).ne'
  intro h
  have h4 : kauffmanA r * ((weight r 2 / weight r 1 : ℝ) : ℂ) = 0 := by
    simpa using h
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact kauffmanA_ne_zero r h5
  · exact h3 (by exact_mod_cast h5)

/-- A matrix that commutes with the first braid matrix has no entries between a walk that is
back at `1` after two steps and a walk that is not. -/
theorem apply_eq_zero_of_commute_braidMatrix_zero (hr : 3 ≤ r) (hn : 2 ≤ n)
    {M : Matrix (Path r n ℓ) (Path r n ℓ) ℂ}
    (hM : M * braidMatrix r n ℓ ⟨0, by omega⟩ = braidMatrix r n ℓ ⟨0, by omega⟩ * M)
    {p q : Path r n ℓ} (hp : p.vertex 2 = 1) (hq : q.vertex 2 ≠ 1) : M p q = 0 ∧ M q p = 0 := by
  have hdiag : braidMatrix r n ℓ ⟨0, by omega⟩ =
      diagonal fun w => braidMatrix r n ℓ ⟨0, by omega⟩ w w := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hab, braidMatrix_zero_apply_of_ne hn hab]
  have hne := braidMatrix_zero_apply_self_ne hr hn hp hq
  rw [hdiag] at hM
  constructor
  · have h1 := congrFun (congrFun hM p) q
    rw [mul_diagonal, diagonal_mul] at h1
    have h2 : M p q * (braidMatrix r n ℓ ⟨0, by omega⟩ q q -
        braidMatrix r n ℓ ⟨0, by omega⟩ p p) = 0 := by
      rw [mul_sub, h1]; ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · exact absurd (sub_eq_zero.1 h3).symm hne
  · have h1 := congrFun (congrFun hM q) p
    rw [mul_diagonal, diagonal_mul] at h1
    have h2 : M q p * (braidMatrix r n ℓ ⟨0, by omega⟩ p p -
        braidMatrix r n ℓ ⟨0, by omega⟩ q q) = 0 := by
      rw [mul_sub, h1]; ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · exact absurd (sub_eq_zero.1 h3) hne

end JonesRep
