import Canon.Lemmas.LawrenceKrammer.Relations
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Positivity of the Lawrence–Krammer matrices at `t = 0`

At `t = 0` the Lawrence–Krammer matrices are not entrywise non-negative in Bigelow's basis, but
they become so in the coordinates

`lam n a b u = u (a, b) + (1 - q) * ∑_{b < m < n} u (a, m)`

(these are, up to powers of `q`, the coordinates in Krammer's basis). This file proves the six
identities that express `lam n a b (σ_i u)` as a combination of the `lam n x u`, first on the
free module on `ℕ × ℕ` and then for the matrices `genMatrix q 0 n i` acting on coordinate
vectors.

Over an ordered field with `0 < q < 1` the coefficients are non-negative, which gives a calculus
for the rows `(a, b)` that vanish: `RowZero q N a b` says that `lam n a b` vanishes on all
columns of the matrix `N`. This is what the divisibility criterion for positive braids needs.
-/

namespace LawrenceKrammer

open Finsupp

open scoped Matrix

section Ring

variable {R : Type*} [CommRing R] (q : R)

/-- The linear form `u ↦ u (a, b) + (1 - q) * ∑_{b < m < n} u (a, m)` on the free module on
`ℕ × ℕ`. -/
noncomputable def lam (n a b : ℕ) : (ℕ × ℕ →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun p : ℕ × ℕ =>
    if p.1 = a then (if p.2 = b then 1 else if b < p.2 ∧ p.2 < n then 1 - q else 0) else 0

/-- The value of `lam n a b` on a basis vector. -/
theorem lam_single (n a b c d : ℕ) :
    lam q n a b (single (c, d) 1) =
      if c = a then (if d = b then 1 else if b < d ∧ d < n then 1 - q else 0) else 0 := by
  simp [lam, linearCombination_single]

/-- Row `(i, i + 1)`: the form vanishes after the generator `i`. -/
theorem lam_act_self {n i c d : ℕ} (hcd : c < d) (hd : d < n) :
    lam q n i (i + 1) (act q 0 i (single (c, d) 1)) = 0 := by
  have hc : c < i ∨ c = i ∨ c = i + 1 ∨ i + 1 < c := by omega
  have hd' : d < i ∨ d = i ∨ d = i + 1 ∨ i + 1 < d := by omega
  rcases hc with hc | rfl | rfl | hc <;> rcases hd' with hd' | rfl | rfl | hd' <;>
    first
    | (exfalso; omega)
    | (simp (disch := omega) only [map_add, map_smul, act_fix, act_two, act_three,
        act_four, act_five, act_six, lam_single, smul_eq_mul, mul_zero, zero_mul, neg_zero,
        zero_smul, sub_zero, map_zero] <;>
       first
       | ring1
       | (split_ifs <;> first | ring1 | (exfalso; omega)))

/-- Row `(i, k)` with `i + 1 < k`. -/
theorem lam_act_left {n i k c d : ℕ} (hk : i + 1 < k) (hcd : c < d) (hd : d < n) :
    lam q n i k (act q 0 i (single (c, d) 1)) = q * lam q n (i + 1) k (single (c, d) 1) := by
  have hc : c < i ∨ c = i ∨ c = i + 1 ∨ i + 1 < c := by omega
  have hd' : d < i ∨ d = i ∨ d = i + 1 ∨ i + 1 < d := by omega
  rcases hc with hc | rfl | rfl | hc <;> rcases hd' with hd' | rfl | rfl | hd' <;>
    first
    | (exfalso; omega)
    | (simp (disch := omega) only [map_add, map_smul, act_fix, act_two, act_three,
        act_four, act_five, act_six, lam_single, smul_eq_mul, mul_zero, zero_mul, neg_zero,
        zero_smul, sub_zero, map_zero]
       first
       | ring1
       | (split_ifs <;> first | ring1 | (exfalso; omega)))

/-- Row `(i + 1, k)` with `i + 1 < k`. -/
theorem lam_act_left_succ {n i k c d : ℕ} (hk : i + 1 < k) (hcd : c < d) (hd : d < n) :
    lam q n (i + 1) k (act q 0 i (single (c, d) 1)) =
      (1 - q) * lam q n (i + 1) k (single (c, d) 1) + lam q n i k (single (c, d) 1) := by
  have hc : c < i ∨ c = i ∨ c = i + 1 ∨ i + 1 < c := by omega
  have hd' : d < i ∨ d = i ∨ d = i + 1 ∨ i + 1 < d := by omega
  rcases hc with hc | rfl | rfl | hc <;> rcases hd' with hd' | rfl | rfl | hd' <;>
    first
    | (exfalso; omega)
    | (simp (disch := omega) only [map_add, map_smul, act_fix, act_two, act_three,
        act_four, act_five, act_six, lam_single, smul_eq_mul, mul_zero, zero_mul, neg_zero,
        zero_smul, sub_zero, map_zero]
       first
       | ring1
       | (split_ifs <;> first | ring1 | (exfalso; omega)))

/-- Row `(j, i)` with `j < i`. -/
theorem lam_act_right {n i j c d : ℕ} (hj : j < i) (hi : i + 1 < n) (hcd : c < d) (hd : d < n) :
    lam q n j i (act q 0 i (single (c, d) 1)) =
      q * lam q n j (i + 1) (single (c, d) 1) + (1 - q) * lam q n j i (single (c, d) 1) := by
  have hc : c < i ∨ c = i ∨ c = i + 1 ∨ i + 1 < c := by omega
  have hd' : d < i ∨ d = i ∨ d = i + 1 ∨ i + 1 < d := by omega
  rcases hc with hc | rfl | rfl | hc <;> rcases hd' with hd' | rfl | rfl | hd' <;>
    first
    | (exfalso; omega)
    | (simp (disch := omega) only [map_add, map_smul, act_fix, act_two, act_three,
        act_four, act_five, act_six, lam_single, smul_eq_mul, mul_zero, zero_mul, neg_zero,
        zero_smul, sub_zero, map_zero]
       first
       | ring1
       | (split_ifs <;> first | ring1 | (exfalso; omega)))

/-- Row `(j, i + 1)` with `j < i`. -/
theorem lam_act_right_succ {n i j c d : ℕ} (hj : j < i) (hi : i + 1 < n) (hcd : c < d)
    (hd : d < n) :
    lam q n j (i + 1) (act q 0 i (single (c, d) 1)) = lam q n j i (single (c, d) 1) := by
  have hc : c < i ∨ c = i ∨ c = i + 1 ∨ i + 1 < c := by omega
  have hd' : d < i ∨ d = i ∨ d = i + 1 ∨ i + 1 < d := by omega
  rcases hc with hc | rfl | rfl | hc <;> rcases hd' with hd' | rfl | rfl | hd' <;>
    first
    | (exfalso; omega)
    | (simp (disch := omega) only [map_add, map_smul, act_fix, act_two, act_three,
        act_four, act_five, act_six, lam_single, smul_eq_mul, mul_zero, zero_mul, neg_zero,
        zero_smul, sub_zero, map_zero]
       first
       | ring1
       | (split_ifs <;> first | ring1 | (exfalso; omega)))

/-- The remaining rows `(a, b)`: neither `a` nor `b` is one of `i`, `i + 1`. -/
theorem lam_act_far {n i a b c d : ℕ} (ha : a ≠ i ∧ a ≠ i + 1) (hb : b ≠ i ∧ b ≠ i + 1)
    (hi : i + 1 < n) (hcd : c < d) (hd : d < n) :
    lam q n a b (act q 0 i (single (c, d) 1)) = lam q n a b (single (c, d) 1) := by
  have hc : c < i ∨ c = i ∨ c = i + 1 ∨ i + 1 < c := by omega
  have hd' : d < i ∨ d = i ∨ d = i + 1 ∨ i + 1 < d := by omega
  rcases hc with hc | rfl | rfl | hc <;> rcases hd' with hd' | rfl | rfl | hd' <;>
    first
    | (exfalso; omega)
    | (simp (disch := omega) only [map_add, map_smul, act_fix, act_two, act_three,
        act_four, act_five, act_six, lam_single, smul_eq_mul, mul_zero, zero_mul, neg_zero,
        zero_smul, sub_zero, map_zero] <;>
       first
       | ring1
       | (split_ifs <;> first | ring1 | (exfalso; omega)))

/-- The linear form `lam n a b` on coordinate vectors indexed by the pairs `(j, k)`,
`j < k < n`. -/
noncomputable def lamc (n a b : ℕ) : (Pair n → R) →ₗ[R] R :=
  lam q n a b ∘ₗ emb n

theorem lamc_apply (n a b : ℕ) (x : Pair n → R) : lamc q n a b x = lam q n a b (emb n x) :=
  rfl

/-- The value of `lamc n a b` on a basis vector. -/
theorem lamc_single (n a b : ℕ) (γ : Pair n) :
    lamc q n a b (Pi.single γ 1) =
      if (γ.1.1 : ℕ) = a then (if (γ.1.2 : ℕ) = b then 1 else if b < (γ.1.2 : ℕ) then 1 - q else 0)
      else 0 := by
  rw [lamc_apply, emb_single, lam_single]
  have hlt := γ.1.2.isLt
  simp only [hlt, and_true]

variable {n : ℕ} (i : Fin (n - 1))

/-- Row `(i, i + 1)` of the matrix of the generator `i` at `t = 0`. -/
theorem lamc_mulVec_self (x : Pair n → R) :
    lamc q n i (i + 1) (genMatrix q 0 n i *ᵥ x) = 0 := by
  rw [lamc_apply, ← act_emb]
  have := ext_emb (f := lam q n i (i + 1) ∘ₗ act q 0 i) (g := 0) n
    (fun c d hcd hd => by simpa using lam_act_self q hcd hd) x
  simpa using this

/-- Row `(i, k)`, `i + 1 < k`, of the matrix of the generator `i` at `t = 0`. -/
theorem lamc_mulVec_left {k : ℕ} (hk : (i : ℕ) + 1 < k) (x : Pair n → R) :
    lamc q n i k (genMatrix q 0 n i *ᵥ x) = q * lamc q n (i + 1) k x := by
  rw [lamc_apply, lamc_apply, ← act_emb]
  have := ext_emb (f := lam q n i k ∘ₗ act q 0 i) (g := q • lam q n (i + 1) k) n
    (fun c d hcd hd => by simpa using lam_act_left q hk hcd hd) x
  simpa using this

/-- Row `(i + 1, k)`, `i + 1 < k`, of the matrix of the generator `i` at `t = 0`. -/
theorem lamc_mulVec_left_succ {k : ℕ} (hk : (i : ℕ) + 1 < k) (x : Pair n → R) :
    lamc q n (i + 1) k (genMatrix q 0 n i *ᵥ x) =
      (1 - q) * lamc q n (i + 1) k x + lamc q n i k x := by
  rw [lamc_apply, lamc_apply, lamc_apply, ← act_emb]
  have := ext_emb (f := lam q n (i + 1) k ∘ₗ act q 0 i)
    (g := (1 - q) • lam q n (i + 1) k + lam q n i k) n
    (fun c d hcd hd => by simpa using lam_act_left_succ q hk hcd hd) x
  simpa using this

/-- Row `(j, i)`, `j < i`, of the matrix of the generator `i` at `t = 0`. -/
theorem lamc_mulVec_right {j : ℕ} (hj : j < (i : ℕ)) (x : Pair n → R) :
    lamc q n j i (genMatrix q 0 n i *ᵥ x) =
      q * lamc q n j (i + 1) x + (1 - q) * lamc q n j i x := by
  have hi : (i : ℕ) + 1 < n := by have := i.isLt; omega
  rw [lamc_apply, lamc_apply, lamc_apply, ← act_emb]
  have := ext_emb (f := lam q n j i ∘ₗ act q 0 i)
    (g := q • lam q n j (i + 1) + (1 - q) • lam q n j i) n
    (fun c d hcd hd => by simpa using lam_act_right q hj hi hcd hd) x
  simpa using this

/-- Row `(j, i + 1)`, `j < i`, of the matrix of the generator `i` at `t = 0`. -/
theorem lamc_mulVec_right_succ {j : ℕ} (hj : j < (i : ℕ)) (x : Pair n → R) :
    lamc q n j (i + 1) (genMatrix q 0 n i *ᵥ x) = lamc q n j i x := by
  have hi : (i : ℕ) + 1 < n := by have := i.isLt; omega
  rw [lamc_apply, lamc_apply, ← act_emb]
  exact ext_emb (f := lam q n j (i + 1) ∘ₗ act q 0 i) (g := lam q n j i) n
    (fun c d hcd hd => by simpa using lam_act_right_succ q hj hi hcd hd) x

/-- The rows `(a, b)` where neither `a` nor `b` is `i` or `i + 1`, for the matrix of the
generator `i` at `t = 0`. -/
theorem lamc_mulVec_far {a b : ℕ} (ha : a ≠ (i : ℕ) ∧ a ≠ (i : ℕ) + 1)
    (hb : b ≠ (i : ℕ) ∧ b ≠ (i : ℕ) + 1) (x : Pair n → R) :
    lamc q n a b (genMatrix q 0 n i *ᵥ x) = lamc q n a b x := by
  have hi : (i : ℕ) + 1 < n := by have := i.isLt; omega
  rw [lamc_apply, lamc_apply, ← act_emb]
  exact ext_emb (f := lam q n a b ∘ₗ act q 0 i) (g := lam q n a b) n
    (fun c d hcd hd => by simpa using lam_act_far q ha hb hi hcd hd) x

/-- The form `lamc n a b` vanishes on all columns of the matrix `N`. -/
def RowZero (N : Matrix (Pair n) (Pair n) R) (a b : ℕ) : Prop :=
  ∀ γ : Pair n, lamc q n a b (N *ᵥ Pi.single γ 1) = 0


variable {q}

/-- Row `(i, i + 1)` vanishes after multiplying by the matrix of the generator `i`. -/
theorem rowZero_genMatrix_mul_self (N : Matrix (Pair n) (Pair n) R) (i : Fin (n - 1)) :
    RowZero q (genMatrix q 0 n i * N) i (i + 1) := by
  intro γ
  rw [← Matrix.mulVec_mulVec, lamc_mulVec_self]

/-- A vanishing row `(a, b)` with `a, b ∉ {i, i + 1}` comes from the same vanishing row. -/
theorem RowZero.of_genMatrix_mul_far {N : Matrix (Pair n) (Pair n) R} {i : Fin (n - 1)}
    {a b : ℕ} (ha : a ≠ (i : ℕ) ∧ a ≠ (i : ℕ) + 1) (hb : b ≠ (i : ℕ) ∧ b ≠ (i : ℕ) + 1)
    (h : RowZero q (genMatrix q 0 n i * N) a b) : RowZero q N a b := by
  intro γ
  have := h γ
  rwa [← Matrix.mulVec_mulVec, lamc_mulVec_far q i ha hb] at this

/-- A vanishing row `(j, i + 1)`, `j < i`, comes from the vanishing row `(j, i)`. -/
theorem RowZero.of_genMatrix_mul_right_succ {N : Matrix (Pair n) (Pair n) R}
    {i : Fin (n - 1)} {j : ℕ} (hj : j < (i : ℕ))
    (h : RowZero q (genMatrix q 0 n i * N) j (i + 1)) : RowZero q N j i := by
  intro γ
  have := h γ
  rwa [← Matrix.mulVec_mulVec, lamc_mulVec_right_succ q i hj] at this

end Ring

section Ordered

variable {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F] (q : F) {n : ℕ}

/-- The matrix `N` maps every basis vector to a vector on which all the forms `lamc n a b`,
`a < b`, are non-negative. -/
def ColNonneg (N : Matrix (Pair n) (Pair n) F) : Prop :=
  ∀ (γ : Pair n) (a b : ℕ), a < b → 0 ≤ lamc q n a b (N *ᵥ Pi.single γ 1)

variable {q}

/-- The identity matrix maps basis vectors into the cone. -/
theorem colNonneg_one (h1 : q ≤ 1) : ColNonneg q (1 : Matrix (Pair n) (Pair n) F) := by
  intro γ a b _
  rw [Matrix.one_mulVec, lamc_single]
  split_ifs <;> first | exact le_refl _ | exact zero_le_one | exact sub_nonneg.2 h1

/-- Multiplying on the left by the matrix of a generator at `t = 0` preserves `ColNonneg`. -/
theorem ColNonneg.genMatrix_mul (h0 : 0 ≤ q) (h1 : q ≤ 1) {N : Matrix (Pair n) (Pair n) F}
    (hN : ColNonneg q N) (i : Fin (n - 1)) : ColNonneg q (genMatrix q 0 n i * N) := by
  intro γ a b hab
  rw [← Matrix.mulVec_mulVec]
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 h1
  by_cases ha : a = (i : ℕ)
  · subst ha
    by_cases hb : b = (i : ℕ) + 1
    · subst hb
      rw [lamc_mulVec_self]
    · rw [lamc_mulVec_left q i (by omega)]
      exact mul_nonneg h0 (hN γ _ _ (by omega))
  by_cases ha' : a = (i : ℕ) + 1
  · subst ha'
    rw [lamc_mulVec_left_succ q i (by omega)]
    exact add_nonneg (mul_nonneg h1q (hN γ _ _ (by omega))) (hN γ _ _ (by omega))
  by_cases hb : b = (i : ℕ)
  · subst hb
    rw [lamc_mulVec_right q i (by omega)]
    exact add_nonneg (mul_nonneg h0 (hN γ _ _ (by omega))) (mul_nonneg h1q (hN γ _ _ (by omega)))
  by_cases hb' : b = (i : ℕ) + 1
  · subst hb'
    rw [lamc_mulVec_right_succ q i (by omega)]
    exact hN γ _ _ (by omega)
  rw [lamc_mulVec_far q i ⟨ha, ha'⟩ ⟨hb, hb'⟩]
  exact hN γ a b hab

/-- No row `(k, k + 1)` of the identity matrix vanishes. -/
theorem not_rowZero_one {k : ℕ} (hk : k + 1 < n) :
    ¬ RowZero q (1 : Matrix (Pair n) (Pair n) F) k (k + 1) := by
  intro h
  have hk0 : k < n := by omega
  have := h ⟨(⟨k, hk0⟩, ⟨k + 1, hk⟩), by simp [Fin.lt_def]⟩
  rw [Matrix.one_mulVec, lamc_single] at this
  simp at this

/-- A vanishing row `(i, k)`, `i + 1 < k`, comes from the vanishing row `(i + 1, k)`. -/
theorem RowZero.of_genMatrix_mul_left (h0 : 0 < q) {N : Matrix (Pair n) (Pair n) F}
    {i : Fin (n - 1)} {k : ℕ} (hk : (i : ℕ) + 1 < k)
    (h : RowZero q (genMatrix q 0 n i * N) i k) : RowZero q N (i + 1) k := by
  intro γ
  have := h γ
  rw [← Matrix.mulVec_mulVec, lamc_mulVec_left q i hk] at this
  exact (mul_eq_zero.1 this).resolve_left h0.ne'

/-- A vanishing row `(i + 1, k)`, `i + 1 < k`, comes from the vanishing rows `(i + 1, k)` and
`(i, k)`. -/
theorem RowZero.of_genMatrix_mul_left_succ (h1 : q < 1) {N : Matrix (Pair n) (Pair n) F}
    (hN : ColNonneg q N) {i : Fin (n - 1)} {k : ℕ} (hk : (i : ℕ) + 1 < k)
    (h : RowZero q (genMatrix q 0 n i * N) (i + 1) k) :
    RowZero q N (i + 1) k ∧ RowZero q N i k := by
  have h1q : 0 < 1 - q := sub_pos.2 h1
  have key : ∀ γ : Pair n, lamc q n (i + 1) k (N *ᵥ Pi.single γ 1) = 0 ∧
      lamc q n i k (N *ᵥ Pi.single γ 1) = 0 := by
    intro γ
    have := h γ
    rw [← Matrix.mulVec_mulVec, lamc_mulVec_left_succ q i hk] at this
    have ha := hN γ ((i : ℕ) + 1) k hk
    have hb := hN γ (i : ℕ) k (by omega)
    have h2 := (add_eq_zero_iff_of_nonneg (mul_nonneg h1q.le ha) hb).1 this
    exact ⟨(mul_eq_zero.1 h2.1).resolve_left h1q.ne', h2.2⟩
  exact ⟨fun γ => (key γ).1, fun γ => (key γ).2⟩

/-- A vanishing row `(j, i)`, `j < i`, comes from the vanishing rows `(j, i)` and
`(j, i + 1)`. -/
theorem RowZero.of_genMatrix_mul_right (h0 : 0 < q) (h1 : q < 1)
    {N : Matrix (Pair n) (Pair n) F} (hN : ColNonneg q N) {i : Fin (n - 1)} {j : ℕ}
    (hj : j < (i : ℕ)) (h : RowZero q (genMatrix q 0 n i * N) j i) :
    RowZero q N j i ∧ RowZero q N j (i + 1) := by
  have h1q : 0 < 1 - q := sub_pos.2 h1
  have key : ∀ γ : Pair n, lamc q n j i (N *ᵥ Pi.single γ 1) = 0 ∧
      lamc q n j (i + 1) (N *ᵥ Pi.single γ 1) = 0 := by
    intro γ
    have := h γ
    rw [← Matrix.mulVec_mulVec, lamc_mulVec_right q i hj] at this
    have ha := hN γ j ((i : ℕ) + 1) (by omega)
    have hb := hN γ j (i : ℕ) hj
    have h2 := (add_eq_zero_iff_of_nonneg (mul_nonneg h0.le ha) (mul_nonneg h1q.le hb)).1 this
    exact ⟨(mul_eq_zero.1 h2.2).resolve_left h1q.ne', (mul_eq_zero.1 h2.1).resolve_left h0.ne'⟩
  exact ⟨fun γ => (key γ).1, fun γ => (key γ).2⟩

end Ordered

end LawrenceKrammer
