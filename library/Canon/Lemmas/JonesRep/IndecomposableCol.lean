import Canon.Lemmas.JonesRep.SuNormalised

/-!
# Unitary matrices with a column without zeros

Bridging lemmas for `JonesRep.linked_of_normalised`: its hypothesis on the unitary matrix `B`
(there is no splitting of the indices for which `B` is a direct sum) and the irreducibility of
the pair formed by `B` and a diagonal matrix with distinct entries both follow from one column
of `B` without zero entries.  For a representation of the braid group on three strands in which
the first generator is diagonal, such a column is read off an eigenvector of the second
generator.

* `JonesRep.indecomposable_of_col_ne_zero`: a unitary matrix with a column without zeros is not
  a direct sum for any splitting of the indices.
* `JonesRep.eq_smul_one_of_commute_of_col_ne_zero`: a matrix commuting with a diagonal matrix
  with distinct entries and with a matrix that has a column without zeros is a multiple of the
  identity.
* `JonesRep.exists_col_eq_of_braid`: if `S B S = B S B` for a diagonal matrix `S` and a unitary
  matrix `B`, and `u` is an eigenvector of `B` for a simple eigenvalue `d t` of `S`, then the
  column `t` of `B` is a non-zero multiple of `S⁻¹ u`.
* `JonesRep.indecomposable_of_braid`, `JonesRep.eq_smul_one_of_commute_of_braid`: the two
  conclusions for an eigenvector `u` without zero entries.
-/

namespace JonesRep

open Matrix

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- **A unitary matrix with a column without zeros is indecomposable.**  There are no sets `T`
of columns, neither empty nor everything, and `T'` of rows such that the entries of `B` vanish
at the places `(r, s)` with `s ∈ T`, `r ∉ T'` and at the places `(r, c)` with `r ∈ T'`,
`c ∉ T`.  This is the hypothesis on `B` in `JonesRep.linked_of_normalised`. -/
theorem indecomposable_of_col_ne_zero {B : Matrix N N ℂ} (hBu : Bᴴ * B = 1) {t : N}
    (ht : ∀ x, B x t ≠ 0) (T T' : Finset N) (hT : T.Nonempty) (hT' : T ≠ Finset.univ)
    (h₁ : ∀ s ∈ T, ∀ r, r ∉ T' → B r s = 0) (h₂ : ∀ r ∈ T', ∀ c, c ∉ T → B r c = 0) : False := by
  -- no column of `B` is zero
  have hcol : ∀ s : N, ∃ r, B r s ≠ 0 := by
    intro s
    by_contra h
    push Not at h
    have h1 := congrFun (congrFun hBu s) s
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp [h] at h1
  by_cases htT : t ∈ T
  · -- every row lies in `T'`, so the columns outside `T` vanish
    have hall : ∀ r, r ∈ T' := fun r => by
      by_contra hr
      exact ht r (h₁ t htT r hr)
    obtain ⟨c, hc⟩ : ∃ c, c ∉ T := by
      by_contra h
      push Not at h
      exact hT' (Finset.eq_univ_iff_forall.2 h)
    obtain ⟨r, hr⟩ := hcol c
    exact hr (h₂ r (hall r) c hc)
  · -- no row lies in `T'`, so the columns in `T` vanish
    have hnone : ∀ r, r ∉ T' := fun r hr => ht r (h₂ r hr t htT)
    obtain ⟨s, hs⟩ := hT
    obtain ⟨r, hr⟩ := hcol s
    exact hr (h₁ s hs r (hnone r))

/-- A matrix that commutes with a diagonal matrix with distinct entries is diagonal. -/
theorem apply_eq_zero_of_commute_diagonal {a : N → ℂ} (hinj : Function.Injective a)
    {X : Matrix N N ℂ} (hXa : X * diagonal a = diagonal a * X) {i j : N} (hij : i ≠ j) :
    X i j = 0 := by
  have h := congrFun (congrFun hXa i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have h2 : X i j * (a j - a i) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · exact absurd (hinj (sub_eq_zero.1 h3)).symm hij

/-- **Irreducibility from a column without zeros.**  A matrix that commutes with a diagonal
matrix with distinct entries and with a matrix `B` that has a column without zero entries is a
multiple of the identity. -/
theorem eq_smul_one_of_commute_of_col_ne_zero {a : N → ℂ} (hinj : Function.Injective a)
    {B : Matrix N N ℂ} {t : N} (ht : ∀ x, B x t ≠ 0) {X : Matrix N N ℂ}
    (hXa : X * diagonal a = diagonal a * X) (hXB : X * B = B * X) :
    ∃ c : ℂ, X = c • (1 : Matrix N N ℂ) := by
  have hdiag : ∀ i j : N, i ≠ j → X i j = 0 := fun i j hij =>
    apply_eq_zero_of_commute_diagonal hinj hXa hij
  refine ⟨X t t, ?_⟩
  have key : ∀ i : N, X i i = X t t := by
    intro i
    have h := congrFun (congrFun hXB i) t
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i, Finset.sum_eq_single t] at h
    · have h2 : (X i i - X t t) * B i t = 0 := by linear_combination h
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact sub_eq_zero.1 h3
      · exact absurd h3 (ht i)
    · intro s _ hs
      rw [hdiag s t hs, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ t) h
    · intro s _ hs
      rw [hdiag i s (Ne.symm hs), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [key i]
  · simp [hdiag i j hij, Matrix.one_apply_ne hij]

/-- **The column of the second braid generator at a simple eigenvalue of the first.**  Let `S`
be the diagonal matrix with non-zero entries `d` and `B` a unitary matrix with
`S B S = B S B`.  If the entry `d t` occurs only once on the diagonal and `u ≠ 0` is an
eigenvector of `B` for the eigenvalue `d t`, then the column `t` of `B` is a non-zero multiple
of `S⁻¹ u`: `B x t = c (d x)⁻¹ u x` for all `x`. -/
theorem exists_col_eq_of_braid {d : N → ℂ} (hd : ∀ a, d a ≠ 0) {B : Matrix N N ℂ}
    (hBu : Bᴴ * B = 1) (hbraid : diagonal d * B * diagonal d = B * diagonal d * B) {t : N}
    (ht : ∀ x, d x = d t → x = t) {u : N → ℂ} (hu : B *ᵥ u = d t • u) (hu0 : u ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, B x t = c * (d x)⁻¹ * u x := by
  have hBu' : B * Bᴴ = 1 := mul_eq_one_comm.1 hBu
  have hSS' : diagonal d * diagonal (fun a => (d a)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hd a)
  have hS'S : diagonal (fun a => (d a)⁻¹) * diagonal d = 1 := mul_eq_one_comm.1 hSS'
  -- the inverse `g' = Bᴴ S⁻¹` of `g = S B` conjugates `B` to `S`
  set g' : Matrix N N ℂ := Bᴴ * diagonal (fun a => (d a)⁻¹) with hg'
  have hgg' : diagonal d * B * g' = 1 := by
    rw [hg', Matrix.mul_assoc, ← Matrix.mul_assoc B, hBu', Matrix.one_mul, hSS']
  have hg'g : g' * (diagonal d * B) = 1 := by
    rw [hg', Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal fun a => (d a)⁻¹), hS'S,
      Matrix.one_mul, hBu]
  have hconj : diagonal d * g' = g' * B := by
    calc diagonal d * g' = g' * (diagonal d * B) * (diagonal d * g') := by
          rw [hg'g, Matrix.one_mul]
      _ = g' * (diagonal d * B * diagonal d) * g' := by simp only [Matrix.mul_assoc]
      _ = g' * (B * diagonal d * B) * g' := by rw [hbraid]
      _ = g' * B * (diagonal d * B * g') := by simp only [Matrix.mul_assoc]
      _ = g' * B := by rw [hgg', Matrix.mul_one]
  -- `v = g' u` is an eigenvector of `S` for the eigenvalue `d t`, so it is supported at `t`
  set v : N → ℂ := g' *ᵥ u with hv
  have hSv : diagonal d *ᵥ v = d t • v := by
    rw [hv, Matrix.mulVec_mulVec, hconj, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul]
  have hv0 : ∀ x, x ≠ t → v x = 0 := by
    intro x hx
    have h := congrFun hSv x
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
    have h2 : (d x - d t) * v x = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (ht x (sub_eq_zero.1 h3)) hx
    · exact h3
  -- `u = S B v`
  have hu' : u = diagonal d *ᵥ (B *ᵥ v) := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hgg', Matrix.one_mulVec]
  have hux : ∀ x, u x = d x * (B x t * v t) := by
    intro x
    have h := congrFun hu' x
    rw [Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Finset.sum_eq_single t] at h
    · exact h
    · intro s _ hs
      rw [hv0 s hs, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ t) h
  have hvt : v t ≠ 0 := by
    intro h0
    apply hu0
    funext x
    rw [hux x, h0, mul_zero, mul_zero, Pi.zero_apply]
  refine ⟨(v t)⁻¹, inv_ne_zero hvt, fun x => ?_⟩
  rw [hux x]
  field_simp [hd x]

/-- **Indecomposability from the braid relation and one eigenvector.**  Let `S` be the diagonal
matrix with non-zero entries `d` and `B` a unitary matrix with `S B S = B S B`.  If `B` has an
eigenvector without zero entries for an eigenvalue `d t` that occurs only once on the diagonal
of `S`, then `B` is not a direct sum for any splitting of the indices: the hypothesis on `B` in
`JonesRep.linked_of_normalised` holds. -/
theorem indecomposable_of_braid {d : N → ℂ} (hd : ∀ a, d a ≠ 0) {B : Matrix N N ℂ}
    (hBu : Bᴴ * B = 1) (hbraid : diagonal d * B * diagonal d = B * diagonal d * B) {t : N}
    (ht : ∀ x, d x = d t → x = t) {u : N → ℂ} (hu : B *ᵥ u = d t • u) (hu0 : ∀ x, u x ≠ 0)
    (T T' : Finset N) (hT : T.Nonempty) (hT' : T ≠ Finset.univ)
    (h₁ : ∀ s ∈ T, ∀ r, r ∉ T' → B r s = 0) (h₂ : ∀ r ∈ T', ∀ c, c ∉ T → B r c = 0) : False := by
  obtain ⟨c, hc, hcol⟩ := exists_col_eq_of_braid hd hBu hbraid ht hu
    (fun h => hu0 t (by rw [h, Pi.zero_apply]))
  refine indecomposable_of_col_ne_zero hBu (t := t) (fun x => ?_) T T' hT hT' h₁ h₂
  rw [hcol x]
  exact mul_ne_zero (mul_ne_zero hc (inv_ne_zero (hd x))) (hu0 x)

/-- **Irreducibility from the braid relation and one eigenvector.**  Let `S` be the diagonal
matrix with distinct non-zero entries `d` and `B` a unitary matrix with `S B S = B S B`.  If `B`
has an eigenvector without zero entries for an eigenvalue `d t`, then every matrix commuting
with `S` and `B` is a multiple of the identity. -/
theorem eq_smul_one_of_commute_of_braid {d : N → ℂ} (hd : ∀ a, d a ≠ 0)
    (hinj : Function.Injective d) {B : Matrix N N ℂ} (hBu : Bᴴ * B = 1)
    (hbraid : diagonal d * B * diagonal d = B * diagonal d * B) {t : N} {u : N → ℂ}
    (hu : B *ᵥ u = d t • u) (hu0 : ∀ x, u x ≠ 0) {X : Matrix N N ℂ}
    (hXa : X * diagonal d = diagonal d * X) (hXB : X * B = B * X) :
    ∃ c : ℂ, X = c • (1 : Matrix N N ℂ) := by
  obtain ⟨c, hc, hcol⟩ := exists_col_eq_of_braid hd hBu hbraid (fun x hx => hinj hx) hu
    (fun h => hu0 t (by rw [h, Pi.zero_apply]))
  refine eq_smul_one_of_commute_of_col_ne_zero hinj (t := t) (fun x => ?_) hXa hXB
  rw [hcol x]
  exact mul_ne_zero (mul_ne_zero hc (inv_ne_zero (hd x))) (hu0 x)

end JonesRep
