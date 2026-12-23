import Canon.Lemmas.JonesRep.SuGenerate
import Mathlib.LinearAlgebra.Lagrange

/-!
# Lie algebras of skew-Hermitian matrices normalised by two unitary matrices

Let `L` be a real subspace of skew-Hermitian complex matrices that is closed under commutators
and stable under conjugation by two unitary matrices: a diagonal matrix `S` with entries `d`
and a matrix `B`.  (The Lie set of the closure of a group of unitary matrices is stable under
conjugation by the elements of the group; for a representation of the braid group on three
strands in which the first generator is diagonal, `S` and `B` are the two generators.)

* `JonesRep.exists_add_smul_eq_single`, `JonesRep.linked_of_apply_ne_zero`: when the quotients
  `d j / d k`, `j ≠ k`, are pairwise distinct and different from `1`, conjugation by `S` cuts
  every matrix of `L` into its entries: a non-zero entry at the place `(j, k)` of one matrix of
  `L` puts both root vectors of the pair `j`, `k` into `L`.
* `JonesRep.linked_of_normalised`, `JonesRep.mem_of_normalised`: if moreover `B` is not a direct
  sum for any splitting of the indices and `L` contains a matrix that is not a multiple of the
  identity, then `L` contains all traceless skew-Hermitian matrices.
* `JonesRep.linked_of_support`: the same conclusion for any Lie algebra each of whose matrices
  has its non-zero off-diagonal entries at linked places.

The hypothesis on `B` holds as soon as one column of `B` has no zero entry
(`JonesRep.indecomposable_of_col_ne_zero` in `IndecomposableCol.lean`).

No bound on the size of the matrices is needed.
-/

namespace JonesRep

open Matrix

variable {N : Type*} [Fintype N] [DecidableEq N] {L : Submodule ℝ (Matrix N N ℂ)}

/-- If a subspace of matrices (over any ring of scalars) is stable under conjugation by an
invertible diagonal matrix, it is stable under conjugation by its powers. -/
theorem diagonal_pow_conj_mem {R : Type*} [Semiring R] [Module R (Matrix N N ℂ)]
    {L : Submodule R (Matrix N N ℂ)} {d : N → ℂ}
    (hS : ∀ X ∈ L, diagonal d * X * diagonal (fun a => (d a)⁻¹) ∈ L) {X : Matrix N N ℂ}
    (hX : X ∈ L) (m : ℕ) :
    (Matrix.of fun a b => (d a * (d b)⁻¹) ^ m * X a b) ∈ L := by
  induction m with
  | zero =>
    have h : (Matrix.of fun a b => (d a * (d b)⁻¹) ^ 0 * X a b) = X := by
      ext a b
      simp
    rw [h]
    exact hX
  | succ m ih =>
    have h := hS _ ih
    have e : diagonal d * (Matrix.of fun a b => (d a * (d b)⁻¹) ^ m * X a b) *
        diagonal (fun a => (d a)⁻¹) =
        Matrix.of fun a b => (d a * (d b)⁻¹) ^ (m + 1) * X a b := by
      ext a b
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.of_apply]
      ring
    rw [e] at h
    exact h

/-- Let a real subspace `L` of complex matrices be stable under conjugation by the diagonal
matrix with entries `d`.  For every `X` in `L` and every complex polynomial `q`, the matrix with
entries `q (d a / d b) X a b` is `Y + i Z` with `Y` and `Z` in `L`. -/
theorem exists_add_smul_eq_eval_mul {d : N → ℂ}
    (hS : ∀ X ∈ L, diagonal d * X * diagonal (fun a => (d a)⁻¹) ∈ L) {X : Matrix N N ℂ}
    (hX : X ∈ L) (q : Polynomial ℂ) :
    ∃ Y ∈ L, ∃ Z ∈ L, Y + Complex.I • Z =
      Matrix.of fun a b => q.eval (d a * (d b)⁻¹) * X a b := by
  refine ⟨∑ m ∈ Finset.range (q.natDegree + 1),
      (q.coeff m).re • (Matrix.of fun a b => (d a * (d b)⁻¹) ^ m * X a b),
    L.sum_mem fun m _ => L.smul_mem _ (diagonal_pow_conj_mem hS hX m),
    ∑ m ∈ Finset.range (q.natDegree + 1),
      (q.coeff m).im • (Matrix.of fun a b => (d a * (d b)⁻¹) ^ m * X a b),
    L.sum_mem fun m _ => L.smul_mem _ (diagonal_pow_conj_mem hS hX m), ?_⟩
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
    Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.real_smul, Complex.real_smul, smul_eq_mul]
  conv_rhs => rw [← Complex.re_add_im (q.coeff m)]
  ring

/-- Let a real subspace `L` of complex matrices be stable under conjugation by the diagonal
matrix with non-zero entries `d`, where the quotient `d j / d k` of two entries at distinct
places determines the places.  For every `X` in `L` and all `j ≠ k`, the matrix with the one
entry `X j k` at the place `(j, k)` is `Y + i Z` with `Y` and `Z` in `L`. -/
theorem exists_add_smul_eq_single {d : N → ℂ} (hd : ∀ a, d a ≠ 0)
    (hratio : ∀ a b j k, j ≠ k → d a * d k = d j * d b → a = j ∧ b = k)
    (hS : ∀ X ∈ L, diagonal d * X * diagonal (fun a => (d a)⁻¹) ∈ L) {X : Matrix N N ℂ}
    (hX : X ∈ L) {j k : N} (hjk : j ≠ k) :
    ∃ Y ∈ L, ∃ Z ∈ L, Y + Complex.I • Z = single j k (X j k) := by
  classical
  set R : Finset ℂ := Finset.univ.image fun p : N × N => d p.1 * (d p.2)⁻¹ with hR
  have hmem : ∀ a b, d a * (d b)⁻¹ ∈ R := fun a b =>
    Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩
  obtain ⟨Y, hY, Z, hZ, h⟩ := exists_add_smul_eq_eval_mul hS hX
    (Lagrange.basis R id (d j * (d k)⁻¹))
  refine ⟨Y, hY, Z, hZ, ?_⟩
  rw [h]
  ext a b
  rw [Matrix.of_apply, single_apply]
  split_ifs with hab
  · obtain ⟨rfl, rfl⟩ := hab
    have := Lagrange.eval_basis_self (v := (id : ℂ → ℂ)) (Set.injOn_id _) (hmem j k)
    rw [id] at this
    rw [this, one_mul]
  · have hne : d j * (d k)⁻¹ ≠ d a * (d b)⁻¹ := by
      intro he
      apply hab
      have h2 : d a * d k = d j * d b := by
        field_simp [hd k, hd b] at he
        linear_combination -he
      obtain ⟨h3, h4⟩ := hratio a b j k hjk h2
      exact ⟨h3.symm, h4.symm⟩
    have := Lagrange.eval_basis_of_ne (v := (id : ℂ → ℂ)) hne (hmem a b)
    rw [id] at this
    rw [this, zero_mul]

/-- **Root vectors from one entry.**  Let `L` be a real subspace of skew-Hermitian matrices that
is stable under conjugation by the diagonal matrix with non-zero entries `d`, where the quotient
`d j / d k` of two entries at distinct places determines the places.  If some matrix of `L` has
a non-zero entry at the place `(j, k)`, `j ≠ k`, then both root vectors of the pair `j`, `k`
lie in `L`. -/
theorem linked_of_apply_ne_zero (hskew : ∀ X ∈ L, Xᴴ = -X) {d : N → ℂ} (hd : ∀ a, d a ≠ 0)
    (hratio : ∀ a b j k, j ≠ k → d a * d k = d j * d b → a = j ∧ b = k)
    (hS : ∀ X ∈ L, diagonal d * X * diagonal (fun a => (d a)⁻¹) ∈ L) {X : Matrix N N ℂ}
    (hX : X ∈ L) {j k : N} (hjk : j ≠ k) (h : X j k ≠ 0) : Linked L j k := by
  obtain ⟨Y, hY, Z, hZ, e⟩ := exists_add_smul_eq_single hd hratio hS hX hjk
  set w := X j k with hw
  -- the adjoint of the equation
  have e' : -Y + Complex.I • Z = single k j (star w) := by
    have h1 := congrArg conjTranspose e
    rw [conjTranspose_add, conjTranspose_smul, hskew Y hY, hskew Z hZ, conjTranspose_single,
      Complex.star_def, Complex.conj_I] at h1
    have h2 : -Y + Complex.I • Z = -Y + -Complex.I • -Z := by module
    rw [h2]
    exact h1
  have hA₁ : w.re • suA j k + w.im • suS j k ∈ L := by
    rw [← single_sub_single_star, ← e, ← e']
    have : Y + Complex.I • Z - (-Y + Complex.I • Z) = (2 : ℝ) • Y := by module
    rw [this]
    exact L.smul_mem _ hY
  have hA₂ : w.im • suA j k + (-w.re) • suS j k ∈ L := by
    have h2 : w.im • suA j k + (-w.re) • suS j k =
        single j k (-Complex.I * w) - single k j (star (-Complex.I * w)) := by
      rw [single_sub_single_star]
      simp
    have h3 : single j k (-Complex.I * w) - single k j (star (-Complex.I * w)) =
        (-Complex.I) • (single j k w + single k j (star w)) := by
      have h4 : star (-Complex.I * w) = -(-Complex.I * star w) := by
        rw [star_mul', star_neg, Complex.star_def, Complex.conj_I]
        ring
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, single_apply, h4,
        smul_eq_mul]
      split_ifs <;> ring
    rw [h2, h3, ← e, ← e']
    have : (-Complex.I) • (Y + Complex.I • Z + (-Y + Complex.I • Z)) = (2 : ℝ) • Z := by
      have h4 : -Complex.I * 2 * Complex.I = ((2 : ℝ) : ℂ) := by
        have := Complex.I_mul_I
        push_cast
        linear_combination (-2 : ℂ) * this
      rw [show Y + Complex.I • Z + (-Y + Complex.I • Z) = (2 : ℂ) • (Complex.I • Z) by module,
        smul_smul, smul_smul, h4, Complex.coe_smul]
    rw [this]
    exact L.smul_mem _ hZ
  have hpos : w.re ^ 2 + w.im ^ 2 ≠ 0 := by
    intro h0
    apply h
    have h1 : w.re = 0 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    have h2 : w.im = 0 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    exact Complex.ext h1 h2
  refine ⟨?_, ?_⟩
  · have h1 := L.add_mem (L.smul_mem w.re hA₁) (L.smul_mem w.im hA₂)
    have h2 : w.re • (w.re • suA j k + w.im • suS j k) +
        w.im • (w.im • suA j k + (-w.re) • suS j k) = (w.re ^ 2 + w.im ^ 2) • suA j k := by
      module
    rw [h2] at h1
    have h3 := L.smul_mem (w.re ^ 2 + w.im ^ 2)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hpos, one_smul] at h3
  · have h1 := L.add_mem (L.smul_mem w.im hA₁) (L.smul_mem (-w.re) hA₂)
    have h2 : w.im • (w.re • suA j k + w.im • suS j k) +
        (-w.re) • (w.im • suA j k + (-w.re) • suS j k) = (w.re ^ 2 + w.im ^ 2) • suS j k := by
      module
    rw [h2] at h1
    have h3 := L.smul_mem (w.re ^ 2 + w.im ^ 2)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hpos, one_smul] at h3

/-- The entries of `B E_st Bᴴ`, for the matrix unit `E_st`. -/
theorem mul_single_mul_conjTranspose_apply (B : Matrix N N ℂ) (s t a b : N) :
    (B * single s t (1 : ℂ) * Bᴴ) a b = B a s * star (B b t) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  · rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h
      exact absurd (Finset.mem_univ s) h
  · intro x _ hx
    have : (B * single s t (1 : ℂ)) a x = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [Ne.symm hx]
    rw [this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- The entries of `Bᴴ E_st B`, for the matrix unit `E_st`. -/
theorem conjTranspose_mul_single_mul_apply (B : Matrix N N ℂ) (s t a b : N) :
    (Bᴴ * single s t (1 : ℂ) * B) a b = star (B s a) * B t b := by
  have h := mul_single_mul_conjTranspose_apply Bᴴ s t a b
  rw [conjTranspose_conjTranspose] at h
  rw [h, conjTranspose_apply, conjTranspose_apply, star_star]

omit [Fintype N] in
/-- The matrix unit `E_st` is a complex combination of the two root vectors of the pair. -/
theorem suA_sub_smul_suS (s t : N) :
    suA s t - Complex.I • suS s t = (2 : ℂ) • single s t (1 : ℂ) := by
  rw [suA, suS, smul_smul, Complex.I_mul_I]
  module


/-- **A Lie algebra supported on its linked classes and normalised by an indecomposable unitary
matrix.**  Let `L` be a real subspace of matrices, closed under commutators, such that every
non-zero off-diagonal entry of a matrix of `L` sits at a place `(a, b)` whose two root vectors
lie in `L`.  Let `L` be stable under conjugation by a unitary matrix `B` and its adjoint, where
`B` is not a direct sum for any splitting of the indices: there are no sets `T` of columns,
neither empty nor everything, and `T'` of rows such that the entries of `B` vanish at the places
`(r, t)` with `t ∈ T`, `r ∉ T'` and at the places `(r, c)` with `r ∈ T'`, `c ∉ T`.

If `L` contains a matrix that is not a multiple of the identity, then the two root vectors of
every pair of distinct indices lie in `L`. -/
theorem linked_of_support (hL : LieClosed L)
    (hF : ∀ Y ∈ L, ∀ a b : N, Y a b ≠ 0 → a = b ∨ Linked L a b) {B : Matrix N N ℂ}
    (hBu : Bᴴ * B = 1) (hB : ∀ X ∈ L, B * X * Bᴴ ∈ L) (hB' : ∀ X ∈ L, Bᴴ * X * B ∈ L)
    (hind : ∀ T T' : Finset N, T.Nonempty → T ≠ Finset.univ →
      (∀ t ∈ T, ∀ r, r ∉ T' → B r t = 0) → (∀ r ∈ T', ∀ c, c ∉ T → B r c = 0) → False)
    {X : Matrix N N ℂ} (hX : X ∈ L) (hXs : ∀ c : ℂ, X ≠ c • (1 : Matrix N N ℂ)) (j k : N)
    (hjk : j ≠ k) : Linked L j k := by
  classical
  have hBu' : B * Bᴴ = 1 := mul_eq_one_comm.1 hBu
  -- the equivalence relation of being linked
  have rel_symm : ∀ a b : N, (a = b ∨ Linked L a b) → (b = a ∨ Linked L b a) := by
    rintro a b (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have rel_trans : ∀ a b c : N, (a = b ∨ Linked L a b) → (b = c ∨ Linked L b c) →
      (a = c ∨ Linked L a c) := by
    rintro a b c (rfl | h1) h2
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · by_cases hac : a = c
        · exact Or.inl hac
        · by_cases hab : a = b
          · subst hab
            exact Or.inr h2
          · by_cases hbc : b = c
            · subst hbc
              exact Or.inr h1
            · exact Or.inr (h1.trans hL hab hbc hac h2)
  -- the matrices of `L` have non-zero entries at linked places only
  have F1 : ∀ Y ∈ L, ∀ a b : N, Y a b ≠ 0 → (a = b ∨ Linked L a b) := hF
  -- the columns of `B` at two linked places have their non-zero entries in one class
  have K1 : ∀ s t : N, Linked L s t → ∀ a b : N, B a s ≠ 0 → B b t ≠ 0 →
      (a = b ∨ Linked L a b) := by
    intro s t hst a b ha hb
    have h1 : (B * suA s t * Bᴴ) a b - Complex.I * (B * suS s t * Bᴴ) a b =
        2 * (B a s * star (B b t)) := by
      have h2 : B * suA s t * Bᴴ - Complex.I • (B * suS s t * Bᴴ) =
          (2 : ℂ) • (B * single s t (1 : ℂ) * Bᴴ) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub,
          suA_sub_smul_suS, Matrix.mul_smul, Matrix.smul_mul]
      have h3 := congrFun (congrFun h2 a) b
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        mul_single_mul_conjTranspose_apply, smul_eq_mul, smul_eq_mul] at h3
      exact h3
    by_cases h0 : (B * suA s t * Bᴴ) a b = 0
    · refine F1 _ (hB _ hst.2) a b fun h0' => ?_
      rw [h0, h0', mul_zero, sub_zero] at h1
      exact mul_ne_zero two_ne_zero (mul_ne_zero ha (star_ne_zero.2 hb)) h1.symm
    · exact F1 _ (hB _ hst.1) a b h0
  -- the rows of `B` at two linked places have their non-zero entries in one class
  have K2 : ∀ s t : N, Linked L s t → ∀ a b : N, B s a ≠ 0 → B t b ≠ 0 →
      (a = b ∨ Linked L a b) := by
    intro s t hst a b ha hb
    have h1 : (Bᴴ * suA s t * B) a b - Complex.I * (Bᴴ * suS s t * B) a b =
        2 * (star (B s a) * B t b) := by
      have h2 : Bᴴ * suA s t * B - Complex.I • (Bᴴ * suS s t * B) =
          (2 : ℂ) • (Bᴴ * single s t (1 : ℂ) * B) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub,
          suA_sub_smul_suS, Matrix.mul_smul, Matrix.smul_mul]
      have h3 := congrFun (congrFun h2 a) b
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        conjTranspose_mul_single_mul_apply, smul_eq_mul, smul_eq_mul] at h3
      exact h3
    by_cases h0 : (Bᴴ * suA s t * B) a b = 0
    · refine F1 _ (hB' _ hst.2) a b fun h0' => ?_
      rw [h0, h0', mul_zero, sub_zero] at h1
      exact mul_ne_zero two_ne_zero (mul_ne_zero (star_ne_zero.2 ha) hb) h1.symm
    · exact F1 _ (hB' _ hst.1) a b h0
  -- the columns and the rows of `B` are not zero
  have hcol : ∀ t : N, ∃ r, B r t ≠ 0 := by
    intro t
    by_contra h
    push Not at h
    have h1 := congrFun (congrFun hBu t) t
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp [h] at h1
  have hrow : ∀ r : N, ∃ c, B r c ≠ 0 := by
    intro r
    by_contra h
    push Not at h
    have h1 := congrFun (congrFun hBu' r) r
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp [h] at h1
  by_contra hnl
  by_cases hex : ∃ j₁ k₁ : N, j₁ ≠ k₁ ∧ Linked L j₁ k₁
  · -- some pair is linked: the class of `j₁` is carried by `B` to one class
    obtain ⟨j₁, k₁, hjk₁, hl₁⟩ := hex
    obtain ⟨r, hr⟩ := hcol j₁
    obtain ⟨b₀, hb₀⟩ := hcol k₁
    have hT2 : (Finset.univ.filter fun t : N => j₁ = t ∨ Linked L j₁ t) ≠ Finset.univ := by
      intro h
      have hj : j₁ = j ∨ Linked L j₁ j := by
        have := Finset.mem_univ j
        rw [← h] at this
        exact (Finset.mem_filter.1 this).2
      have hk : j₁ = k ∨ Linked L j₁ k := by
        have := Finset.mem_univ k
        rw [← h] at this
        exact (Finset.mem_filter.1 this).2
      rcases rel_trans _ _ _ (rel_symm _ _ hj) hk with h | h
      · exact hjk h
      · exact hnl h
    have c1 : ∀ t ∈ Finset.univ.filter fun t : N => j₁ = t ∨ Linked L j₁ t, ∀ s : N,
        s ∉ (Finset.univ.filter fun s : N => r = s ∨ Linked L r s) → B s t = 0 := by
      intro t ht s hs
      by_contra hne
      apply hs
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.1 ht).2 with rfl | hlt
      · exact rel_trans _ _ _ (K1 j₁ k₁ hl₁ r b₀ hr hb₀) (rel_symm _ _ (K1 j₁ k₁ hl₁ s b₀ hne hb₀))
      · exact K1 j₁ t hlt r s hr hne
    refine hind _ _ ⟨j₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩⟩ hT2 c1 ?_
    by_cases hsing : ∃ s' : N, s' ≠ r ∧ Linked L r s'
    · obtain ⟨s', hs'r, hls'⟩ := hsing
      obtain ⟨c₀, hc₀⟩ := hrow s'
      intro s hs c hc
      by_contra hne
      apply hc
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.1 hs).2 with rfl | hlr
      · exact rel_trans _ _ _ (K2 r s' hls' j₁ c₀ hr hc₀) (rel_symm _ _ (K2 r s' hls' c c₀ hne hc₀))
      · exact K2 r s hlr j₁ c hr hne
    · -- the class of `r` is `{r}`: two columns of `B` would be proportional
      exfalso
      have hsupp : ∀ t : N, (j₁ = t ∨ Linked L j₁ t) → ∀ s : N, s ≠ r → B s t = 0 := by
        intro t ht s hsr
        refine c1 t (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩) s fun hs => ?_
        rcases (Finset.mem_filter.1 hs).2 with h | h
        · exact hsr h.symm
        · exact hsing ⟨s, hsr, h⟩
      have h1 := congrFun (congrFun hBu j₁) k₁
      rw [Matrix.mul_apply, Matrix.one_apply_ne hjk₁, Finset.sum_eq_single r] at h1
      · rw [conjTranspose_apply] at h1
        rcases mul_eq_zero.1 h1 with h2 | h2
        · exact hr (star_eq_zero.1 h2)
        · have h3 := congrFun (congrFun hBu k₁) k₁
          rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single r] at h3
          · rw [h2, mul_zero] at h3
            exact zero_ne_one h3
          · intro s _ hsr
            rw [hsupp k₁ (Or.inr hl₁) s hsr, mul_zero]
          · intro h
            exact absurd (Finset.mem_univ r) h
      · intro s _ hsr
        rw [hsupp k₁ (Or.inr hl₁) s hsr, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ r) h
  · -- no pair is linked: `L` consists of diagonal matrices
    have hdiag : ∀ Y ∈ L, ∀ a b : N, a ≠ b → Y a b = 0 := by
      intro Y hY a b hab
      by_contra h
      rcases hF Y hY a b h with h' | h'
      · exact hab h'
      · exact hex ⟨a, b, hab, h'⟩
    obtain ⟨a₀, ha₀⟩ : ∃ a, X a a ≠ X j j := by
      by_contra hall
      push Not at hall
      refine hXs (X j j) ?_
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [hall a]
      · simp [hdiag X hX a b hab, Matrix.one_apply_ne hab]
    have hY : B * X * Bᴴ ∈ L := hB X hX
    have hYB : B * X * Bᴴ * B = B * X := by
      rw [Matrix.mul_assoc, hBu, Matrix.mul_one]
    have key : ∀ r c : N, (B * X * Bᴴ) r r * B r c = B r c * X c c := by
      intro r c
      have h := congrFun (congrFun hYB r) c
      rw [Matrix.mul_apply, Finset.sum_eq_single r, Matrix.mul_apply (M := B) (N := X),
        Finset.sum_eq_single c] at h
      · exact h
      · intro s _ hsc
        rw [hdiag X hX s c hsc, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ c) h
      · intro s _ hsr
        rw [hdiag _ hY r s (Ne.symm hsr), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ r) h
    refine hind (Finset.univ.filter fun c : N => X c c = X j j)
      (Finset.univ.filter fun r : N => (B * X * Bᴴ) r r = X j j)
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩ ?_ ?_ ?_
    · intro h
      have := Finset.mem_univ a₀
      rw [← h] at this
      exact ha₀ (Finset.mem_filter.1 this).2
    · intro t ht r hr
      have h1 := key r t
      rw [(Finset.mem_filter.1 ht).2] at h1
      have h2 : ((B * X * Bᴴ) r r - X j j) * B r t = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have h4 : (B * X * Bᴴ) r r = X j j := sub_eq_zero.1 h3
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ r, h4⟩) hr
      · exact h3
    · intro r hr c hc
      have h1 := key r c
      rw [(Finset.mem_filter.1 hr).2] at h1
      have h2 : (X j j - X c c) * B r c = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have h4 : X c c = X j j := (sub_eq_zero.1 h3).symm
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ c, h4⟩) hc
      · exact h3

/-- **A Lie algebra of skew-Hermitian matrices normalised by a diagonal matrix with distinct
quotients and by an indecomposable unitary matrix.**  Let `L` be a real subspace of
skew-Hermitian matrices, closed under commutators, and stable under conjugation by

* the diagonal matrix with non-zero entries `d`, where the quotient `d j / d k` of two entries
  at distinct places determines the places, and
* a unitary matrix `B` and its adjoint, where `B` is not a direct sum for any splitting of the
  indices: there are no sets `T` of columns, neither empty nor everything, and `T'` of rows
  such that the entries of `B` vanish at the places `(r, t)` with `t ∈ T`, `r ∉ T'` and at the
  places `(r, c)` with `r ∈ T'`, `c ∉ T`.

If `L` contains a matrix that is not a multiple of the identity, then the two root vectors of
every pair of distinct indices lie in `L`; so `L` contains all traceless skew-Hermitian
matrices (`JonesRep.mem_of_linked`). -/
theorem linked_of_normalised (hL : LieClosed L) (hskew : ∀ X ∈ L, Xᴴ = -X) {d : N → ℂ}
    (hd : ∀ a, d a ≠ 0)
    (hratio : ∀ a b j k, j ≠ k → d a * d k = d j * d b → a = j ∧ b = k)
    (hS : ∀ X ∈ L, diagonal d * X * diagonal (fun a => (d a)⁻¹) ∈ L) {B : Matrix N N ℂ}
    (hBu : Bᴴ * B = 1) (hB : ∀ X ∈ L, B * X * Bᴴ ∈ L) (hB' : ∀ X ∈ L, Bᴴ * X * B ∈ L)
    (hind : ∀ T T' : Finset N, T.Nonempty → T ≠ Finset.univ →
      (∀ t ∈ T, ∀ r, r ∉ T' → B r t = 0) → (∀ r ∈ T', ∀ c, c ∉ T → B r c = 0) → False)
    {X : Matrix N N ℂ} (hX : X ∈ L) (hXs : ∀ c : ℂ, X ≠ c • (1 : Matrix N N ℂ)) (j k : N)
    (hjk : j ≠ k) : Linked L j k :=
  linked_of_support hL
    (fun Y hY a b h => by
      by_cases hab : a = b
      · exact Or.inl hab
      · exact Or.inr (linked_of_apply_ne_zero hskew hd hratio hS hY hab h))
    hBu hB hB' hind hX hXs j k hjk

/-- **The Lie algebra of traceless skew-Hermitian matrices from one seed.**  Under the
hypotheses of `JonesRep.linked_of_normalised`, a real Lie algebra `L` of skew-Hermitian matrices
that is normalised by the diagonal matrix with entries `d` and by the indecomposable unitary
matrix `B`, and that contains a matrix that is not a multiple of the identity, contains every
traceless skew-Hermitian matrix. -/
theorem mem_of_normalised (hL : LieClosed L) (hskew : ∀ X ∈ L, Xᴴ = -X) {d : N → ℂ}
    (hd : ∀ a, d a ≠ 0)
    (hratio : ∀ a b j k, j ≠ k → d a * d k = d j * d b → a = j ∧ b = k)
    (hS : ∀ X ∈ L, diagonal d * X * diagonal (fun a => (d a)⁻¹) ∈ L) {B : Matrix N N ℂ}
    (hBu : Bᴴ * B = 1) (hB : ∀ X ∈ L, B * X * Bᴴ ∈ L) (hB' : ∀ X ∈ L, Bᴴ * X * B ∈ L)
    (hind : ∀ T T' : Finset N, T.Nonempty → T ≠ Finset.univ →
      (∀ t ∈ T, ∀ r, r ∉ T' → B r t = 0) → (∀ r ∈ T', ∀ c, c ∉ T → B r c = 0) → False)
    {X : Matrix N N ℂ} (hX : X ∈ L) (hXs : ∀ c : ℂ, X ≠ c • (1 : Matrix N N ℂ))
    {W : Matrix N N ℂ} (hW : Wᴴ = -W) (htr : W.trace = 0) : W ∈ L :=
  mem_of_linked hL (T := Finset.univ)
    (fun j _ k _ hjk =>
      linked_of_normalised hL hskew hd hratio hS hBu hB hB' hind hX hXs j k hjk)
    hW htr fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩

end JonesRep
