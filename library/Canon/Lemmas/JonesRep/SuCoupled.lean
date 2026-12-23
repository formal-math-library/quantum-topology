import Canon.Lemmas.JonesRep.SuNormalised
import Canon.Lemmas.JonesRep.SpectralFilter

/-!
# Lie algebras normalised by a diagonal matrix with one coincidence of quotients

`JonesRep.linked_of_normalised` (in `SuNormalised.lean`) asks that the quotients `d j / d k` of
the diagonal entries at distinct places be pairwise distinct.  In the four-dimensional sector of
three cables of three strands at `r = 9` there is one coincidence, `d u / d a = d a / d r`.
This file proves the same conclusion for four indices `u`, `a`, `r`, `w` when the quotients are
distinct except possibly for that one coincidence.

The argument runs in the complex span `V` of the real Lie algebra `L`, which is stable under
commutators, adjoints and the conjugations that normalise `L`.

* `JonesRep.ratio_class_mem`: for `X` in `V` the part of `X` at the places `(p, q)` with
  `d p / d q = d j / d k` lies in `V`.
* `JonesRep.single_mem_of_coupled`: if a matrix `x E_ua + y E_ar` with `x y ≠ 0` lies in `V`,
  then `E_ua` and `E_ar` lie in `V`.  (If some matrix unit `E_pw`, `p ≠ w`, lies in `V`,
  commutators with it split the matrix; otherwise the basis vector `e_w` spans the only line
  of common eigenvectors of `V`, so the normalising matrix `B` and its adjoint preserve that
  line, against indecomposability.)
* `JonesRep.linked_of_normalised_of_coupled`, `JonesRep.mem_of_normalised_of_coupled`: the Lie
  algebra contains all traceless skew-Hermitian matrices.
-/

namespace JonesRep

open Matrix

variable {N : Type*} [Fintype N] [DecidableEq N]

section ComplexSpan

variable {L : Submodule ℝ (Matrix N N ℂ)}

/-- The complex span of a real Lie algebra of matrices is closed under commutators. -/
theorem span_bracket_mem (hL : LieClosed L) {X Y : Matrix N N ℂ}
    (hX : X ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)))
    (hY : Y ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ))) :
    X * Y - Y * X ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)) := by
  obtain ⟨X₁, h1, X₂, h2, rfl⟩ := exists_eq_add_I_smul_of_mem_span hX
  obtain ⟨Y₁, h3, Y₂, h4, rfl⟩ := exists_eq_add_I_smul_of_mem_span hY
  have e : (X₁ + Complex.I • X₂) * (Y₁ + Complex.I • Y₂) -
      (Y₁ + Complex.I • Y₂) * (X₁ + Complex.I • X₂) =
      (X₁ * Y₁ - Y₁ * X₁) + Complex.I • (X₁ * Y₂ - Y₂ * X₁) + Complex.I • (X₂ * Y₁ - Y₁ * X₂)
        + (-1 : ℂ) • (X₂ * Y₂ - Y₂ * X₂) := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    match_scalars <;>
      first | ring1 | linear_combination Complex.I_sq | linear_combination -Complex.I_sq
  rw [e]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.subset_span (hL _ h1 _ h3)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (hL _ h1 _ h4))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (hL _ h2 _ h3))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (hL _ h2 _ h4))

/-- A two-sided multiplication that preserves a real subspace of matrices preserves its complex
span. -/
theorem span_mul_mul_mem {U U' : Matrix N N ℂ} (h : ∀ X ∈ L, U * X * U' ∈ L)
    {X : Matrix N N ℂ} (hX : X ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ))) :
    U * X * U' ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)) := by
  obtain ⟨X₁, h1, X₂, h2, rfl⟩ := exists_eq_add_I_smul_of_mem_span hX
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  exact Submodule.add_mem _ (Submodule.subset_span (h _ h1))
    (Submodule.smul_mem _ _ (Submodule.subset_span (h _ h2)))

/-- The complex span of a real subspace of skew-Hermitian matrices is closed under adjoints. -/
theorem span_conjTranspose_mem (hskew : ∀ X ∈ L, Xᴴ = -X) {X : Matrix N N ℂ}
    (hX : X ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ))) :
    Xᴴ ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)) := by
  obtain ⟨X₁, h1, X₂, h2, rfl⟩ := exists_eq_add_I_smul_of_mem_span hX
  rw [conjTranspose_add, conjTranspose_smul, hskew _ h1, hskew _ h2]
  exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.subset_span h1))
    (Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.subset_span h2)))

/-- If a matrix unit lies in the complex span of a real subspace `L` of skew-Hermitian
matrices, the two root vectors of its pair of indices lie in `L`. -/
theorem linked_of_single_mem_span (hskew : ∀ X ∈ L, Xᴴ = -X) {j k : N}
    (h : single j k (1 : ℂ) ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ))) : Linked L j k := by
  have h' : single k j (1 : ℂ) ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)) := by
    have := span_conjTranspose_mem hskew h
    rwa [conjTranspose_single, star_one] at this
  refine ⟨mem_of_mem_span_of_star_eq_neg hskew ?_ (suA_conjTranspose j k),
    mem_of_mem_span_of_star_eq_neg hskew ?_ (suS_conjTranspose j k)⟩
  · rw [suA]
    exact Submodule.sub_mem _ h h'
  · rw [suS]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ h h')

end ComplexSpan

section Filter

variable {V : Submodule ℂ (Matrix N N ℂ)} {d : N → ℂ}

/-- Let a complex subspace `V` of matrices be stable under conjugation by the diagonal matrix
with entries `d`.  For every `X` in `V` and every polynomial `f`, the matrix with entries
`f (d p / d q) X p q` lies in `V`. -/
theorem eval_ratio_mul_mem (hS : ∀ X ∈ V, diagonal d * X * diagonal (fun x => (d x)⁻¹) ∈ V)
    {X : Matrix N N ℂ} (hX : X ∈ V) (f : Polynomial ℂ) :
    (Matrix.of fun p q => f.eval (d p * (d q)⁻¹) * X p q) ∈ V := by
  have e : (Matrix.of fun p q => f.eval (d p * (d q)⁻¹) * X p q) =
      ∑ m ∈ Finset.range (f.natDegree + 1),
        f.coeff m • (Matrix.of fun p q => (d p * (d q)⁻¹) ^ m * X p q) := by
    ext p q
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  rw [e]
  exact V.sum_mem fun m _ => V.smul_mem _ (diagonal_pow_conj_mem hS hX m)

/-- Let a complex subspace `V` of matrices be stable under conjugation by the diagonal matrix
with non-zero entries `d`.  For every `X` in `V` and every pair `j`, `k`, the part of `X` at
the places `(p, q)` with `d p / d q = d j / d k` lies in `V`. -/
theorem ratio_class_mem (hd : ∀ x, d x ≠ 0)
    (hS : ∀ X ∈ V, diagonal d * X * diagonal (fun x => (d x)⁻¹) ∈ V)
    {X : Matrix N N ℂ} (hX : X ∈ V) (j k : N) :
    (Matrix.of fun p q => if d p * d k = d j * d q then X p q else 0) ∈ V := by
  classical
  set R : Finset ℂ := Finset.univ.image fun p : N × N => d p.1 * (d p.2)⁻¹ with hR
  have hmem : ∀ p q, d p * (d q)⁻¹ ∈ R := fun p q =>
    Finset.mem_image.2 ⟨(p, q), Finset.mem_univ _, rfl⟩
  have h := eval_ratio_mul_mem hS hX (Lagrange.basis R id (d j * (d k)⁻¹))
  have e : (Matrix.of fun p q =>
      (Lagrange.basis R id (d j * (d k)⁻¹)).eval (d p * (d q)⁻¹) * X p q) =
      Matrix.of fun p q => if d p * d k = d j * d q then X p q else 0 := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply]
    split_ifs with hpq
    · have h1 : d p * (d q)⁻¹ = d j * (d k)⁻¹ := by
        field_simp [hd q, hd k]
        linear_combination hpq
      rw [h1]
      have := Lagrange.eval_basis_self (v := (id : ℂ → ℂ)) (Set.injOn_id _) (hmem j k)
      rw [id] at this
      rw [this, one_mul]
    · have hne : d j * (d k)⁻¹ ≠ d p * (d q)⁻¹ := by
        intro he
        apply hpq
        field_simp [hd k, hd q] at he
        linear_combination -he
      have := Lagrange.eval_basis_of_ne (v := (id : ℂ → ℂ)) hne (hmem p q)
      rw [id] at this
      rw [this, zero_mul]
  rw [← e]
  exact h

omit [Fintype N] in
/-- A matrix unit lies in a complex subspace that contains a matrix whose only non-zero entry
sits at its place. -/
theorem single_mem_of_support {M : Matrix N N ℂ} (hM : M ∈ V) {p q : N} (h : M p q ≠ 0)
    (hsupp : ∀ p' q', M p' q' ≠ 0 → p' = p ∧ q' = q) : single p q (1 : ℂ) ∈ V := by
  have e : (M p q)⁻¹ • M = single p q (1 : ℂ) := by
    ext p' q'
    rw [Matrix.smul_apply, single_apply, smul_eq_mul]
    split_ifs with h'
    · obtain ⟨rfl, rfl⟩ := h'
      exact inv_mul_cancel₀ h
    · have h0 : M p' q' = 0 := by
        by_contra hne
        obtain ⟨h1, h2⟩ := hsupp p' q' hne
        exact h' ⟨h1.symm, h2.symm⟩
      rw [h0, mul_zero]
  rw [← e]
  exact V.smul_mem _ hM

end Filter

section Coupled

variable {V : Submodule ℂ (Matrix N N ℂ)}

/-- **Splitting a coupled pair of root vectors.**  Let `V` be a complex subspace of matrices
indexed by four indices `u`, `a`, `r`, `w`, closed under commutators and adjoints and stable
under conjugation by a unitary matrix `B` that is not a direct sum for any splitting of the
indices, and by its adjoint.  Suppose that a non-zero entry at a place `(p, w)`, `p ≠ w`, of a
matrix of `V` puts the matrix unit `E_pw` into `V`.  If `V` contains a matrix
`x E_ua + y E_ar` with `x ≠ 0` and `y ≠ 0`, then `V` contains `E_ua` and `E_ar`. -/
theorem single_mem_of_coupled
    (hLie : ∀ X ∈ V, ∀ Y ∈ V, X * Y - Y * X ∈ V) (hH : ∀ X ∈ V, Xᴴ ∈ V)
    {u a r w : N} (hua : u ≠ a) (har : a ≠ r) (hur : u ≠ r) (hwu : w ≠ u) (hwa : w ≠ a)
    (hwr : w ≠ r) (huniv : ∀ x, x = u ∨ x = a ∨ x = r ∨ x = w)
    (hiso : ∀ X ∈ V, ∀ p, p ≠ w → X p w ≠ 0 → single p w (1 : ℂ) ∈ V)
    {B : Matrix N N ℂ} (hBu : Bᴴ * B = 1) (hB : ∀ X ∈ V, B * X * Bᴴ ∈ V)
    (hB' : ∀ X ∈ V, Bᴴ * X * B ∈ V)
    (hind : ∀ T T' : Finset N, T.Nonempty → T ≠ Finset.univ →
      (∀ t ∈ T, ∀ r, r ∉ T' → B r t = 0) → (∀ r ∈ T', ∀ c, c ∉ T → B r c = 0) → False)
    {M : Matrix N N ℂ} (hM : M ∈ V)
    (hsupp : ∀ p q, M p q ≠ 0 → (p = u ∧ q = a) ∨ (p = a ∧ q = r))
    (hx : M u a ≠ 0) (hy : M a r ≠ 0) :
    single u a (1 : ℂ) ∈ V ∧ single a r (1 : ℂ) ∈ V := by
  classical
  obtain ⟨x, hxdef⟩ : ∃ x, x = M u a := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y, y = M a r := ⟨_, rfl⟩
  rw [← hxdef] at hx
  rw [← hydef] at hy
  have hMeq : M = x • single u a (1 : ℂ) + y • single a r (1 : ℂ) := by
    ext p q
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, single_apply, single_apply,
      smul_eq_mul, smul_eq_mul]
    by_cases h1 : u = p ∧ a = q
    · rw [if_pos h1, if_neg (fun h => hua (h1.1.trans h.1.symm)), mul_one, mul_zero, add_zero,
        hxdef, h1.1, h1.2]
    · by_cases h2 : a = p ∧ r = q
      · rw [if_neg h1, if_pos h2, mul_zero, zero_add, mul_one, hydef, h2.1, h2.2]
      · rw [if_neg h1, if_neg h2, mul_zero, mul_zero, add_zero]
        by_contra hne
        rcases hsupp p q hne with h3 | h3
        · exact h1 ⟨h3.1.symm, h3.2.symm⟩
        · exact h2 ⟨h3.1.symm, h3.2.symm⟩
  -- the conclusion follows as soon as `E_aw` lies in `V`
  have key : single a w (1 : ℂ) ∈ V → single u a (1 : ℂ) ∈ V ∧ single a r (1 : ℂ) ∈ V := by
    intro haw
    have hwa' : single w a (1 : ℂ) ∈ V := by
      have := hH _ haw
      rwa [conjTranspose_single, star_one] at this
    have h1 : M * single a w (1 : ℂ) - single a w (1 : ℂ) * M = x • single u w (1 : ℂ) := by
      rw [hMeq]
      simp [add_mul, mul_add, har.symm, hwu, hwa]
    have huw : single u w (1 : ℂ) ∈ V := by
      have h2 := V.smul_mem x⁻¹ (hLie _ hM _ haw)
      rwa [h1, smul_smul, inv_mul_cancel₀ hx, one_smul] at h2
    have h3 : single u w (1 : ℂ) * single w a (1 : ℂ) - single w a (1 : ℂ) * single u w (1 : ℂ)
        = single u a (1 : ℂ) := by
      rw [single_mul_single_same, mul_one, single_mul_single_of_ne (h := hua.symm), sub_zero]
    have hua' : single u a (1 : ℂ) ∈ V := by
      rw [← h3]
      exact hLie _ huw _ hwa'
    refine ⟨hua', ?_⟩
    have h4 : single a r (1 : ℂ) = y⁻¹ • (M - x • single u a (1 : ℂ)) := by
      rw [hMeq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hy, one_smul]
    rw [h4]
    exact V.smul_mem _ (V.sub_mem hM (V.smul_mem _ hua'))
  by_cases hlink : ∃ p, p ≠ w ∧ single p w (1 : ℂ) ∈ V
  · obtain ⟨p, hpw, hp⟩ := hlink
    rcases huniv p with h | h | h | h
    · -- `E_uw` lies in `V`
      rw [h] at hp
      have hwu' : single w u (1 : ℂ) ∈ V := by
        have := hH _ hp
        rwa [conjTranspose_single, star_one] at this
      have h1 : single w u (1 : ℂ) * M - M * single w u (1 : ℂ) = x • single w a (1 : ℂ) := by
        rw [hMeq]
        simp [add_mul, mul_add, hua, hwa.symm, hwr.symm]
      have hwa' : single w a (1 : ℂ) ∈ V := by
        have h2 := V.smul_mem x⁻¹ (hLie _ hwu' _ hM)
        rwa [h1, smul_smul, inv_mul_cancel₀ hx, one_smul] at h2
      apply key
      have := hH _ hwa'
      rwa [conjTranspose_single, star_one] at this
    · rw [h] at hp
      exact key hp
    · -- `E_rw` lies in `V`
      rw [h] at hp
      have h1 : M * single r w (1 : ℂ) - single r w (1 : ℂ) * M = y • single a w (1 : ℂ) := by
        rw [hMeq]
        simp [add_mul, mul_add, har, hwu, hwa]
      apply key
      have h2 := V.smul_mem y⁻¹ (hLie _ hM _ hp)
      rwa [h1, smul_smul, inv_mul_cancel₀ hy, one_smul] at h2
    · exact absurd h hpw
  · -- no matrix unit `E_pw` lies in `V`: the column and the row `w` of `B` are supported at `w`
    exfalso
    push Not at hlink
    have hzero : ∀ X ∈ V, ∀ p, p ≠ w → X p w = 0 := by
      intro X hX p hp
      by_contra h
      exact hlink p hp (hiso X hX p hp h)
    have hC : ∀ G G' : Matrix N N ℂ, G * G' = 1 → (∀ X ∈ V, G' * X * G ∈ V) →
        ∀ p, p ≠ w → G p w = 0 := by
      intro G G' hGG' hG
      have eq : ∀ X ∈ V, ∀ p, (X * G) p w = G p w * (G' * X * G) w w := by
        intro X hX p
        have h1 : X * G = G * (G' * X * G) := by
          rw [← mul_assoc, ← mul_assoc, hGG', one_mul]
        rw [h1, Matrix.mul_apply, Finset.sum_eq_single w]
        · intro q _ hq
          rw [hzero _ (hG X hX) q hq, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ w) h
      have hMH : Mᴴ = star x • single a u (1 : ℂ) + star y • single r a (1 : ℂ) := by
        rw [hMeq, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_single,
          conjTranspose_single, star_one]
      obtain ⟨c₁, hc₁⟩ : ∃ c, c = (G' * M * G) w w := ⟨_, rfl⟩
      obtain ⟨c₂, hc₂⟩ : ∃ c, c = (G' * Mᴴ * G) w w := ⟨_, rfl⟩
      have e1 : ∀ p, (M * G) p w = G p w * c₁ := fun p => by
        rw [hc₁]
        exact eq M hM p
      have e2 : ∀ p, (Mᴴ * G) p w = G p w * c₂ := fun p => by
        rw [hc₂]
        exact eq Mᴴ (hH M hM) p
      have e1u := e1 u
      have e1a := e1 a
      have e1r := e1 r
      have e2a := e2 a
      rw [hMeq] at e1u e1a e1r
      rw [hMH] at e2a
      simp only [add_mul, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        single_mul_apply_same, single_mul_apply_of_ne _ _ _ _ _ hua, one_mul, mul_zero,
        add_zero] at e1u
      simp only [add_mul, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        single_mul_apply_same, single_mul_apply_of_ne _ _ _ _ _ hua.symm, one_mul, mul_zero,
        zero_add] at e1a
      simp only [add_mul, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        single_mul_apply_of_ne _ _ _ _ _ hur.symm, single_mul_apply_of_ne _ _ _ _ _ har.symm,
        mul_zero, add_zero] at e1r
      simp only [add_mul, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        single_mul_apply_same, single_mul_apply_of_ne _ _ _ _ _ har, one_mul, mul_zero,
        add_zero] at e2a
      -- `e1u : x * G a w = G u w * c₁`, `e1a : y * G r w = G a w * c₁`, `e1r : 0 = G r w * c₁`,
      -- `e2a : star x * G u w = G a w * c₂`
      have hGa : G a w = 0 ∧ G r w = 0 := by
        by_cases hc : c₁ = 0
        · rw [hc, mul_zero] at e1u e1a
          exact ⟨(mul_eq_zero.1 e1u).resolve_left hx, (mul_eq_zero.1 e1a).resolve_left hy⟩
        · have hr0 : G r w = 0 := (mul_eq_zero.1 e1r.symm).resolve_right hc
          rw [hr0, mul_zero] at e1a
          exact ⟨(mul_eq_zero.1 e1a.symm).resolve_right hc, hr0⟩
      have hGu : G u w = 0 := by
        rw [hGa.1, zero_mul] at e2a
        exact (mul_eq_zero.1 e2a).resolve_left (star_ne_zero.2 hx)
      intro p hp
      rcases huniv p with h | h | h | h
      · rw [h]
        exact hGu
      · rw [h]
        exact hGa.1
      · rw [h]
        exact hGa.2
      · exact absurd h hp
    have col := hC B Bᴴ (mul_eq_one_comm.1 hBu) hB'
    have row := hC Bᴴ B hBu hB
    refine hind {w} {w} ⟨w, Finset.mem_singleton_self w⟩ ?_ ?_ ?_
    · intro h
      have := Finset.mem_univ u
      rw [← h, Finset.mem_singleton] at this
      exact hwu this.symm
    · intro t ht p hp
      rw [Finset.mem_singleton] at ht hp
      rw [ht]
      exact col p hp
    · intro p hp c hc
      rw [Finset.mem_singleton] at hp hc
      rw [hp]
      have := row c hc
      rw [conjTranspose_apply] at this
      exact star_eq_zero.1 this

end Coupled

section Main

variable {L : Submodule ℝ (Matrix N N ℂ)}

/-- **A Lie algebra of skew-Hermitian matrices of size four normalised by a diagonal matrix
with one coincidence of quotients and by an indecomposable unitary matrix.**  Let the indices
be `u`, `a`, `r`, `w`, and let `L` be a real subspace of skew-Hermitian matrices, closed under
commutators, and stable under conjugation by

* the diagonal matrix with non-zero entries `d`, where the quotient `d j / d k` of two entries
  at distinct places determines the places, except that `d u / d a` and `d a / d r` may
  coincide, and
* a unitary matrix `B` and its adjoint, where `B` is not a direct sum for any splitting of the
  indices (as in `JonesRep.linked_of_normalised`).

If `L` contains a matrix that is not a multiple of the identity, then the two root vectors of
every pair of distinct indices lie in `L`. -/
theorem linked_of_normalised_of_coupled (hL : LieClosed L) (hskew : ∀ X ∈ L, Xᴴ = -X)
    {d : N → ℂ} (hd : ∀ x, d x ≠ 0) {u a r w : N} (hua : u ≠ a) (har : a ≠ r) (hur : u ≠ r)
    (hwu : w ≠ u) (hwa : w ≠ a) (hwr : w ≠ r) (huniv : ∀ x, x = u ∨ x = a ∨ x = r ∨ x = w)
    (hratio : ∀ p q j k, j ≠ k → d p * d k = d j * d q →
      (p = j ∧ q = k) ∨ (p = u ∧ q = a ∧ j = a ∧ k = r) ∨ (p = a ∧ q = r ∧ j = u ∧ k = a) ∨
        (p = a ∧ q = u ∧ j = r ∧ k = a) ∨ (p = r ∧ q = a ∧ j = a ∧ k = u))
    (hS : ∀ X ∈ L, diagonal d * X * diagonal (fun x => (d x)⁻¹) ∈ L) {B : Matrix N N ℂ}
    (hBu : Bᴴ * B = 1) (hB : ∀ X ∈ L, B * X * Bᴴ ∈ L) (hB' : ∀ X ∈ L, Bᴴ * X * B ∈ L)
    (hind : ∀ T T' : Finset N, T.Nonempty → T ≠ Finset.univ →
      (∀ t ∈ T, ∀ r, r ∉ T' → B r t = 0) → (∀ r ∈ T', ∀ c, c ∉ T → B r c = 0) → False)
    {X : Matrix N N ℂ} (hX : X ∈ L) (hXs : ∀ c : ℂ, X ≠ c • (1 : Matrix N N ℂ)) (j k : N)
    (hjk : j ≠ k) : Linked L j k := by
  -- the complex span of `L`
  have VLie : ∀ X ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)),
      ∀ Y ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)),
      X * Y - Y * X ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)) :=
    fun X hX Y hY => span_bracket_mem hL hX hY
  have VH : ∀ X ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)),
      Xᴴ ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)) :=
    fun X hX => span_conjTranspose_mem hskew hX
  have VS : ∀ X ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)),
      diagonal d * X * diagonal (fun x => (d x)⁻¹) ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)) :=
    fun X hX => span_mul_mul_mem hS hX
  have VB : ∀ X ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)),
      B * X * Bᴴ ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)) :=
    fun X hX => span_mul_mul_mem hB hX
  have VB' : ∀ X ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)),
      Bᴴ * X * B ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)) :=
    fun X hX => span_mul_mul_mem hB' hX
  -- the places other than the two coupled pairs
  have hisoV : ∀ Y ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)), ∀ p q, p ≠ q →
      ¬((p = u ∧ q = a) ∨ (p = a ∧ q = r) ∨ (p = a ∧ q = u) ∨ (p = r ∧ q = a)) → Y p q ≠ 0 →
      single p q (1 : ℂ) ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)) := by
    intro Y hY p q hpq hnc h
    refine single_mem_of_support (ratio_class_mem hd VS hY p q) (p := p) (q := q) ?_ ?_
    · rw [Matrix.of_apply, if_pos rfl]
      exact h
    · intro p' q' h'
      rw [Matrix.of_apply] at h'
      split_ifs at h' with hcl
      · rcases hratio p' q' p q hpq hcl with h1 | ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ |
          ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩
        · exact h1
        · exact absurd (Or.inr (Or.inl ⟨h3, h4⟩)) hnc
        · exact absurd (Or.inl ⟨h3, h4⟩) hnc
        · exact absurd (Or.inr (Or.inr (Or.inr ⟨h3, h4⟩))) hnc
        · exact absurd (Or.inr (Or.inr (Or.inl ⟨h3, h4⟩))) hnc
      · exact absurd rfl h'
  have hiso_w : ∀ X ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)), ∀ p, p ≠ w → X p w ≠ 0 →
      single p w (1 : ℂ) ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)) := by
    intro X hX p hp h
    refine hisoV X hX p w hp ?_ h
    rintro (⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩)
    · exact hwa h2
    · exact hwr h2
    · exact hwu h2
    · exact hwa h2
  -- the two coupled pairs
  have hcoup : ∀ Y ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)),
      (Y u a ≠ 0 → single u a (1 : ℂ) ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ))) ∧
      (Y a r ≠ 0 → single a r (1 : ℂ) ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ))) := by
    intro Y hY
    constructor
    · intro h
      have hM := ratio_class_mem hd VS hY u a
      obtain ⟨M, hMdef⟩ : ∃ M : Matrix N N ℂ,
          M = Matrix.of fun p q => if d p * d a = d u * d q then Y p q else 0 := ⟨_, rfl⟩
      rw [← hMdef] at hM
      have hMua : M u a ≠ 0 := by
        rw [hMdef, Matrix.of_apply, if_pos rfl]
        exact h
      have hsupp : ∀ p q, M p q ≠ 0 → (p = u ∧ q = a) ∨ (p = a ∧ q = r) := by
        intro p q h'
        rw [hMdef, Matrix.of_apply] at h'
        split_ifs at h' with hcl
        · rcases hratio p q u a hua hcl with h1 | ⟨-, -, h3, -⟩ | ⟨h1, h2, -, -⟩ |
            ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩
          · exact Or.inl h1
          · exact absurd h3 hua
          · exact Or.inr ⟨h1, h2⟩
          · exact absurd h3 hur
          · exact absurd h3 hua
        · exact absurd rfl h'
      by_cases hy : M a r = 0
      · refine single_mem_of_support hM hMua ?_
        intro p q h'
        rcases hsupp p q h' with h1 | h1
        · exact h1
        · rw [h1.1, h1.2] at h'
          exact absurd hy h'
      · exact (single_mem_of_coupled VLie VH hua har hur hwu hwa hwr huniv hiso_w hBu VB VB'
          hind hM hsupp hMua hy).1
    · intro h
      have hM := ratio_class_mem hd VS hY a r
      obtain ⟨M, hMdef⟩ : ∃ M : Matrix N N ℂ,
          M = Matrix.of fun p q => if d p * d r = d a * d q then Y p q else 0 := ⟨_, rfl⟩
      rw [← hMdef] at hM
      have hMar : M a r ≠ 0 := by
        rw [hMdef, Matrix.of_apply, if_pos rfl]
        exact h
      have hsupp : ∀ p q, M p q ≠ 0 → (p = u ∧ q = a) ∨ (p = a ∧ q = r) := by
        intro p q h'
        rw [hMdef, Matrix.of_apply] at h'
        split_ifs at h' with hcl
        · rcases hratio p q a r har hcl with h1 | ⟨h1, h2, -, -⟩ | ⟨-, -, h3, -⟩ |
            ⟨-, -, h3, -⟩ | ⟨-, -, -, h4⟩
          · exact Or.inr h1
          · exact Or.inl ⟨h1, h2⟩
          · exact absurd h3.symm hua
          · exact absurd h3 har
          · exact absurd h4.symm hur
        · exact absurd rfl h'
      by_cases hx : M u a = 0
      · refine single_mem_of_support hM hMar ?_
        intro p q h'
        rcases hsupp p q h' with h1 | h1
        · rw [h1.1, h1.2] at h'
          exact absurd hx h'
        · exact h1
      · exact (single_mem_of_coupled VLie VH hua har hur hwu hwa hwr huniv hiso_w hBu VB VB'
          hind hM hsupp hx hMar).2
  -- every matrix of `L` is supported on the linked classes
  refine linked_of_support hL ?_ hBu hB hB' hind hX hXs j k hjk
  intro Y hY p q h
  by_cases hpq : p = q
  · exact Or.inl hpq
  · right
    have hYV : Y ∈ Submodule.span ℂ (L : Set (Matrix N N ℂ)) := Submodule.subset_span hY
    by_cases h1 : p = u ∧ q = a
    · rw [h1.1, h1.2] at h ⊢
      exact linked_of_single_mem_span hskew ((hcoup Y hYV).1 h)
    by_cases h2 : p = a ∧ q = r
    · rw [h2.1, h2.2] at h ⊢
      exact linked_of_single_mem_span hskew ((hcoup Y hYV).2 h)
    by_cases h3 : p = a ∧ q = u
    · rw [h3.1, h3.2] at h ⊢
      have h' : Yᴴ u a ≠ 0 := by
        rw [conjTranspose_apply]
        exact star_ne_zero.2 h
      exact (linked_of_single_mem_span hskew ((hcoup Yᴴ (VH Y hYV)).1 h')).symm
    by_cases h4 : p = r ∧ q = a
    · rw [h4.1, h4.2] at h ⊢
      have h' : Yᴴ a r ≠ 0 := by
        rw [conjTranspose_apply]
        exact star_ne_zero.2 h
      exact (linked_of_single_mem_span hskew ((hcoup Yᴴ (VH Y hYV)).2 h')).symm
    refine linked_of_single_mem_span hskew (hisoV Y hYV p q hpq ?_ h)
    rintro (h5 | h5 | h5 | h5)
    · exact h1 h5
    · exact h2 h5
    · exact h3 h5
    · exact h4 h5

/-- **The Lie algebra of traceless skew-Hermitian matrices of size four from one seed.**  Under
the hypotheses of `JonesRep.linked_of_normalised_of_coupled`, the Lie algebra `L` contains
every traceless skew-Hermitian matrix. -/
theorem mem_of_normalised_of_coupled (hL : LieClosed L) (hskew : ∀ X ∈ L, Xᴴ = -X)
    {d : N → ℂ} (hd : ∀ x, d x ≠ 0) {u a r w : N} (hua : u ≠ a) (har : a ≠ r) (hur : u ≠ r)
    (hwu : w ≠ u) (hwa : w ≠ a) (hwr : w ≠ r) (huniv : ∀ x, x = u ∨ x = a ∨ x = r ∨ x = w)
    (hratio : ∀ p q j k, j ≠ k → d p * d k = d j * d q →
      (p = j ∧ q = k) ∨ (p = u ∧ q = a ∧ j = a ∧ k = r) ∨ (p = a ∧ q = r ∧ j = u ∧ k = a) ∨
        (p = a ∧ q = u ∧ j = r ∧ k = a) ∨ (p = r ∧ q = a ∧ j = a ∧ k = u))
    (hS : ∀ X ∈ L, diagonal d * X * diagonal (fun x => (d x)⁻¹) ∈ L) {B : Matrix N N ℂ}
    (hBu : Bᴴ * B = 1) (hB : ∀ X ∈ L, B * X * Bᴴ ∈ L) (hB' : ∀ X ∈ L, Bᴴ * X * B ∈ L)
    (hind : ∀ T T' : Finset N, T.Nonempty → T ≠ Finset.univ →
      (∀ t ∈ T, ∀ r, r ∉ T' → B r t = 0) → (∀ r ∈ T', ∀ c, c ∉ T → B r c = 0) → False)
    {X : Matrix N N ℂ} (hX : X ∈ L) (hXs : ∀ c : ℂ, X ≠ c • (1 : Matrix N N ℂ))
    {W : Matrix N N ℂ} (hW : Wᴴ = -W) (htr : W.trace = 0) : W ∈ L :=
  mem_of_linked hL (T := Finset.univ)
    (fun j _ k _ hjk =>
      linked_of_normalised_of_coupled hL hskew hd hua har hur hwu hwa hwr huniv hratio hS hBu hB
        hB' hind hX hXs j k hjk)
    hW htr fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩

end Main

end JonesRep
