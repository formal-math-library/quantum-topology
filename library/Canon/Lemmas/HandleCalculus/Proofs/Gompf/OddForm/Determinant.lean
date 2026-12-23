import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.NoncommRing

/-!
# The constant term of a determinant

A map of a free module of even rank that is linear over a quadratic extension `σ`, `c` has a matrix
in blocks `A`, `B`, `c • σ B`, `σ A`. Let it be hermitian, and hyperbolic modulo two. Then its
determinant is `1` modulo four. An additive map `C` that behaves like the constant term of a Laurent
polynomial modulo two has on the determinant a value that is found here modulo sixteen.

## Main definitions

* `HandleCalculus.Gompf.twistedBlocks`: the matrices in blocks.

## Main results

* `HandleCalculus.Gompf.two_dvd_trace_sq`: the trace of a square.
* `HandleCalculus.Gompf.four_dvd_trace_add`: the traces of the first two powers.
* `HandleCalculus.Gompf.constantTerm_det`: the determinant.
-/

open Matrix

namespace HandleCalculus.Gompf

/-- Modulo two a symmetric double sum is the sum over the diagonal. -/
theorem two_dvd_sum_sum_sub {n : Type*} [Fintype n] {f : n → n → ℤ} (hf : ∀ i j, f i j = f j i) :
    (2 : ℤ) ∣ (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  classical
  have h2 : (∑ i, ∑ j, (f i j : ZMod 2)) = ∑ i, (f i i : ZMod 2) := by
    rw [← Fintype.sum_prod_type' (f := fun i j => (f i j : ZMod 2)), ← Finset.univ_product_univ,
      ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
      Finset.sum_diag, add_eq_left]
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p hp _ h => ?_)
      (fun p hp => ?_) fun p _ => Prod.swap_swap p
    · rw [Prod.fst_swap, Prod.snd_swap, hf p.2, CharTwo.add_self_eq_zero]
    · exact (Finset.mem_offDiag.1 hp).2.2 (congrArg Prod.snd h)
    · rw [Finset.mem_offDiag] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  push_cast
  rw [h2, sub_self]

variable {S : Type*} [CommRing S] {n : Type*} {c : S} {σ : S →+* S}

/-- The block matrices of the maps that are linear over a quadratic extension. -/
def twistedBlocks (c : S) (σ : S →+* S) (p q : Matrix n n S) : Matrix (n ⊕ n) (n ⊕ n) S :=
  fromBlocks p q (c • q.map σ) (p.map σ)

/-- They are closed under multiplication. -/
theorem twistedBlocks_mul [Fintype n] (hσ : ∀ a, σ (σ a) = a) (hc : σ c = c)
    (p q p' q' : Matrix n n S) : twistedBlocks c σ p q * twistedBlocks c σ p' q' =
      twistedBlocks c σ (p * p' + c • (q * q'.map σ)) (p * q' + q * p'.map σ) := by
  have h : ∀ m : Matrix n n S, (m.map σ).map σ = m := fun m => ext fun i j => hσ _
  have hs : ∀ m : Matrix n n S, (c • m).map σ = c • m.map σ := fun m => ext fun i j => by
    simp [hc]
  rw [twistedBlocks, twistedBlocks, fromBlocks_multiply, twistedBlocks,
    Matrix.map_add _ (map_add σ), Matrix.map_add _ (map_add σ), Matrix.map_mul, Matrix.map_mul,
    hs, Matrix.map_mul, Matrix.map_mul, h, h, smul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  rw [add_comm (c • (q.map σ * p')), add_comm (c • (q.map σ * q'))]

/-- The trace of such a matrix. -/
theorem trace_twistedBlocks [Fintype n] (p q : Matrix n n S) :
    Matrix.trace (twistedBlocks c σ p q) = Matrix.trace p + σ (Matrix.trace p) := by
  simp [twistedBlocks, Matrix.trace, Fintype.sum_sum_type]

/-- The trace of the first block of a square. -/
theorem trace_sq_block [Fintype n] (p q : Matrix n n S) : Matrix.trace (p * p + c • (q * q.map σ)) =
    ∑ i, ∑ j, (p i j * p j i + c * (q i j * σ (q j i))) := by
  simp [Matrix.trace, mul_apply, Finset.sum_add_distrib, Finset.mul_sum]

section Constant

variable (hσ : ∀ a, σ (σ a) = a) (hσc : σ c = c) {C : S →+ ℤ} (hCσ : ∀ a, C (σ a) = C a)
include hσ hσc hCσ

/-- The terms of the trace of a square are symmetric. -/
theorem constant_symm (p q : Matrix n n S) (i j : n) :
    C (p i j * p j i + c * (q i j * σ (q j i))) = C (p j i * p i j + c * (q j i * σ (q i j))) := by
  have h : σ (c * (q i j * σ (q j i))) = c * (q j i * σ (q i j)) := by
    rw [map_mul, map_mul, hσ, hσc, mul_comm (σ _)]
  rw [map_add, map_add, mul_comm (p i j), ← hCσ (c * (q i j * _)), h]

variable (hsq : ∀ a, 2 ∣ C (a ^ 2) - C a) (hnorm : ∀ a, 2 ∣ C (c * (a * σ a)))
include hsq hnorm

/-- Squaring does not change the constant term of the trace modulo two. -/
theorem two_dvd_trace_sq [Fintype n] (p q : Matrix n n S) :
    2 ∣ C (Matrix.trace (p * p + c • (q * q.map σ))) - C (Matrix.trace p) := by
  have h1 := two_dvd_sum_sum_sub (constant_symm hσ hσc hCσ p q)
  have h2 : (2 : ℤ) ∣ ∑ i, (C (p i i * p i i + c * (q i i * σ (q i i))) - C (p i i)) :=
    Finset.dvd_sum fun i _ => by
      have h3 := dvd_add (hsq (p i i)) (hnorm (q i i))
      rwa [sq, ← add_sub_right_comm, ← map_add] at h3
  rw [Finset.sum_sub_distrib] at h2
  rw [trace_sq_block, Matrix.trace, map_sum, map_sum]
  simp only [map_sum, diag_apply]
  have h4 := dvd_add h1 h2
  rwa [sub_add_sub_cancel] at h4

variable {τ : S →+* S} (hτ : ∀ a, τ (τ a) = a) (hCτ : ∀ a, C (τ a) = C a)
  (hmul : ∀ a b, τ a = a → τ b = b → 2 ∣ C (a * b) - C a * C b)
  (htwist : ∀ a b, τ a = c * σ a → τ b = c * σ b → 2 ∣ C (a * τ b))
include hτ hCτ hmul htwist

/-- The traces of the first two powers of a hermitian matrix times a hyperbolic one. -/
theorem four_dvd_trace_add {ι : Type*} [Fintype ι] {P Q : Matrix (ι ⊕ ι) (ι ⊕ ι) S}
    (hP : ∀ i j, τ (P i j) = P j i) (hQ : ∀ i j, τ (Q i j) = c * σ (Q j i))
    {p q : Matrix (ι ⊕ ι) (ι ⊕ ι) S} (hp : p = P.submatrix id Sum.swap)
    (hq : q = Q.submatrix id Sum.swap) :
    4 ∣ C (Matrix.trace p) + C (Matrix.trace (p * p + c • (q * q.map σ))) -
      2 * ∑ i, C (P (.inl i) (.inl i)) * C (P (.inr i) (.inr i)) := by
  let F : ι ⊕ ι → ι ⊕ ι → ℤ := fun i j => C (p i j * p j i + c * (q i j * σ (q j i)))
  have hF : ∀ i j, F i j = F j i := constant_symm hσ hσc hCσ p q
  have hFs : ∀ i j, F i.swap j.swap = F i j := fun i j => by
    refine Eq.trans (congrArg C ?_) (hCτ _)
    have h : τ (c * (Q i j.swap * σ (Q j i.swap))) = c * (Q i.swap j * σ (Q j.swap i)) := by
      rw [mul_left_comm, map_mul, ← hQ, hτ, hQ, mul_right_comm, mul_assoc]
    simp only [hp, hq, submatrix_apply, id, Sum.swap_swap]
    rw [map_add, map_mul, hP, hP, h, mul_comm (P j.swap i)]
  have hx : ∀ i j, C (P i j) = C (P j i) := fun i j => by rw [← hP i j, hCτ]
  have h1 : (2 : ℤ) ∣ ∑ a, ∑ b, F (.inl a) (.inl b) - ∑ a, F (.inl a) (.inl a) :=
    two_dvd_sum_sum_sub fun a b => hF _ _
  have h2 : (2 : ℤ) ∣ ∑ a, ∑ b, F (.inl a) (.inr b) - ∑ a, F (.inl a) (.inr a) :=
    two_dvd_sum_sum_sub fun a b => by rw [hF, ← hFs]; rfl
  have h3 : (2 : ℤ) ∣ ∑ a, F (.inl a) (.inl a) - ∑ a, C (P (.inl a) (.inr a)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a _ => ?_
    have h := dvd_add (hsq (p (.inl a) (.inl a))) (hnorm (q (.inl a) (.inl a)))
    rw [sq, ← add_sub_right_comm, ← map_add] at h
    simpa [F, hp] using h
  have h4 : (2 : ℤ) ∣ ∑ a, F (.inl a) (.inr a) -
      ∑ a, C (P (.inl a) (.inl a)) * C (P (.inr a) (.inr a)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a _ => ?_
    have h := dvd_add (hmul _ _ (hP (.inl a) (.inl a)) (hP (.inr a) (.inr a)))
      (htwist _ _ (hQ (.inl a) (.inl a)) (hQ (.inr a) (.inr a)))
    rw [hQ, mul_left_comm, ← add_sub_right_comm, ← map_add] at h
    simpa [F, hp, hq] using h
  have h5 : C (Matrix.trace p) = 2 * ∑ a, C (P (.inl a) (.inr a)) := by
    simp [Matrix.trace, hp, Fintype.sum_sum_type, hx (.inr _), two_mul]
  have h6 : C (Matrix.trace (p * p + c • (q * q.map σ))) =
      2 * (∑ a, ∑ b, F (.inl a) (.inl b) + ∑ a, ∑ b, F (.inl a) (.inr b)) := by
    have h7 : ∀ a b, F (.inr a) (.inr b) = F (.inl a) (.inl b) := fun a b => hFs (.inl a) (.inl b)
    have h8 : ∀ a b, F (.inr a) (.inl b) = F (.inl a) (.inr b) := fun a b => hFs (.inl a) (.inr b)
    rw [trace_sq_block, map_sum]
    simp only [map_sum]
    change ∑ i, ∑ j, F i j = _
    simp only [Fintype.sum_sum_type, h7, h8, Finset.sum_add_distrib]
    ring
  rw [h5, h6]
  omega

end Constant

/-- The fourth power of `1 + 2 * X`. -/
theorem one_add_two_smul_pow [Fintype n] [DecidableEq n] (X : Matrix n n S) :
    (1 + (2 : S) • X) ^ 4 = 1 + (8 : S) • (X + 3 • X ^ 2 + 4 • X ^ 3 + 2 • X ^ 4) := by
  have h : ∀ (m : ℕ) (Y : Matrix n n S), (m : S) • Y = (m : Matrix n n S) * Y := fun m Y =>
    (Nat.cast_smul_eq_nsmul S m Y).trans (nsmul_eq_mul m Y)
  have h2 := h 2 X
  have h8 := h 8 (X + 3 • X ^ 2 + 4 • X ^ 3 + 2 • X ^ 4)
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at h2 h8
  rw [h2, h8]
  noncomm_ring

/-- **The constant term of the determinant.** -/
theorem constantTerm_det {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : S →+* S}
    (h2 : ∀ a : S, 2 * a = 0 → a = 0) (hσ : ∀ a, σ (σ a) = a) (hτ : ∀ a, τ (τ a) = a)
    (hσc : σ c = c) (hσ2 : ∀ a, 2 ∣ a + σ a) (C : S →+ ℤ) (h1 : C 1 = 1) (hCτ : ∀ a, C (τ a) = C a)
    (hCσ : ∀ a, C (σ a) = C a) (hsq : ∀ a, 2 ∣ C (a ^ 2) - C a)
    (hmul : ∀ a b, τ a = a → τ b = b → 2 ∣ C (a * b) - C a * C b)
    (hnorm : ∀ a, 2 ∣ C (c * (a * σ a)))
    (htwist : ∀ a b, τ a = c * σ a → τ b = c * σ b → 2 ∣ C (a * τ b))
    (A B : Matrix (ι ⊕ ι) (ι ⊕ ι) S) (k l : ι → S) (hA : ∀ i j, τ (A i j) = A j i)
    (hB : ∀ i j, τ (B i j) = c * σ (B j i)) (hk : ∀ i, A (.inl i) (.inl i) = 2 * k i)
    (hl : ∀ i, A (.inr i) (.inr i) = 2 * l i) (hAk : ∀ i j, 2 ∣ A (.inl i) (.inl j))
    (hAl : ∀ i j, 2 ∣ A (.inr i) (.inr j))
    (hAkl : ∀ i j, 2 ∣ A (.inl i) (.inr j) - if i = j then 1 else 0) (hB2 : ∀ i j, 2 ∣ B i j) :
    4 ∣ (fromBlocks A B (c • B.map σ) (A.map σ)).det - 1 ∧
      16 ∣ C (fromBlocks A B (c • B.map σ) (A.map σ)).det - 1 - 8 * ∑ i, C (k i) * C (l i) := by
  -- the hyperbolic part
  have hJ : ∀ i j, 2 ∣ A i j - if i = j.swap then 1 else 0 := by
    rintro (i | i) (j | j)
    · simpa using hAk i j
    · simpa using hAkl i j
    · obtain ⟨a, ha⟩ := hAkl j i
      refine ⟨τ a, ?_⟩
      rw [← hA, sub_eq_iff_eq_add.1 ha, map_add, map_mul, map_ofNat, apply_ite τ, map_one, map_zero]
      simp [eq_comm]
    · simpa using hAl i j
  choose P hP using hJ
  choose Q hQ using hB2
  have hcancel : ∀ a b : S, 2 * a = 2 * b → a = b := fun a b h =>
    sub_eq_zero.1 (h2 _ (by rw [mul_sub, h, sub_self]))
  have hPτ : ∀ i j, τ (P i j) = P j i := fun i j => hcancel _ _ <| by
    rw [← hP, ← map_ofNat τ 2, ← map_mul, ← hP, map_sub, hA, apply_ite τ, map_one, map_zero]
    refine congrArg (_ - ·) (if_congr ?_ rfl rfl)
    exact ⟨fun h => h ▸ (Sum.swap_swap j).symm, fun h => h ▸ (Sum.swap_swap i).symm⟩
  have hQτ : ∀ i j, τ (Q i j) = c * σ (Q j i) := fun i j => hcancel _ _ <| by
    rw [mul_left_comm, ← map_ofNat σ 2, ← map_mul, ← hQ, ← hB, hQ, map_mul, map_ofNat, map_ofNat]
  have hkP : ∀ i, P (.inl i) (.inl i) = k i := fun i => hcancel _ _ <| by
    rw [← hP, ← hk]
    simp
  have hlP : ∀ i, P (.inr i) (.inr i) = l i := fun i => hcancel _ _ <| by
    rw [← hP, ← hl]
    simp
  -- the matrix with its columns exchanged
  obtain ⟨p, hp⟩ : ∃ p, p = (of P).submatrix id Sum.swap := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (of Q).submatrix id Sum.swap := ⟨_, rfl⟩
  have hdet : (fromBlocks A B (c • B.map σ) (A.map σ)).det =
      (1 + (2 : S) • twistedBlocks c σ p q).det := by
    have h3 := det_permute' (Equiv.Perm.sumCongr (Equiv.sumComm ι ι) (Equiv.sumComm ι ι))
      (fromBlocks A B (c • B.map σ) (A.map σ))
    rw [Equiv.Perm.sign_sumCongr, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul] at h3
    rw [← h3]
    have hA' : ∀ i j, A i j.swap = (if i = j then 1 else 0) + 2 * P i j.swap := fun i j => by
      rw [← hP, Sum.swap_swap, add_sub_cancel]
    have hσ2' : σ 2 = 2 := map_ofNat σ 2
    refine congrArg det (ext ?_)
    rintro (i | i) (j | j)
    · simp [twistedBlocks, hp, hA', one_apply]
    · simp [twistedBlocks, hq, hQ]
    · simp [twistedBlocks, hq, hQ, mul_left_comm, hσ2']
    · simp [twistedBlocks, hp, hA', one_apply, apply_ite σ, hσ2']
  rw [hdet]
  obtain ⟨b, hb⟩ := hσ2 (Matrix.trace p)
  have h4 := det_one_add_smul 2 (twistedBlocks c σ p q)
  rw [trace_twistedBlocks, hb] at h4
  obtain ⟨E, hE⟩ : ∃ E, E = (det (1 + (Polynomial.X : Polynomial S) •
    (twistedBlocks c σ p q).map Polynomial.C)).divX.divX.eval 2 := ⟨_, rfl⟩
  rw [← hE] at h4
  obtain ⟨s, hs⟩ : ∃ s, (1 + (2 : S) • twistedBlocks c σ p q).det = 1 + 4 * s :=
    ⟨b + E, by rw [h4]; ring⟩
  rw [hs]
  refine ⟨⟨s, by ring⟩, ?_⟩
  -- the traces of the powers
  have hC : ∀ (m : ℕ) a, C (m * a) = m * C a := fun m a => by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have htr : ∀ u v : Matrix (ι ⊕ ι) (ι ⊕ ι) S, C (Matrix.trace (twistedBlocks c σ u v)) =
      2 * C (Matrix.trace u) := fun u v => by
    rw [trace_twistedBlocks, map_add, hCσ, two_mul]
  obtain ⟨p₂, hp₂⟩ : ∃ p₂, p₂ = p * p + c • (q * q.map σ) := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q₂, q₂ = p * q + q * p.map σ := ⟨_, rfl⟩
  have hX2 : twistedBlocks c σ p q ^ 2 = twistedBlocks c σ p₂ q₂ := by
    rw [sq, twistedBlocks_mul hσ hσc, hp₂, hq₂]
  have hX3 : twistedBlocks c σ p q ^ 3 =
      twistedBlocks c σ (p₂ * p + c • (q₂ * q.map σ)) (p₂ * q + q₂ * p.map σ) := by
    rw [pow_succ, hX2, twistedBlocks_mul hσ hσc]
  have hX4 : twistedBlocks c σ p q ^ 4 =
      twistedBlocks c σ (p₂ * p₂ + c • (q₂ * q₂.map σ)) (p₂ * q₂ + q₂ * p₂.map σ) := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hX2, sq, twistedBlocks_mul hσ hσc]
  have h5 := congrArg det (one_add_two_smul_pow (twistedBlocks c σ p q))
  rw [det_pow, hs, det_one_add_smul, trace_add, trace_add, trace_add, trace_smul, trace_smul,
    trace_smul, hX2, hX3, hX4] at h5
  have h6 := congrArg C h5
  have h7 := two_dvd_trace_sq hσ hσc hCσ hsq hnorm p₂ q₂
  have h8 := four_dvd_trace_add hσ hσc hCσ hsq hnorm hτ hCτ hmul htwist (P := of P) (Q := of Q)
    hPτ hQτ hp hq
  obtain ⟨E', hE'⟩ : ∃ E', E' = (det (1 + (Polynomial.X : Polynomial S) •
    (twistedBlocks c σ p q + 3 • twistedBlocks c σ p₂ q₂ +
      4 • twistedBlocks c σ (p₂ * p + c • (q₂ * q.map σ)) (p₂ * q + q₂ * p.map σ) +
        2 • twistedBlocks c σ (p₂ * p₂ + c • (q₂ * q₂.map σ)) (p₂ * q₂ + q₂ * p₂.map σ)).map
          Polynomial.C)).divX.divX.eval 8 := ⟨_, rfl⟩
  rw [← hE'] at h6
  have e1 : (1 + 4 * s) ^ 4 =
      1 + ((16 : ℕ) * s + ((96 : ℕ) * s ^ 2 + (256 : ℕ) * (s ^ 3 + s ^ 4))) := by
    push_cast
    ring
  have e2 : ∀ t₁ t₂ t₃ t₄ : S, 1 + (t₁ + 3 • t₂ + 4 • t₃ + 2 • t₄) * 8 + E' * 8 ^ 2 =
      1 + ((8 : ℕ) * (t₁ + ((3 : ℕ) * t₂ + ((4 : ℕ) * t₃ + (2 : ℕ) * t₄))) + (64 : ℕ) * E') :=
    fun t₁ t₂ t₃ t₄ => by
      simp only [nsmul_eq_mul]
      push_cast
      ring
  have e3 : 1 + 4 * s = 1 + (4 : ℕ) * s := by push_cast; rfl
  rw [e1, e2] at h6
  simp only [map_add, hC, htr] at h6
  rw [e3, map_add, hC, h1]
  have h9 := hsq s
  simp only [of_apply, hkP, hlP] at h8
  rw [← hp₂] at h8
  push_cast at h6 ⊢
  omega

end HandleCalculus.Gompf
