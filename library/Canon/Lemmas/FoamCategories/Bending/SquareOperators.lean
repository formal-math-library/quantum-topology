import Canon.Lemmas.FoamCategories.Bending.BlockInvariance

/-!
# The operators of the bent square webs

In a foam category the webs `E F 1_(a,b)`, `F E 1_(a,b)` and `1_(a,b)` are the bent words
`E₁ E₂^(b) E₁^(a-1)`, `E₂^(b-1) E₁^(a) E₂` and `E₂^(b) E₁^(a)`. The strands of the first colour
carry the variables `x 0, …, x (a - 1)`, those of the second colour `y 0, …, y (b - 1)`; in the
first word `x 0` is split off, in the second `y 0`. This file gives the polynomial operators of
the sideways crossings, cups and caps between the three words and proves the relations of the
categorified quantum `sl₂` for them: the sideways crossing and the dotted caps, respectively
cups, form an invertible matrix.

## Main results

* `FoamCat.squareCross_squareBack`, `FoamCat.squareBack_squareCross`: the crossings of squares
  are inverse to each other where no caps or cups enter.
* `FoamCat.squareBack_squareCross_add_sum`, `FoamCat.squareCross_squareBack_add_sum`: the
  decompositions of the identity.
-/

open Polynomial

namespace FoamCat

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k]

/-- Symmetry in the variables `x 1, …, x (a - 1)` and in `y 0, …, y (b - 1)`. -/
structure IsSplitSymmetric (x y : ℕ → σ) (a b : ℕ) (f : MvPolynomial σ k) : Prop where
  left : ∀ i, 1 ≤ i → i + 1 < a → swapHom (x i) (x (i + 1)) f = f
  right : ∀ i, i + 1 < b → swapHom (y i) (y (i + 1)) f = f

/-- Symmetry in both blocks. -/
structure IsBlockSymmetric (x y : ℕ → σ) (a b : ℕ) (f : MvPolynomial σ k) : Prop where
  left : ∀ i, i + 1 < a → swapHom (x i) (x (i + 1)) f = f
  right : ∀ i, i + 1 < b → swapHom (y i) (y (i + 1)) f = f

/-- The sideways crossing from `E F` to `F E`: the strand `x 0` passes the strands `y 1, …` and
merges into the block of the first colour. -/
noncomputable def squareCross (x y : ℕ → σ) (a b : ℕ) (f : MvPolynomial σ k) :
    MvPolynomial σ k :=
  chain x (a - 1)
    ((∏ j ∈ Finset.range (b - 1), (MvPolynomial.X (y (j + 1)) - MvPolynomial.X (x 0))) * f)

/-- The sideways crossing from `F E` to `E F`: the strand `y 0` passes the strands `x 1, …` and
merges into the block of the second colour from the right. -/
noncomputable def squareBack (x y : ℕ → σ) (a b : ℕ) (g : MvPolynomial σ k) :
    MvPolynomial σ k :=
  (-1) ^ (b - 1) * chain y (b - 1)
    ((∏ i ∈ Finset.range (a - 1), (MvPolynomial.X (y 0) - MvPolynomial.X (x (i + 1)))) * g)

/-- The cap on `E F` with `n` dots. -/
noncomputable def squareCap (x y : ℕ → σ) (a b n : ℕ) (f : MvPolynomial σ k) : MvPolynomial σ k :=
  chain x (a - 1) (MvPolynomial.X (x 0) ^ n *
    (∏ j ∈ Finset.range b, (MvPolynomial.X (y j) - MvPolynomial.X (x 0))) * f)

/-- The cup into `E F` dual to the cap with `n` dots. -/
noncomputable def squareCup (x y : ℕ → σ) (a b n : ℕ) (c : MvPolynomial σ k) : MvPolynomial σ k :=
  (kernel (blockPoly x a /ₘ blockPoly y b) n).eval (MvPolynomial.X (x 0)) * c

/-- The cup into `F E` with `n` dots. -/
noncomputable def squareUnit (y : ℕ → σ) (n : ℕ) (c : MvPolynomial σ k) : MvPolynomial σ k :=
  MvPolynomial.X (y 0) ^ n * c

/-- The cap on `F E` dual to the cup with `n` dots. -/
noncomputable def squareCounit (x y : ℕ → σ) (a b n : ℕ) (g : MvPolynomial σ k) :
    MvPolynomial σ k :=
  (-1) ^ (b - 1) * chain y (b - 1)
    ((∏ i ∈ Finset.range a, (MvPolynomial.X (y 0) - MvPolynomial.X (x i))) *
      (kernel (blockPoly y b /ₘ blockPoly x a) n).eval (MvPolynomial.X (y 0)) * g)

variable {x y : ℕ → σ} {a b : ℕ}

omit [DecidableEq σ] in
/-- The value of the polynomial of a block. -/
theorem eval_blockPoly (v : ℕ → σ) (n : ℕ) (p : MvPolynomial σ k) :
    (blockPoly v n).eval p = ∏ i ∈ Finset.range n, (p - MvPolynomial.X (v i)) := by
  simp [blockPoly, eval_prod]

/-- A product of differences in the other order. -/
theorem prod_sub_comm {A : Type*} [CommRing A] (s : Finset ℕ) (f : ℕ → A) (c : A) :
    ∏ j ∈ s, (f j - c) = (-1) ^ s.card * ∏ j ∈ s, (c - f j) := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by ring

omit [DecidableEq σ] in
/-- A remainder has the same value at a root. -/
theorem eval_modByMonic_blockPoly {v : ℕ → σ} {n i : ℕ} (hi : i < n)
    (P : (MvPolynomial σ k)[X]) :
    (P %ₘ blockPoly v n).eval (MvPolynomial.X (v i)) = P.eval (MvPolynomial.X (v i)) := by
  rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, eval_blockPoly,
    Finset.prod_eq_zero (Finset.mem_range.2 hi) (sub_self _), zero_mul, sub_zero]

/-- A transfer evaluated, as one residue: the kernel at a point is the block polynomial without
that root. -/
theorem eval_transfer {A : Type*} [CommRing A] (F G P : A[X]) (c : A) :
    (transfer F G P).eval c = res F (P * (G /ₘ (X - C c))) := by
  rw [transfer_eq_sum_kernel, eval_finsetSum, ← sum_eval_kernel, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eval_mul, eval_C, ← C_mul_X_pow_eq_monomial,
    show P * (C ((kernel G l).eval c) * X ^ l) = (kernel G l).eval c • (P * X ^ l) by
      rw [smul_eq_C_mul]; ring, map_smul, smul_eq_mul, mul_comm]

/-- Chains merge a strand: values at the first variable become residues. -/
theorem chain_mul_eval (h : IsBlockPair x y a b) (ha : 0 < a) {P : (MvPolynomial σ k)[X]}
    (hP : IsSymmetricCoeff x y a b P) :
    chain x (a - 1) (P.eval (MvPolynomial.X (x 0))) = res (blockPoly x a) P := by
  rw [chain_eval x (a - 1) P (fun i hi j hj => h.left i (by omega) j (by omega))
    (fun i hi => hP.left i (by omega)), show a - 1 + 1 = a by omega]

/-- The crossing commutes with signs. -/
theorem squareCross_sign_mul (m : ℕ) (g : MvPolynomial σ k) :
    squareCross x y a b ((-1) ^ m * g) = (-1) ^ m * squareCross x y a b g := by
  rw [show ((-1 : MvPolynomial σ k) ^ m) = MvPolynomial.C ((-1) ^ m) by simp,
    ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul, squareCross, squareCross,
    mul_smul_comm, map_smul]

/-- The reverse crossing commutes with signs. -/
theorem squareBack_sign_mul (m : ℕ) (g : MvPolynomial σ k) :
    squareBack x y a b ((-1) ^ m * g) = (-1) ^ m * squareBack x y a b g := by
  rw [show ((-1 : MvPolynomial σ k) ^ m) = MvPolynomial.C ((-1) ^ m) by simp,
    ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul, squareBack, squareBack,
    mul_smul_comm, map_smul, mul_smul_comm]

section Values

variable (h : IsBlockPair x y a b) {P : (MvPolynomial σ k)[X]}
  (hP : IsSymmetricCoeff x y a b P)

include h hP

/-- The crossing of squares is the transfer between the blocks, up to a sign. -/
theorem squareCross_eval (ha : 0 < a) (hb : 0 < b) :
    squareCross x y a b (P.eval (MvPolynomial.X (x 0))) =
      (-1) ^ (b - 1) *
        (transfer (blockPoly x a) (blockPoly y b) P).eval (MvPolynomial.X (y 0)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hb)
  simp only [squareCross, Nat.succ_sub_one, prod_sub_comm, Finset.card_range]
  rw [eval_transfer, mul_assoc, show ((-1 : MvPolynomial σ k) ^ m) = MvPolynomial.C ((-1) ^ m) by
    simp, ← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul]
  congr 1
  have hq : (blockPoly (k := k) y (m + 1) /ₘ
      (X - Polynomial.C (MvPolynomial.X (y 0)))).eval (MvPolynomial.X (x 0)) =
        ∏ j ∈ Finset.range m, (MvPolynomial.X (x 0) - MvPolynomial.X (y (j + 1))) := by
    rw [blockPoly_div_first]
    simp [eval_prod]
  rw [← hq, ← eval_mul, mul_comm, chain_eval x (a - 1) _
    (fun i hi j hj => h.left i (by omega) j (by omega)) fun i hi => ?_,
    show a - 1 + 1 = a by omega]
  show (P * _).map (swapHom (x i) (x (i + 1))) = _
  rw [Polynomial.map_mul, hP.left i (by omega), map_divByMonic _ (monic_X_sub_C _),
    map_blockPoly_swap_other h (by omega), Polynomial.map_sub, map_X, map_C, swapHom_X,
    Equiv.swap_apply_of_ne_of_ne (fun e => h.disjoint i (by omega) 0 (by omega) e.symm)
      (fun e => h.disjoint (i + 1) (by omega) 0 (by omega) e.symm)]

/-- The reverse crossing of squares is the transfer the other way, with the same sign. -/
theorem squareBack_eval (ha : 0 < a) (hb : 0 < b) :
    squareBack x y a b (P.eval (MvPolynomial.X (y 0))) =
      (-1) ^ (b - 1) *
        (transfer (blockPoly y b) (blockPoly x a) P).eval (MvPolynomial.X (x 0)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 ha)
  rw [squareBack, Nat.succ_sub_one, eval_transfer]
  congr 1
  have hq : (blockPoly (k := k) x (m + 1) /ₘ
      (X - Polynomial.C (MvPolynomial.X (x 0)))).eval (MvPolynomial.X (y 0)) =
        ∏ i ∈ Finset.range m, (MvPolynomial.X (y 0) - MvPolynomial.X (x (i + 1))) := by
    rw [blockPoly_div_first]
    simp [eval_prod]
  rw [← hq, ← eval_mul, mul_comm, chain_eval y (b - 1) _
    (fun i hi j hj => h.right i (by omega) j (by omega)) fun i hi => ?_,
    show b - 1 + 1 = b by omega]
  show (P * _).map (swapHom (y i) (y (i + 1))) = _
  rw [Polynomial.map_mul, hP.right i (by omega), map_divByMonic _ (monic_X_sub_C _),
    map_blockPoly_swap_other h.symm (by omega), Polynomial.map_sub, map_X, map_C, swapHom_X,
    Equiv.swap_apply_of_ne_of_ne (fun e => h.disjoint 0 (by omega) i (by omega) e)
      (fun e => h.disjoint 0 (by omega) (i + 1) (by omega) e)]

/-- The dotted cap on `E F` is a residue. -/
theorem squareCap_eval (ha : 0 < a) (n : ℕ) :
    squareCap x y a b n (P.eval (MvPolynomial.X (x 0))) =
      (-1) ^ b * res (blockPoly x a) (P * (blockPoly y b * X ^ n)) := by
  rw [squareCap, prod_sub_comm, Finset.card_range, ← eval_blockPoly y b (MvPolynomial.X (x 0)),
    show MvPolynomial.X (x 0) ^ n * ((-1) ^ b * (blockPoly y b).eval (MvPolynomial.X (x 0))) *
      P.eval (MvPolynomial.X (x 0)) = (-1) ^ b *
        (P * (blockPoly y b * X ^ n)).eval (MvPolynomial.X (x 0)) by
      simp only [eval_mul, eval_pow, eval_X]; ring,
    show ((-1 : MvPolynomial σ k) ^ b) = MvPolynomial.C ((-1) ^ b) by simp,
    ← MvPolynomial.smul_eq_C_mul, map_smul,
    chain_mul_eval h ha (hP.mul ((IsSymmetricCoeff.blockPoly_right h).mul (.X_pow n)))]
  exact MvPolynomial.smul_eq_C_mul _ _

/-- The dual cap on `F E` is a residue. -/
theorem squareCounit_eval (hb : 0 < b) (n : ℕ) :
    squareCounit x y a b n (P.eval (MvPolynomial.X (y 0))) =
      (-1) ^ (b - 1) * res (blockPoly y b)
        (P * (blockPoly x a * kernel (blockPoly y b /ₘ blockPoly x a) n)) := by
  rw [squareCounit, ← eval_blockPoly x a (MvPolynomial.X (y 0))]
  congr 1
  rw [mul_comm, ← eval_mul, ← eval_mul, chain_mul_eval h.symm hb]
  refine hP.symm.mul ((IsSymmetricCoeff.blockPoly_right h.symm).mul ?_)
  exact ((IsSymmetricCoeff.blockPoly_left h.symm).divByMonic
    (IsSymmetricCoeff.blockPoly_right h.symm) (monic_blockPoly x a)).kernel n

end Values

section Relations

variable [Nontrivial k] (h : IsBlockPair x y a b)

include h

/-- If `b ≤ a`, the reverse crossing followed by the crossing is the identity on `F E`. -/
theorem squareCross_squareBack (hb : 0 < b) (hab : b ≤ a) {g : MvPolynomial σ k}
    (hg : IsSplitSymmetric y x b a g) : squareCross x y a b (squareBack x y a b g) = g := by
  obtain ⟨P, hP, rfl⟩ := exists_eval_eq y x b a hb h.symm g hg.left hg.right
  have hx := monic_blockPoly (k := k) x a
  have hy := monic_blockPoly (k := k) y b
  rw [squareBack_eval h hP.symm (by omega) hb, squareCross_sign_mul,
    squareCross_eval h (.transfer (.blockPoly_right h) (.blockPoly_left h) hP.symm hy hx)
      (by omega) hb,
    transfer_transfer_of_le hx hy (by rwa [natDegree_blockPoly, natDegree_blockPoly]),
    eval_modByMonic_blockPoly hb, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- If `a ≤ b`, the crossing followed by the reverse crossing is the identity on `E F`. -/
theorem squareBack_squareCross (ha : 0 < a) (hab : a ≤ b) {f : MvPolynomial σ k}
    (hf : IsSplitSymmetric x y a b f) : squareBack x y a b (squareCross x y a b f) = f := by
  obtain ⟨P, hP, rfl⟩ := exists_eval_eq x y a b ha h f hf.left hf.right
  have hx := monic_blockPoly (k := k) x a
  have hy := monic_blockPoly (k := k) y b
  rw [squareCross_eval h hP ha (by omega), squareBack_sign_mul,
    squareBack_eval h (.transfer (.blockPoly_left h) (.blockPoly_right h) hP hx hy) ha (by omega),
    transfer_transfer_of_le hy hx (by rwa [natDegree_blockPoly, natDegree_blockPoly]),
    eval_modByMonic_blockPoly ha, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- A dotted cap kills the image of the reverse crossing. -/
theorem squareCap_squareBack (hb : 0 < b) {n : ℕ} (hn : b + n < a) {g : MvPolynomial σ k}
    (hg : IsSplitSymmetric y x b a g) :
    squareCap x y a b n (squareBack x y a b g) = 0 := by
  obtain ⟨P, hP, rfl⟩ := exists_eval_eq y x b a hb h.symm g hg.left hg.right
  have hx := monic_blockPoly (k := k) x a
  have hy := monic_blockPoly (k := k) y b
  rw [squareBack_eval h hP.symm (by omega) hb,
    show ∀ m g, squareCap x y a b n ((-1) ^ m * g) = (-1) ^ m * squareCap x y a b n g from
      fun m g => by
        rw [show ((-1 : MvPolynomial σ k) ^ m) = MvPolynomial.C ((-1) ^ m) by simp,
          ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul, squareCap, squareCap,
          mul_smul_comm, map_smul],
    squareCap_eval h (.transfer (.blockPoly_right h) (.blockPoly_left h) hP.symm hy hx) (by omega),
    res_transfer_mul_mul_X_pow hx hy (by rwa [natDegree_blockPoly, natDegree_blockPoly]),
    mul_zero, mul_zero]

/-- The crossing kills the dual cups. -/
theorem squareCross_squareCup (hb : 0 < b) {n : ℕ} (hn : b + n < a) {c : MvPolynomial σ k}
    (hc : IsBlockSymmetric x y a b c) :
    squareCross x y a b (squareCup x y a b n c) = 0 := by
  have hx := monic_blockPoly (k := k) x a
  have hy := monic_blockPoly (k := k) y b
  have hk := natDegree_kernel_le (blockPoly (k := k) x a /ₘ blockPoly y b) n
  rw [natDegree_divByMonic _ hy, natDegree_blockPoly, natDegree_blockPoly] at hk
  have hs : IsSymmetricCoeff x y a b
      (kernel (blockPoly x a /ₘ blockPoly y b) n * Polynomial.C c) :=
    (((IsSymmetricCoeff.blockPoly_left h).divByMonic (.blockPoly_right h) hy).kernel n).mul
      (.C hc.left hc.right)
  have e : squareCup x y a b n c = (kernel (blockPoly x a /ₘ blockPoly y b) n *
      Polynomial.C c).eval (MvPolynomial.X (x 0)) := by rw [squareCup, eval_mul, eval_C]
  rw [e, squareCross_eval h hs (by omega) hb, transfer_eq_zero_of_natDegree_lt hx ?_,
    eval_zero, mul_zero]
  rw [natDegree_blockPoly, natDegree_blockPoly]
  have := natDegree_mul_C_le (kernel (blockPoly x a /ₘ blockPoly y b) n) c
  omega

/-- The dotted caps and the dual cups pair to the identity matrix, up to a sign. -/
theorem squareCap_squareCup {m n : ℕ} (hm : b + m < a) (hn : b + n < a) {c : MvPolynomial σ k}
    (hc : IsBlockSymmetric x y a b c) :
    squareCap x y a b m (squareCup x y a b n c) = (-1) ^ b * if m = n then c else 0 := by
  have hx := monic_blockPoly (k := k) x a
  have hy := monic_blockPoly (k := k) y b
  have hs : IsSymmetricCoeff x y a b
      (kernel (blockPoly x a /ₘ blockPoly y b) n * Polynomial.C c) :=
    (((IsSymmetricCoeff.blockPoly_left h).divByMonic (.blockPoly_right h) hy).kernel n).mul
      (.C hc.left hc.right)
  have e : squareCup x y a b n c = (kernel (blockPoly x a /ₘ blockPoly y b) n *
      Polynomial.C c).eval (MvPolynomial.X (x 0)) := by rw [squareCup, eval_mul, eval_C]
  rw [e, squareCap_eval h hs (by omega)]
  congr 1
  rw [mul_comm (kernel _ n), mul_assoc, ← smul_eq_C_mul, map_smul,
    res_kernel_div_mul hx hy (by rwa [natDegree_blockPoly, natDegree_blockPoly])
      (by rwa [natDegree_blockPoly, natDegree_blockPoly]), smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- If `b ≤ a`, the identity of `E F` decomposes through `F E` and the copies of the identity of
the weight. -/
theorem squareBack_squareCross_add_sum (hb : 0 < b) (hab : b ≤ a) {f : MvPolynomial σ k}
    (hf : IsSplitSymmetric x y a b f) :
    squareBack x y a b (squareCross x y a b f) +
        ∑ n ∈ Finset.range (a - b),
          (-1) ^ b * squareCup x y a b n (squareCap x y a b n f) = f := by
  obtain ⟨P, hP, rfl⟩ := exists_eval_eq x y a b (by omega) h f hf.left hf.right
  have hx := monic_blockPoly (k := k) x a
  have hy := monic_blockPoly (k := k) y b
  rw [squareCross_eval h hP (by omega) hb, squareBack_sign_mul,
    squareBack_eval h (.transfer (.blockPoly_left h) (.blockPoly_right h) hP hx hy) (by omega) hb,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have key := congrArg (Polynomial.eval (MvPolynomial.X (x 0))) (transfer_transfer_add_sum hx hy
    (by rwa [natDegree_blockPoly, natDegree_blockPoly]) P)
  rw [eval_modByMonic_blockPoly (by omega), eval_add, natDegree_blockPoly, natDegree_blockPoly,
    eval_finsetSum] at key
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun n _ => ?_)) key
  rw [squareCap_eval h hP (by omega), squareCup, eval_mul, eval_C, mul_left_comm _ ((-1) ^ b),
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_comm]

/-- A dotted cup is killed by the reverse crossing. -/
theorem squareBack_squareUnit (ha : 0 < a) {n : ℕ} (hn : a + n < b) {c : MvPolynomial σ k}
    (hc : IsBlockSymmetric x y a b c) : squareBack x y a b (squareUnit y n c) = 0 := by
  have hx := monic_blockPoly (k := k) x a
  have hy := monic_blockPoly (k := k) y b
  have hs : IsSymmetricCoeff x y a b (X ^ n * Polynomial.C c) :=
    (IsSymmetricCoeff.X_pow n).mul (.C hc.left hc.right)
  have e : squareUnit y n c = (X ^ n * Polynomial.C c).eval (MvPolynomial.X (y 0)) := by
    rw [squareUnit, eval_mul, eval_C, eval_pow, eval_X]
  rw [e, squareBack_eval h hs ha (by omega), transfer_eq_zero_of_natDegree_lt hy ?_, eval_zero,
    mul_zero]
  rw [natDegree_blockPoly, natDegree_blockPoly]
  have := natDegree_mul_C_le (X ^ n : (MvPolynomial σ k)[X]) c
  rw [natDegree_X_pow] at this
  omega

/-- The dual caps kill the image of the crossing. -/
theorem squareCounit_squareCross (ha : 0 < a) {n : ℕ} (hn : a + n < b) {f : MvPolynomial σ k}
    (hf : IsSplitSymmetric x y a b f) :
    squareCounit x y a b n (squareCross x y a b f) = 0 := by
  obtain ⟨P, hP, rfl⟩ := exists_eval_eq x y a b ha h f hf.left hf.right
  have hx := monic_blockPoly (k := k) x a
  have hy := monic_blockPoly (k := k) y b
  have hk := natDegree_kernel_le (blockPoly (k := k) y b /ₘ blockPoly x a) n
  rw [natDegree_divByMonic _ hx, natDegree_blockPoly, natDegree_blockPoly] at hk
  rw [squareCross_eval h hP ha (by omega),
    show ∀ m g, squareCounit x y a b n ((-1) ^ m * g) = (-1) ^ m * squareCounit x y a b n g from
      fun m g => by
        rw [show ((-1 : MvPolynomial σ k) ^ m) = MvPolynomial.C ((-1) ^ m) by simp,
          ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul, squareCounit, squareCounit,
          mul_smul_comm, map_smul, mul_smul_comm],
    squareCounit_eval h (.transfer (.blockPoly_left h) (.blockPoly_right h) hP hx hy) (by omega),
    res_transfer_mul hy, (modByMonic_eq_self_iff hy).2 (degree_lt_degree ?_),
    show P * (blockPoly x a * kernel (blockPoly y b /ₘ blockPoly x a) n) =
      blockPoly x a * (P * kernel (blockPoly y b /ₘ blockPoly x a) n) by ring,
    res_mul_self_left hx, mul_zero, mul_zero]
  refine lt_of_le_of_lt natDegree_mul_le ?_
  simp only [natDegree_blockPoly]
  omega

/-- The dual caps and the dotted cups pair to the identity matrix, up to a sign. -/
theorem squareCounit_squareUnit {m n : ℕ} (hm : a + m < b) (hn : a + n < b)
    {c : MvPolynomial σ k} (hc : IsBlockSymmetric x y a b c) :
    squareCounit x y a b n (squareUnit y m c) = (-1) ^ (b - 1) * if m = n then c else 0 := by
  have hx := monic_blockPoly (k := k) x a
  have hy := monic_blockPoly (k := k) y b
  have hs : IsSymmetricCoeff x y a b (X ^ m * Polynomial.C c) :=
    (IsSymmetricCoeff.X_pow m).mul (.C hc.left hc.right)
  have e : squareUnit y m c = (X ^ m * Polynomial.C c).eval (MvPolynomial.X (y 0)) := by
    rw [squareUnit, eval_mul, eval_C, eval_pow, eval_X]
  rw [e, squareCounit_eval h hs (by omega)]
  congr 1
  rw [mul_comm (X ^ m), mul_assoc, ← smul_eq_C_mul, map_smul,
    res_X_pow_mul_mul_kernel_div hy hx (by rwa [natDegree_blockPoly, natDegree_blockPoly])
      (by rwa [natDegree_blockPoly, natDegree_blockPoly]), smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- If `a ≤ b`, the identity of `F E` decomposes through `E F` and the copies of the identity of
the weight. -/
theorem squareCross_squareBack_add_sum (ha : 0 < a) (hab : a ≤ b) {g : MvPolynomial σ k}
    (hg : IsSplitSymmetric y x b a g) :
    squareCross x y a b (squareBack x y a b g) +
        ∑ n ∈ Finset.range (b - a),
          (-1) ^ (b - 1) * squareUnit y n (squareCounit x y a b n g) = g := by
  obtain ⟨P, hP, rfl⟩ := exists_eval_eq y x b a (by omega) h.symm g hg.left hg.right
  have hx := monic_blockPoly (k := k) x a
  have hy := monic_blockPoly (k := k) y b
  rw [squareBack_eval h hP.symm ha (by omega), squareCross_sign_mul,
    squareCross_eval h (.transfer (.blockPoly_right h) (.blockPoly_left h) hP.symm hy hx) ha
      (by omega),
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have key := congrArg (Polynomial.eval (MvPolynomial.X (y 0))) (transfer_transfer_add_sum' hy hx
    (by rwa [natDegree_blockPoly, natDegree_blockPoly]) P)
  rw [eval_modByMonic_blockPoly (by omega), eval_add, natDegree_blockPoly, natDegree_blockPoly,
    eval_finsetSum] at key
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun n _ => ?_)) key
  rw [squareCounit_eval h hP.symm (by omega), squareUnit, eval_monomial,
    mul_left_comm _ ((-1) ^ (b - 1)), ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul, mul_comm]

end Relations

end FoamCat
