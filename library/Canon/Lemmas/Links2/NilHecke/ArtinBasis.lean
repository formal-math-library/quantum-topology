import Canon.Published2.NilHecke.Staircase
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Finset.Finsupp
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Polynomials as a module over the symmetric polynomials

The monomials `x_1^{b_1} ⋯ x_n^{b_n}` with `b_t ≤ n - t` are linearly independent over the symmetric
polynomials and span all polynomials, over every commutative ring.
-/

noncomputable section

open MvPolynomial

namespace Published2.NilHecke

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The difference of two variables is not a zero divisor. -/
theorem X_sub_X_mem_nonZeroDivisors {σ : Type*} {i j : σ} (h : i ≠ j) :
    (X i - X j : MvPolynomial σ R) ∈ nonZeroDivisors (MvPolynomial σ R) := by
  classical
  rw [mem_nonZeroDivisors_iff_right]
  intro p hp
  let φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := aeval (Function.update X i (X i + X j))
  let ψ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := aeval (Function.update X i (X i - X j))
  have hφi : φ (X i) = X i + X j := by simp [φ]
  have hψi : ψ (X i) = X i - X j := by simp [ψ]
  have hφ {t : σ} (ht : t ≠ i) : φ (X t) = X t := by simp [φ, ht]
  have hψ {t : σ} (ht : t ≠ i) : ψ (X t) = X t := by simp [ψ, ht]
  have hψφ : ψ.comp φ = AlgHom.id R _ := by
    refine algHom_ext fun t => ?_
    rcases eq_or_ne t i with rfl | ht
    · simp [hφi, hψi, hψ h.symm]
    · simp [hφ ht, hψ ht]
  have h0 : φ p * X i = 0 := by
    have := congrArg φ hp
    rwa [map_mul, map_sub, hφi, hφ h.symm, add_sub_cancel_right, map_zero] at this
  have h1 : φ p = 0 := isRegular_X.right.mul_right_eq_zero_iff.1 h0
  simpa [h1] using (AlgHom.congr_fun hψφ p).symm

/-- A polynomial of degree less than `r` with `r` roots, no difference of which is a zero divisor,
is zero. -/
theorem eq_zero_of_forall_sum_mul_pow_eq_zero {A : Type*} [CommRing A] {r : ℕ} {v a : Fin r → A}
    (hv : ∀ i j, i ≠ j → v i - v j ∈ nonZeroDivisors A) (h : ∀ i, ∑ j, a j * v i ^ (j : ℕ) = 0) :
    a = 0 := by
  have hdet : (Matrix.vandermonde v).det ∈ nonZeroDivisors A := by
    rw [Matrix.det_vandermonde]
    exact prod_mem fun i _ => prod_mem fun j hj => hv j i (Finset.mem_Ioi.1 hj).ne'
  have h0 : (Matrix.vandermonde v).mulVec a = 0 := funext fun i => by
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using h i
  have h1 : (Matrix.vandermonde v).det • a = 0 := by
    rw [← Matrix.one_mulVec ((Matrix.vandermonde v).det • a), Matrix.mulVec_smul,
      ← Matrix.smul_mulVec, ← Matrix.adjugate_mul, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  exact funext fun j => (mem_nonZeroDivisors_iff_left.1 hdet) _ (congrFun h1 j)

/-- The exponents `b` with `b_t < n - t` for all variables and `b_t = 0` for the first `m`. -/
def staircaseFrom (n m : ℕ) : Finset (Fin n →₀ ℕ) :=
  Finset.univ.finsupp fun t : Fin n => if (t : ℕ) < m then {0} else Finset.range (n - t)

theorem mem_staircaseFrom {m : ℕ} {b : Fin n →₀ ℕ} :
    b ∈ staircaseFrom n m ↔ ∀ t : Fin n, b t < n - t ∧ ((t : ℕ) < m → b t = 0) := by
  rw [staircaseFrom, Finset.mem_finsupp_iff, and_iff_right (Finset.subset_univ _)]
  refine forall_congr' fun t => ?_
  have := t.2
  split_ifs with h <;> simp [h]
  omega

/-- Independence of the staircase monomials in the variables from the `m`-th on, over the
polynomials that are symmetric in these variables. -/
theorem eq_zero_of_sum_staircaseFrom (m : ℕ) (hm : m ≤ n)
    (g : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R)
    (hg : ∀ b, ∀ σ : Equiv.Perm (Fin n), (∀ t : Fin n, (t : ℕ) < m → σ t = t) →
      rename σ (g b) = g b)
    (h : ∑ b ∈ staircaseFrom n m, g b * monomial b 1 = 0) :
    ∀ b ∈ staircaseFrom n m, g b = 0 := by
  induction hm using Nat.decreasingInduction generalizing g with
  | self =>
    have hs : staircaseFrom n n = {0} := by
      ext b
      rw [mem_staircaseFrom, Finset.mem_singleton, Finsupp.ext_iff]
      refine forall_congr' fun t => ?_
      have := t.2
      simp
      omega
    rw [hs] at h ⊢
    simpa using h
  | of_succ m hm ih =>
    let i : Fin n := ⟨m, hm⟩
    have key : ∀ b ∈ staircaseFrom n (m + 1),
        ∑ j ∈ Finset.range (n - m), g (b + Finsupp.single i j) * X i ^ j = 0 := by
      refine ih (fun b => ∑ j ∈ Finset.range (n - m), g (b + Finsupp.single i j) * X i ^ j)
        (fun b σ hσ => ?_) ?_
      · rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, rename_X, hσ i (Nat.lt_succ_self m),
          hg _ σ fun t ht => hσ t (ht.trans (Nat.lt_succ_self m))]
      · rw [← h]
        simp only [Finset.sum_mul]
        rw [Finset.sum_sigma']
        refine Finset.sum_bij' (fun x _ => x.1 + Finsupp.single i x.2)
          (fun b _ => ⟨b.erase i, b i⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨b, j⟩ hx
          simp only [Finset.mem_sigma, mem_staircaseFrom, Finset.mem_range] at hx
          rw [mem_staircaseFrom]
          intro t
          obtain ⟨h1, h2⟩ := hx.1 t
          rcases eq_or_ne t i with rfl | ht
          · simp [h2 (Nat.lt_succ_self m), i, hx.2]
          · simp [Finsupp.single_eq_of_ne ht, h1]
            exact fun h => h2 (by omega)
        · intro b hb
          rw [mem_staircaseFrom] at hb
          simp only [Finset.mem_sigma, mem_staircaseFrom, Finset.mem_range]
          refine ⟨fun t => ?_, (hb i).1⟩
          rcases eq_or_ne t i with rfl | ht
          · simp [i]; omega
          · rw [Finsupp.erase_ne ht]
            have : (t : ℕ) ≠ m := fun h => ht (Fin.ext h)
            exact ⟨(hb t).1, fun h => (hb t).2 (by omega)⟩
        · rintro ⟨b, j⟩ hx
          simp only [Finset.mem_sigma, mem_staircaseFrom] at hx
          have h0 : b i = 0 := (hx.1 i).2 (Nat.lt_succ_self m)
          simp [h0]
        · intro b _
          exact Finsupp.erase_add_single i b
        · rintro ⟨b, j⟩ _
          rw [monomial_add_single]
          ring
    intro b hb
    rw [mem_staircaseFrom] at hb
    have hb' : b.erase i ∈ staircaseFrom n (m + 1) := by
      rw [mem_staircaseFrom]
      intro t
      rcases eq_or_ne t i with rfl | ht
      · simp [i]; omega
      · rw [Finsupp.erase_ne ht]
        have : (t : ℕ) ≠ m := fun h => ht (Fin.ext h)
        exact ⟨(hb t).1, fun h => (hb t).2 (by omega)⟩
    have h0 := eq_zero_of_forall_sum_mul_pow_eq_zero
      (v := fun s : Fin (n - m) => (X ⟨m + s, by omega⟩ : MvPolynomial (Fin n) R))
      (a := fun j => g (b.erase i + Finsupp.single i (j : ℕ)))
      (fun s t hst => X_sub_X_mem_nonZeroDivisors (by simpa [Fin.ext_iff] using hst)) fun s => by
        have := congrArg (rename (Equiv.swap i ⟨m + s, by omega⟩)) (key _ hb')
        rw [map_sum, map_zero, Finset.sum_range] at this
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, rename_X, Equiv.swap_apply_left, hg]
        exact fun t ht => Equiv.swap_apply_of_ne_of_ne (by simp [i, Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)
    simpa [Finsupp.erase_add_single] using congrFun h0 ⟨b i, (hb i).1⟩

/-- If `(Y - a) q` has its coefficients in a subring that contains `a`, then so has `q`. -/
theorem coeff_mem_of_coeff_X_sub_C_mul_mem {A : Type*} [CommRing A] {T : Subring A} {a : A}
    (ha : a ∈ T) {q : Polynomial A}
    (h : ∀ j, ((Polynomial.X - Polynomial.C a) * q).coeff j ∈ T) (j : ℕ) : q.coeff j ∈ T := by
  have hq (i : ℕ) : q.coeff i =
      ((Polynomial.X - Polynomial.C a) * q).coeff (i + 1) + a * q.coeff (i + 1) := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    ring
  have key (d : ℕ) : ∀ i, q.natDegree < i + d → q.coeff i ∈ T := by
    induction d with
    | zero =>
      intro i hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hi)]
      exact T.zero_mem
    | succ d ih =>
      intro i hi
      rw [hq]
      exact T.add_mem (h _) (T.mul_mem ha (ih _ (by omega)))
  exact key (q.natDegree + 1) j (by omega)

/-- The polynomials in the first `m` variables with symmetric coefficients. -/
def symmetricAdjoin (R : Type*) [CommRing R] (n m : ℕ) :
    Subalgebra (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) :=
  Algebra.adjoin _ (X '' {t : Fin n | (t : ℕ) < m})

/-- The monic polynomial whose roots are the variables from the `m`-th on has coefficients in the
polynomials in the first `m` variables with symmetric coefficients. -/
theorem coeff_prod_X_sub_C_mem (m : ℕ) (hm : m ≤ n) (j : ℕ) :
    (∏ t ∈ Finset.univ.filter (fun t : Fin n => m ≤ (t : ℕ)), (Polynomial.X - Polynomial.C (X t : MvPolynomial (Fin n) R))).coeff
      j ∈ symmetricAdjoin R n m := by
  induction m generalizing j with
  | zero =>
    simp only [Nat.zero_le, Finset.filter_true]
    suffices h : (∏ t : Fin n, (Polynomial.X - Polynomial.C (X t : MvPolynomial (Fin n) R))).coeff
        j ∈ symmetricSubalgebra (Fin n) R from
      Subalgebra.algebraMap_mem (symmetricAdjoin R n 0) ⟨_, h⟩
    intro σ
    have h : Polynomial.map (rename σ : MvPolynomial (Fin n) R →ₐ[R] _).toRingHom
        (∏ t : Fin n, (Polynomial.X - Polynomial.C (X t : MvPolynomial (Fin n) R))) =
          ∏ t : Fin n, (Polynomial.X - Polynomial.C (X t)) := by
      rw [Polynomial.map_prod]
      refine Fintype.prod_equiv σ _ _ fun t => by simp
    simpa using congrArg (fun q => Polynomial.coeff q j) h
  | succ m ih =>
    have h : (∏ t ∈ Finset.univ.filter (fun t : Fin n => m ≤ (t : ℕ)),
        (Polynomial.X - Polynomial.C (X t : MvPolynomial (Fin n) R))) =
        (Polynomial.X - Polynomial.C (X ⟨m, hm⟩)) *
          ∏ t ∈ Finset.univ.filter (fun t : Fin n => m + 1 ≤ (t : ℕ)), (Polynomial.X - Polynomial.C (X t)) := by
      rw [← Finset.prod_insert (a := (⟨m, hm⟩ : Fin n))
        (f := fun t => Polynomial.X - Polynomial.C (X t : MvPolynomial (Fin n) R)) (by simp)]
      congr 1
      ext t
      simp [Fin.ext_iff]
      omega
    have hle : symmetricAdjoin R n m ≤ symmetricAdjoin R n (m + 1) :=
      Algebra.adjoin_mono (Set.image_mono fun t ht => Nat.lt_succ_of_lt ht)
    exact coeff_mem_of_coeff_X_sub_C_mul_mem (T := (symmetricAdjoin R n (m + 1)).toSubring)
      (Algebra.subset_adjoin ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩)
      (fun i => h ▸ hle (ih (by omega) i)) j

/-- A staircase monomial in the first `m` variables. -/
def IsStaircaseUpTo (n m : ℕ) (b : Fin n →₀ ℕ) : Prop :=
  ∀ t : Fin n, b t < n - t ∧ (m ≤ (t : ℕ) → b t = 0)

/-- The staircase monomials in the first `m` variables span the polynomials in these variables with
symmetric coefficients. -/
theorem mem_span_of_mem_symmetricAdjoin (m : ℕ) (hm : m ≤ n) {x : MvPolynomial (Fin n) R}
    (hx : x ∈ symmetricAdjoin R n m) :
    x ∈ Submodule.span (symmetricSubalgebra (Fin n) R)
      ((fun b => (monomial b 1 : MvPolynomial (Fin n) R)) '' {b | IsStaircaseUpTo n m b}) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim x 0]
    exact zero_mem _
  induction m generalizing x with
  | zero =>
    have h : symmetricAdjoin R n 0 = ⊥ := by simp [symmetricAdjoin]
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 (h ▸ hx)
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, fun t => by simp, by simp⟩)
  | succ m ih =>
    let i : Fin n := ⟨m, hm⟩
    set N := Submodule.span (symmetricSubalgebra (Fin n) R)
      ((fun b => (monomial b 1 : MvPolynomial (Fin n) R)) '' {b | IsStaircaseUpTo n (m + 1) b})
    have hC (y : MvPolynomial (Fin n) R) (hy : y ∈ symmetricAdjoin R n m) (j : ℕ) (hj : j < n - m) :
        y * X i ^ j ∈ N := by
      refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz => by
        rw [add_mul]; exact add_mem hy hz) (fun r y _ hy => by
        rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy) (ih (by omega) hy)
      rintro _ ⟨b, hb, rfl⟩
      refine Submodule.subset_span ⟨b + Finsupp.single i j, fun t => ?_, monomial_add_single⟩
      rcases eq_or_ne t i with rfl | ht
      · simp [(hb i).2 le_rfl, i, hj]
      · have : (t : ℕ) ≠ m := fun h => ht (Fin.ext h)
        simp [Finsupp.single_eq_of_ne ht, (hb t).1]
        exact fun h => (hb t).2 (by omega)
    suffices H : ∀ z ∈ N, x * z ∈ N by
      simpa using H 1 (Submodule.subset_span ⟨0, fun t => by simp, by simp⟩)
    have hX (t : Fin n) (ht : (t : ℕ) < m) :
        (X t : MvPolynomial (Fin n) R) ∈ symmetricAdjoin R n m :=
      Algebra.subset_adjoin ⟨t, ht, rfl⟩
    have hmon (b : Fin n →₀ ℕ) (hb : ∀ t : Fin n, m ≤ (t : ℕ) → b t = 0) :
        (monomial b 1 : MvPolynomial (Fin n) R) ∈ symmetricAdjoin R n m := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod]
      exact prod_mem fun t ht => pow_mem
        (hX t (not_le.1 fun h => Finsupp.mem_support_iff.1 ht (hb t h))) _
    have hgen (t : Fin n) (ht : (t : ℕ) < m + 1) (z) (hz : z ∈ N) : X t * z ∈ N := by
      refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz => by
        rw [mul_add]; exact add_mem hy hz) (fun r y _ hy => by
        rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy) hz
      rintro _ ⟨b, hb, rfl⟩
      have hb' : (monomial (b.erase i) 1 : MvPolynomial (Fin n) R) ∈ symmetricAdjoin R n m := by
        refine hmon _ fun t ht => ?_
        rcases eq_or_ne t i with rfl | hti
        · simp
        · have : (t : ℕ) ≠ m := fun h => hti (Fin.ext h)
          rw [Finsupp.erase_ne hti]
          exact (hb t).2 (by omega)
      have hbi := (hb i).1
      show X t * monomial b 1 ∈ N
      rw [← Finsupp.erase_add_single i b, monomial_add_single]
      rcases eq_or_ne t i with rfl | hti
      · rw [mul_left_comm, ← pow_succ']
        rcases Nat.lt_or_ge (b i + 1) (n - m) with h | h
        · exact hC _ hb' _ h
        have hi : b i + 1 = n - m := le_antisymm hbi h
        set q := ∏ t ∈ Finset.univ.filter (fun t : Fin n => m ≤ (t : ℕ)),
          (Polynomial.X - Polynomial.C (X t : MvPolynomial (Fin n) R)) with hq
        have hcard : q.natDegree = n - m := by
          have h : Finset.univ.filter (fun t : Fin n => m ≤ (t : ℕ)) = Finset.Ici i := by
            ext t
            simp [Fin.le_def, i]
          rw [hq, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, h, Fin.card_Ici]
        have hroot : q.eval (X i) = 0 := by
          rw [hq, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (i := i) (by simp [i]) (by simp)
        have hlead : q.coeff (n - m) = 1 := hcard ▸
          Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C _
        rw [Polynomial.eval_eq_sum_range, hcard, Finset.sum_range_succ, hlead, one_mul] at hroot
        rw [hi, eq_neg_of_add_eq_zero_right hroot, mul_neg, Finset.mul_sum]
        refine neg_mem (sum_mem fun j hj => ?_)
        rw [← mul_assoc]
        exact hC _ (mul_mem hb' (coeff_prod_X_sub_C_mem m (by omega) j)) j (Finset.mem_range.1 hj)
      · have : (t : ℕ) ≠ m := fun h => hti (Fin.ext h)
        rw [← mul_assoc]
        exact hC _ (mul_mem (hX t (by omega)) hb') _ hbi
    refine Algebra.adjoin_induction ?_ (fun r z hz => ?_) (fun x y _ _ hx hy z hz => ?_)
      (fun x y _ _ hx hy z hz => ?_) hx
    · rintro _ ⟨t, ht, rfl⟩
      exact hgen t ht
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ r hz
    · rw [add_mul]
      exact add_mem (hx z hz) (hy z hz)
    · rw [mul_assoc]
      exact hx _ (hy z hz)

theorem staircase_eq_coe (n : ℕ) : staircase n = staircaseFrom n 0 := by
  ext b
  rw [Finset.mem_coe, mem_staircaseFrom]
  refine forall_congr' fun t => ?_
  have := t.2
  simp
  omega

/-- There are `n!` staircase monomials in `n` variables. -/
theorem ncard_staircase (n : ℕ) : (staircase n).ncard = n.factorial := by
  rw [staircase_eq_coe, Set.ncard_coe_finset, staircaseFrom, Finset.card_finsupp]
  simp only [Nat.not_lt_zero, if_false, Finset.card_range]
  rw [Fin.prod_univ_eq_prod_range (fun t => n - t), ← Finset.prod_range_reflect,
    ← Finset.prod_range_add_one_eq_factorial]
  refine Finset.prod_congr rfl fun t ht => ?_
  have := Finset.mem_range.1 ht
  omega

/-- The staircase monomials are linearly independent over the symmetric polynomials. -/
theorem linearIndependent_staircase (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent (symmetricSubalgebra (Fin n) R)
      (fun b : staircase n => (monomial b.1 1 : MvPolynomial (Fin n) R)) := by
  change LinearIndepOn _ (fun b => (monomial b 1 : MvPolynomial (Fin n) R)) (staircase n)
  rw [staircase_eq_coe, linearIndepOn_finset_iff]
  intro f hf b hb
  have h : ∑ b ∈ staircaseFrom n 0, (f b : MvPolynomial (Fin n) R) * monomial b 1 = 0 := by
    rw [← hf]
    exact Finset.sum_congr rfl fun b _ => by rw [Subalgebra.smul_def, smul_eq_mul]
  exact Subtype.ext (eq_zero_of_sum_staircaseFrom 0 (Nat.zero_le n)
    (fun b => (f b : MvPolynomial (Fin n) R)) (fun b σ _ => (f b).2 σ) h b hb)

/-- The staircase monomials span the polynomials over the symmetric ones. -/
theorem top_le_span_staircase (R : Type*) [CommRing R] (n : ℕ) :
    ⊤ ≤ Submodule.span (symmetricSubalgebra (Fin n) R)
      (Set.range fun b : staircase n => (monomial b.1 1 : MvPolynomial (Fin n) R)) := by
  intro x _
  have hx : x ∈ symmetricAdjoin R n n := by
    induction x using MvPolynomial.induction_on with
    | C r => exact Subalgebra.algebraMap_mem _ (algebraMap R (symmetricSubalgebra (Fin n) R) r)
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | mul_X x t hx => exact mul_mem (hx trivial) (Algebra.subset_adjoin ⟨t, t.2, rfl⟩)
  refine Submodule.span_mono ?_ (mem_span_of_mem_symmetricAdjoin n le_rfl hx)
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨⟨b, fun t => Nat.le_sub_one_of_lt (hb t).1⟩, rfl⟩

end Published2.NilHecke
