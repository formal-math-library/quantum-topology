/-
Values of the exponential and the q-exponential in the h-adic topology, and tensor products of
matrix representations.
-/
import Canon.Hadic.Exp
import Canon.Hadic.Completion
import Canon.Lemmas.Hadic.ExpSeries
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Hadic.Linear
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Values of `Hadic.exp` and `Hadic.qExp`

* `Hadic.exp_zero`, `Hadic.qExp_zero`: the values at `0`.
* `Hadic.exp_eq_sum_range`: the exponential of a nilpotent element is the finite sum of its
  series, in any algebra.
* `Hadic.qExp_eq_sum_range`: a `q`-exponential whose terms vanish from an index on is the sum of
  the terms before it, in any algebra.
* `Hadic.qExp_eq_tsum`: the `q`-exponential is the chosen sum of its series.
* `Hadic.qExpTerm_eq_smul`, `Hadic.qExp_eq_tsum_smul`: at a base whose numbers `(m)_p!` are units
  of `k⟦X⟧`, the terms of the `q`-exponential are the multiples `(1 / (m)_p!) • x ^ m` by scalars
  of `k⟦X⟧`.
* `Hadic.isUnit_prod_sum_range_pow`: over a `ℚ`-algebra the numbers `(m)_p!` at a base with
  constant coefficient `1` are units of `k⟦X⟧`.
* `Hadic.commute_ringInverse_algebraMap`: the factors `1 / (m)_p!` of its terms are central.
* `Hadic.qExp_of_sq_eq_zero`, `Hadic.qExp_of_pow_three_eq_zero`: the `q`-exponential of an
  element of square zero or cube zero is the finite sum of its series.
* `Hadic.hasSum_qExp`: in a complete algebra the series of the `q`-exponential of a multiple of
  `h` converges to it.
* `Hadic.map_exp`, `Hadic.map_qExp`: algebra maps from a complete algebra to a separated one
  commute with the exponential and the `q`-exponential of a multiple of `h`;
  `Hadic.map_qExp_of_sq_eq_zero` and `Hadic.map_qExp_of_pow_three_eq_zero` are the values when
  `φ x` has square zero or cube zero.
* `Hadic.exp_eq_subst`: in the power series ring, the exponential of a series `b` without
  constant term is the exponential power series with `b` substituted for the variable.
* `Hadic.exp_diagonal`: the exponential of a diagonal matrix over `k⟦X⟧`.
* `Hadic.exp_add`: `exp (x + y) = exp x * exp y` for commuting multiples of `h` in a complete
  algebra; `Hadic.exp_smul_add`, `Hadic.isUnit_exp_smul`, `Hadic.map_exp_smul` are its forms for
  the elements `exp (h y)`.
* `Hadic.completedTensorMap_comp_id`, `Hadic.completedTensorMap_id_comp`: composites of the maps
  `f ⊗̂ id` and of the maps `id ⊗̂ g`.
* `Hadic.completion_mul_comm`: the completion of a commutative algebra is commutative.
* `Hadic.tensorRep`: two algebra maps `f : A → Mₘ(k⟦X⟧)` and `g : B → Mₙ(k⟦X⟧)` give an algebra
  map from the completed tensor product `A ⊗̂ B` to the matrices indexed by `m × n`, which sends
  `a ⊗̂ b` to the Kronecker product of `f a` and `g b`.  It evaluates elements of completed
  tensor products, such as universal R-matrices, in tests and counter-proofs.
-/

open PowerSeries TensorProduct

namespace Hadic

/-- The products `∏_{j < m} (1 + p + ⋯ + p ^ j)` at a power series `p` with constant
coefficient `1` over a `ℚ`-algebra are units: their constant coefficients are the
factorials. -/
theorem isUnit_prod_sum_range_pow {k : Type*} [CommRing k] [Algebra ℚ k] {p : k⟦X⟧}
    (hp : constantCoeff p = 1) (m : ℕ) :
    IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_prod, IsUnit.prod_iff]
  intro j _
  have h1 : constantCoeff (∑ l ∈ Finset.range (j + 1), p ^ l) =
      algebraMap ℚ k ((j + 1 : ℕ) : ℚ) := by
    rw [map_sum, map_natCast]
    simp only [map_pow, hp, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [h1]
  exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)).isUnit.map (algebraMap ℚ k)

variable (k : Type*) [CommRing k]

section Values

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The exponential of an element `x` with `x ^ N = 0` is the sum of the first `N` terms of its
series, in any algebra. -/
theorem exp_eq_sum_range [Algebra ℚ k] {x : A} {N : ℕ} (hx : x ^ N = 0) :
    exp k x = ∑ m ∈ Finset.range N,
      (C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧) • x ^ m :=
  tsum_eq_sum_range k N fun m hm => by rw [pow_eq_zero_of_le hm hx, smul_zero]

/-- The exponential of `0` is `1`, in any algebra. -/
theorem exp_zero [Algebra ℚ k] : exp k (0 : A) = 1 := by
  rw [exp_eq_sum_range k (pow_one (0 : A))]
  simp

/-- For a unit `f` of `k⟦X⟧`, multiplying by the inverse of the image of `f` in `A` is the
scalar multiplication by the inverse of `f`. -/
theorem ringInverse_algebraMap_mul {f : k⟦X⟧} (hf : IsUnit f) (a : A) :
    Ring.inverse (algebraMap k⟦X⟧ A f) * a = Ring.inverse f • a := by
  obtain ⟨u, rfl⟩ := hf
  have h1 : algebraMap k⟦X⟧ A (u : k⟦X⟧) =
      ((Units.map (algebraMap k⟦X⟧ A : k⟦X⟧ →* A) u : Aˣ) : A) := rfl
  rw [h1, Ring.inverse_unit, Ring.inverse_unit, Algebra.smul_def, ← map_inv]
  rfl

/-- When the number `(m)_p!` is a unit of `k⟦X⟧`, the term of index `m` of the `q`-exponential
at the base `p` is the multiple `(1 / (m)_p!) • x ^ m` of the power of `x` by a scalar of
`k⟦X⟧`: the inverse of the image of `(m)_p!` in `A` is the image of its inverse. -/
theorem qExpTerm_eq_smul (p : k⟦X⟧) {m : ℕ}
    (hp : IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) (x : A) :
    qExpTerm k p x m =
      Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l) • x ^ m :=
  ringInverse_algebraMap_mul k hp _

/-- The terms of the `q`-exponential of `x` vanish from the index `N` on when `x ^ N = 0`. -/
theorem qExpTerm_eq_zero_of_pow_eq_zero (p : k⟦X⟧) {x : A} {N m : ℕ} (hx : x ^ N = 0)
    (hm : N ≤ m) : qExpTerm k p x m = 0 := by
  rw [qExpTerm, ← Nat.sub_add_cancel hm, pow_add, hx, mul_zero, mul_zero]

/-- A `q`-exponential whose terms vanish from the index `N` on is the sum of its first `N`
terms, in any algebra. -/
theorem qExp_eq_sum_range (p : k⟦X⟧) {x : A} (N : ℕ)
    (h : ∀ m, N ≤ m → qExpTerm k p x m = 0) :
    qExp k p x = ∑ m ∈ Finset.range N, qExpTerm k p x m := by
  have hs : Function.support (qExpTerm k p x) ⊆ ↑(Finset.range N) := fun m hm => by
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hcon
    exact hm (h m (not_lt.1 hcon))
  rw [qExp, if_pos ((Finset.finite_toSet _).subset hs), finsum_eq_sum_of_support_subset _ hs]

/-- The `q`-exponential is the chosen sum of its series, whether the series has finitely many
terms other than `0` or not. -/
theorem qExp_eq_tsum (p : k⟦X⟧) (x : A) : qExp k p x = tsum k (qExpTerm k p x) := by
  unfold qExp
  split_ifs with h
  · exact (tsum_eq_finsum k h).symm
  · rfl

/-- When the numbers `(m)_p!` are units of `k⟦X⟧`, the `q`-exponential at the base `p` is the
chosen sum of the series of the multiples `(1 / (m)_p!) • x ^ m` of the powers of `x` by scalars
of `k⟦X⟧`. -/
theorem qExp_eq_tsum_smul (p : k⟦X⟧)
    (hp : ∀ m : ℕ, IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) (x : A) :
    qExp k p x = tsum k fun m : ℕ =>
      Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l) • x ^ m := by
  rw [qExp_eq_tsum]
  congr 1
  funext m
  exact qExpTerm_eq_smul k p (hp m) x

/-- The numbers `(m)_p!` are units as soon as the numbers `(n)_p = 1 + p + ⋯ + p^(n-1)`, `n ≥ 1`,
are. -/
theorem isUnit_prod_sum_range_pow_of_forall {R : Type*} [CommRing R] {p : R}
    (hp : ∀ n : ℕ, IsUnit (∑ l ∈ Finset.range (n + 1), p ^ l)) (m : ℕ) :
    IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l) :=
  IsUnit.prod_iff.2 fun j _ => hp j

/-- The inverse-or-zero of the image in `A` of a scalar commutes with every element of `A`: it
is the factor `1 / (m)_p!` of the terms of the `q`-exponential. -/
theorem commute_ringInverse_algebraMap (f : k⟦X⟧) (a : A) :
    Commute a (Ring.inverse (algebraMap k⟦X⟧ A f)) := by
  by_cases hf : IsUnit (algebraMap k⟦X⟧ A f)
  · obtain ⟨u, hu⟩ := hf
    rw [← hu, Ring.inverse_unit]
    refine Commute.units_inv_right ?_
    rw [hu]
    exact (Algebra.commutes f a).symm
  · rw [Ring.inverse_non_unit _ hf]
    exact Commute.zero_right a

/-- The `q`-exponential of `0` is `1` at every base, in any algebra. -/
theorem qExp_zero (p : k⟦X⟧) : qExp k p (0 : A) = 1 := by
  rw [qExp_eq_sum_range k p 1 fun m hm =>
    qExpTerm_eq_zero_of_pow_eq_zero k p (pow_one (0 : A)) hm]
  simp [qExpTerm]

/-- The `q`-exponential of an element of square zero is `1 + x`, in any algebra. -/
theorem qExp_of_sq_eq_zero (p : k⟦X⟧) {x : A} (hx : x ^ 2 = 0) : qExp k p x = 1 + x := by
  rw [qExp_eq_sum_range k p 2 fun m hm => qExpTerm_eq_zero_of_pow_eq_zero k p hx hm]
  simp [qExpTerm, Finset.sum_range_succ]

/-- The `q`-exponential of an element of cube zero is `1 + x + x² / (1 + p)`, in any algebra:
the number `(2)_p! = 1 + p` is inverted in `A`. -/
theorem qExp_of_pow_three_eq_zero (p : k⟦X⟧) {x : A} (hx : x ^ 3 = 0) :
    qExp k p x = 1 + x + Ring.inverse (algebraMap k⟦X⟧ A (1 + p)) * x ^ 2 := by
  rw [qExp_eq_sum_range k p 3 fun m hm => qExpTerm_eq_zero_of_pow_eq_zero k p hx hm]
  simp [qExpTerm, Finset.sum_range_succ, Finset.prod_range_succ]

/-- In a complete algebra, a family `m ↦ aₘ xᵐ` with coefficients `aₘ` in the algebra and `x` a
multiple of `h` is `0`-convergent. -/
theorem isZeroConvergent_mul_pow (a : ℕ → A) {x : A} (hx : ∃ y : A, x = (X : k⟦X⟧) • y) :
    IsZeroConvergent k fun m : ℕ => a m * x ^ m := by
  obtain ⟨y, rfl⟩ := hx
  rw [isZeroConvergent_iff]
  intro n
  refine ⟨Finset.range n, fun m hm => ?_⟩
  have hnm : n ≤ m := by simpa using hm
  refine ⟨(X : k⟦X⟧) ^ (m - n) • (a m * y ^ m), ?_⟩
  rw [smul_pow, mul_smul_comm, smul_smul, ← pow_add, Nat.add_sub_cancel' hnm]

/-- In a complete algebra, the series of the `q`-exponential of a multiple `x` of `h` has the
`q`-exponential as its sum. -/
theorem hasSum_qExp [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (p : k⟦X⟧) {x : A}
    (hx : ∃ y : A, x = (X : k⟦X⟧) • y) : HasSum k (qExpTerm k p x) (qExp k p x) := by
  rw [qExp_eq_tsum]
  exact (isZeroConvergent_mul_pow k _ hx).hasSum_tsum k

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

/-- An algebra map from a complete algebra to a separated one commutes with the exponential of
a multiple of `h`. -/
theorem map_exp [Algebra ℚ k] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] (φ : A →ₐ[k⟦X⟧] B) {x : A}
    (hx : ∃ y : A, x = (X : k⟦X⟧) • y) : φ (exp k x) = exp k (φ x) :=
  map_tsum_smul_pow k φ _ hx

/-- An algebra map from a complete algebra to a separated one commutes with the
`q`-exponential of a multiple of `h`, at a base whose numbers `(m)_p!` are units of `k⟦X⟧`. -/
theorem map_qExp [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] (φ : A →ₐ[k⟦X⟧] B) (p : k⟦X⟧)
    (hp : ∀ m : ℕ, IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) {x : A}
    (hx : ∃ y : A, x = (X : k⟦X⟧) • y) : φ (qExp k p x) = qExp k p (φ x) := by
  rw [qExp_eq_tsum_smul k p hp, qExp_eq_tsum_smul k p hp]
  exact map_tsum_smul_pow k φ _ hx

/-- An algebra map from a complete algebra to a separated one sends the `q`-exponential of a
multiple `x` of `h` whose image has square zero to `1 + φ x`, at every base: the terms of the
series from the second order on are multiples of `φ x ^ 2`. -/
theorem map_qExp_of_sq_eq_zero [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] (φ : A →ₐ[k⟦X⟧] B) (p : k⟦X⟧) {x : A}
    (hx : ∃ y : A, x = (X : k⟦X⟧) • y) (h : φ x ^ 2 = 0) : φ (qExp k p x) = 1 + φ x := by
  rw [← AlgHom.toLinearMap_apply, (hasSum_qExp k p hx).map_eq_sum_range k φ.toLinearMap 2
    fun m hm => by
      rw [AlgHom.toLinearMap_apply, qExpTerm, map_mul, map_pow, ← Nat.sub_add_cancel hm, pow_add,
        h, mul_zero, mul_zero]]
  simp [qExpTerm, Finset.sum_range_succ]

/-- An algebra map from a complete algebra to a separated one sends the `q`-exponential of a
multiple `x` of `h` whose image has cube zero to `1 + φ x + φ x ^ 2 / (1 + p)`, when `1 + p` is a
unit of `k⟦X⟧`. -/
theorem map_qExp_of_pow_three_eq_zero [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] (φ : A →ₐ[k⟦X⟧] B) (p : k⟦X⟧)
    (hp : IsUnit (1 + p)) {x : A} (hx : ∃ y : A, x = (X : k⟦X⟧) • y) (h : φ x ^ 3 = 0) :
    φ (qExp k p x) = 1 + φ x + Ring.inverse (1 + p) • φ x ^ 2 := by
  have h3 : φ (Ring.inverse (algebraMap k⟦X⟧ A (1 + p)) * x ^ 2) =
      Ring.inverse (1 + p) • φ x ^ 2 := by
    rw [ringInverse_algebraMap_mul k hp, map_smul, map_pow]
  rw [← AlgHom.toLinearMap_apply, (hasSum_qExp k p hx).map_eq_sum_range k φ.toLinearMap 3
    fun m hm => by
      rw [AlgHom.toLinearMap_apply, qExpTerm, map_mul, map_pow, ← Nat.sub_add_cancel hm, pow_add,
        h, mul_zero, mul_zero], ← h3]
  simp [qExpTerm, Finset.sum_range_succ, Finset.prod_range_succ]

end Values

section PowerSeriesRing

variable [Algebra ℚ k]

/-- In the power series ring, the exponential of a series without constant term is the
exponential power series with that series substituted for the variable. -/
theorem exp_eq_subst {b : k⟦X⟧} (hb : constantCoeff b = 0) :
    exp k b = (PowerSeries.exp k).subst b := by
  have h := hasSum_subst k (PowerSeries.exp k) hb
  simp only [coeff_exp, one_div] at h
  exact tsum_eq_of_hasSum k h

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exponential of a diagonal matrix whose entries have no constant term is the diagonal
matrix of the exponentials of the entries. -/
theorem exp_diagonal {d : n → k⟦X⟧} (hd : ∀ i, constantCoeff (d i) = 0) :
    exp k (Matrix.diagonal d) = Matrix.diagonal fun i => (PowerSeries.exp k).subst (d i) := by
  refine tsum_eq_of_hasSum k (hasSum_matrix k fun i j => ?_)
  by_cases hij : i = j
  · subst hij
    have h := hasSum_subst k (PowerSeries.exp k) (hd i)
    simp only [coeff_exp, one_div] at h
    simpa [Matrix.diagonal_pow, Matrix.smul_apply] using h
  · have h0 : (fun a : ℕ => ((C (algebraMap ℚ k (a.factorial : ℚ)⁻¹) : k⟦X⟧) •
        Matrix.diagonal d ^ a) i j) = 0 := by
      funext a
      simp [Matrix.diagonal_pow, Matrix.smul_apply, hij]
    rw [h0, Matrix.diagonal_apply_ne _ hij]
    exact hasSum_zero k

end PowerSeriesRing

section TensorRep

variable {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B] {m n : Type*}
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The tensor product of two matrix representations over `k⟦X⟧`, as a representation of the
completed tensor product of the two algebras by matrices indexed by pairs. -/
noncomputable def tensorRep (f : A →ₐ[k⟦X⟧] Matrix m m k⟦X⟧) (g : B →ₐ[k⟦X⟧] Matrix n n k⟦X⟧) :
    completedTensor k A B →ₐ[k⟦X⟧] Matrix (m × n) (m × n) k⟦X⟧ :=
  completionLift k
    (((Matrix.kroneckerAlgEquiv m n k⟦X⟧ :
      Matrix m m k⟦X⟧ ⊗[k⟦X⟧] Matrix n n k⟦X⟧ →ₐ[k⟦X⟧] Matrix (m × n) (m × n) k⟦X⟧)).comp
        (Algebra.TensorProduct.map f g))

open Kronecker in
/-- The tensor product of two matrix representations sends `a ⊗̂ b` to the Kronecker product of
the two matrices. -/
theorem tensorRep_tmul (f : A →ₐ[k⟦X⟧] Matrix m m k⟦X⟧) (g : B →ₐ[k⟦X⟧] Matrix n n k⟦X⟧)
    (a : A) (b : B) : tensorRep k f g (tmul k a b) = f a ⊗ₖ g b := by
  rw [tmul, tensorRep, completionLift_toCompletion]
  simp

end TensorRep

section Additivity

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The class modulo `hᴺ` of the sum of a power series in a multiple `x` of `h` is the sum of
its first `N` terms. -/
theorem mk_tsum_smul_pow [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (c : ℕ → k⟦X⟧) {x : A}
    (hx : ∃ y : A, x = (X : k⟦X⟧) • y) (N : ℕ) :
    Ideal.Quotient.mk (powIdeal k A N) (tsum k fun m : ℕ => c m • x ^ m) =
      ∑ m ∈ Finset.range N, c m • Ideal.Quotient.mk (powIdeal k A N) x ^ m := by
  classical
  obtain ⟨F, hF⟩ := hasSum_tsum_smul_pow k c hx N
  obtain ⟨w, hw⟩ := hF (F ∪ Finset.range N) Finset.subset_union_left
  have h0 : ∀ m : ℕ, N ≤ m → Ideal.Quotient.mk (powIdeal k A N) x ^ m = 0 := by
    intro m hm
    obtain ⟨y, rfl⟩ := hx
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_powIdeal]
    refine ⟨(X : k⟦X⟧) ^ (m - N) • y ^ m, ?_⟩
    rw [smul_pow, smul_smul, ← pow_add, Nat.add_sub_cancel' hm]
  have h1 : Ideal.Quotient.mk (powIdeal k A N) (tsum k fun m : ℕ => c m • x ^ m) =
      Ideal.Quotient.mk (powIdeal k A N) (∑ m ∈ F ∪ Finset.range N, c m • x ^ m) :=
    Ideal.Quotient.eq.2 ((mem_powIdeal k A).2 ⟨w, hw.symm⟩)
  have hpt : ∀ m : ℕ, Ideal.Quotient.mk (powIdeal k A N) (c m • x ^ m) =
      c m • Ideal.Quotient.mk (powIdeal k A N) x ^ m := fun m =>
    (map_smul (Ideal.Quotient.mkₐ k⟦X⟧ (powIdeal k A N)) (c m) (x ^ m)).trans
      (congrArg (c m • ·) (map_pow (Ideal.Quotient.mk (powIdeal k A N)) x m))
  rw [h1, map_sum]
  refine (Finset.sum_congr rfl fun m _ => hpt m).trans
    (Finset.sum_subset Finset.subset_union_right fun m _ hm => ?_).symm
  rw [h0 m (by simpa using hm), smul_zero]

variable [Algebra ℚ k]

/-- The exponential of a sum of two commuting multiples of `h` is the product of their
exponentials, in a separated and complete algebra: modulo each `hᴺ` the two elements are
nilpotent and the exponentials are finite sums. -/
theorem exp_add [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {x y : A}
    (hx : ∃ x' : A, x = (X : k⟦X⟧) • x') (hy : ∃ y' : A, y = (X : k⟦X⟧) • y')
    (hxy : Commute x y) : exp k (x + y) = exp k x * exp k y := by
  rw [← sub_eq_zero]
  refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun N => ?_
  suffices h : Ideal.Quotient.mk (powIdeal k A N) (exp k (x + y)) =
      Ideal.Quotient.mk (powIdeal k A N) (exp k x * exp k y) by
    obtain ⟨w, hw⟩ := (mem_powIdeal k A).1 (Ideal.Quotient.eq.1 h)
    exact ⟨w, hw.symm⟩
  let _ : Module ℚ (A ⧸ powIdeal k A N) := Module.compHom _ (algebraMap ℚ k⟦X⟧)
  have hnil : ∀ {z : A}, (∃ z' : A, z = (X : k⟦X⟧) • z') →
      Ideal.Quotient.mk (powIdeal k A N) z ^ N = 0 := by
    rintro z ⟨z', rfl⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_powIdeal]
    exact ⟨z' ^ N, (smul_pow _ _ _).symm⟩
  have key : ∀ {z : A}, (∃ z' : A, z = (X : k⟦X⟧) • z') →
      Ideal.Quotient.mk (powIdeal k A N) (exp k z) =
        IsNilpotent.exp (Ideal.Quotient.mk (powIdeal k A N) z) := by
    intro z hz
    rw [IsNilpotent.exp_eq_sum (hnil hz), exp, mk_tsum_smul_pow k _ hz N]
    exact Finset.sum_congr rfl fun m _ => congrArg
      (· • Ideal.Quotient.mk (powIdeal k A N) z ^ m)
      (PowerSeries.algebraMap_apply (r := ((m.factorial : ℚ)⁻¹ : ℚ))).symm
  have hxy' : ∃ z' : A, x + y = (X : k⟦X⟧) • z' := by
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', (smul_add _ _ _).symm⟩
  rw [key hxy', map_add, IsNilpotent.exp_add_of_commute (hxy.map _) ⟨N, hnil hx⟩ ⟨N, hnil hy⟩,
    map_mul, key hx, key hy]

/-- `exp (h (y + z)) = exp (h y) * exp (h z)` for commuting `y` and `z` in a separated and
complete algebra. -/
theorem exp_smul_add [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {y z : A}
    (hyz : Commute y z) :
    exp k ((X : k⟦X⟧) • (y + z)) = exp k ((X : k⟦X⟧) • y) * exp k ((X : k⟦X⟧) • z) :=
  (congrArg (exp k) (smul_add (X : k⟦X⟧) y z)).trans
    (exp_add k ⟨y, rfl⟩ ⟨z, rfl⟩ ((hyz.smul_left _).smul_right _))

/-- `exp (h y)` is invertible in a separated and complete algebra, with inverse `exp (- h y)`. -/
theorem isUnit_exp_smul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (y : A) :
    IsUnit (exp k ((X : k⟦X⟧) • y)) := by
  have h1 : exp k ((X : k⟦X⟧) • y) * exp k ((X : k⟦X⟧) • -y) = 1 :=
    (exp_smul_add k (Commute.neg_right (Commute.refl y))).symm.trans
      ((congrArg (fun t => exp k ((X : k⟦X⟧) • t)) (add_neg_cancel y)).trans
        ((congrArg (exp k) (smul_zero _)).trans (exp_zero k)))
  have h2 : exp k ((X : k⟦X⟧) • -y) * exp k ((X : k⟦X⟧) • y) = 1 :=
    (exp_smul_add k (Commute.neg_left (Commute.refl y))).symm.trans
      ((congrArg (fun t => exp k ((X : k⟦X⟧) • t)) (neg_add_cancel y)).trans
        ((congrArg (exp k) (smul_zero _)).trans (exp_zero k)))
  exact ⟨⟨_, _, h1, h2⟩, rfl⟩

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

/-- An algebra map from a complete algebra to a separated one sends `exp (h y)` to
`exp (h φ(y))`. -/
theorem map_exp_smul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] (φ : A →ₐ[k⟦X⟧] B) (y : A) :
    φ (exp k ((X : k⟦X⟧) • y)) = exp k ((X : k⟦X⟧) • φ y) :=
  (map_exp k φ ⟨y, rfl⟩).trans (congrArg (exp k) (map_smul φ (X : k⟦X⟧) y))

end Additivity

section Functoriality

variable {A B A' B' A'' B'' : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]
  [Ring A'] [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B'] [Ring A''] [Algebra k⟦X⟧ A'']
  [Ring B''] [Algebra k⟦X⟧ B'']

/-- `(f' ⊗̂ id) ((f ⊗̂ id) x) = ((f' ∘ f) ⊗̂ id) x`. -/
theorem completedTensorMap_comp_id (f' : A' →ₐ[k⟦X⟧] A'') (f : A →ₐ[k⟦X⟧] A')
    (x : completedTensor k A B) :
    completedTensorMap k f' (AlgHom.id k⟦X⟧ B) (completedTensorMap k f (AlgHom.id k⟦X⟧ B) x) =
      completedTensorMap k (f'.comp f) (AlgHom.id k⟦X⟧ B) x :=
  (AlgHom.congr_fun
    (completedTensorMap_comp k f' f (AlgHom.id k⟦X⟧ B) (AlgHom.id k⟦X⟧ B)) x).symm

/-- `(id ⊗̂ g') ((id ⊗̂ g) x) = (id ⊗̂ (g' ∘ g)) x`. -/
theorem completedTensorMap_id_comp (g' : B' →ₐ[k⟦X⟧] B'') (g : B →ₐ[k⟦X⟧] B')
    (x : completedTensor k A B) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) g' (completedTensorMap k (AlgHom.id k⟦X⟧ A) g x) =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) (g'.comp g) x :=
  (AlgHom.congr_fun
    (completedTensorMap_comp k (AlgHom.id k⟦X⟧ A) (AlgHom.id k⟦X⟧ A) g' g) x).symm

/-- The completion of a commutative algebra is commutative. -/
theorem completion_mul_comm {S : Type*} [Ring S] [Algebra k⟦X⟧ S]
    (hS : ∀ a b : S, a * b = b * a) (x y : completion k S) : x * y = y * x := by
  refine completion_ext k S fun n => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 n)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.1 n)
  change x.1 n * y.1 n = y.1 n * x.1 n
  rw [← ha, ← hb, ← map_mul, ← map_mul, hS]

end Functoriality

end Hadic
