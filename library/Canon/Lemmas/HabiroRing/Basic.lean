/-
Basic lemmas on the Habiro ring, its evaluations and its Taylor expansions.
-/
import Canon.HabiroRing.Taylor
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Basic lemmas on the Habiro ring

* components: `proj_ofPolynomial`, `factor_proj`, `ext`, `exists_proj_eq_mk`;
* `ofPolynomial` is injective;
* evaluation: `eval_ofPolynomial`, `eval_eq_aeval` (any level `n ≥ orderOf ζ` and any
  representative compute `ev_ζ`), `eval_ofSeries`, `range_eval` (the image is `ℤ[ζ]`), `map_eval`;
* Taylor expansion: `taylor_ofPolynomial`, `coeff_taylor_eq` (any level `n ≥ (k + 1) * orderOf ζ`
  and any representative compute the `k`-th coefficient), `constantCoeff_taylor`, `map_taylor`;
* series: every element is `ofSeries a` for some sequence `a` (`exists_eq_ofSeries`);
  `q` is a unit, with inverse `∑ₙ qⁿ (q)_n` (`ofPolynomial_X_mul_ofSeries_X_pow`).
-/

namespace HabiroRingB

open Polynomial

/-- The `n`-th component of the image of a polynomial is its class modulo `(q)_n`. -/
@[simp]
theorem proj_ofPolynomial (n : ℕ) (p : ℤ[X]) :
    proj n (ofPolynomial p) = Ideal.Quotient.mk _ p :=
  rfl

/-- The `n`-th component of `∑ₖ aₖ (q)_k` is the class of `∑_{k < n} aₖ (q)_k`. -/
@[simp]
theorem proj_ofSeries (n : ℕ) (a : ℕ → ℤ[X]) :
    proj n (ofSeries a) = Ideal.Quotient.mk _ (∑ k ∈ Finset.range n, a k * qPochhammer k) :=
  rfl

/-- The components of an element of the Habiro ring are compatible. -/
theorem factor_proj {m n : ℕ} (h : m ≤ n) (x : HabiroRingB) :
    Ideal.Quotient.factor (span_qPochhammer_le h) (proj n x) = proj m x :=
  x.2 m n h

/-- Two elements of the Habiro ring with the same components are equal. -/
@[ext]
theorem ext {x y : HabiroRingB} (h : ∀ n, proj n x = proj n y) : x = y :=
  Subtype.ext (funext h)

/-- Every component of an element of the Habiro ring is the class of a polynomial. -/
theorem exists_proj_eq_mk (x : HabiroRingB) (n : ℕ) :
    ∃ p : ℤ[X], proj n x = Ideal.Quotient.mk _ p := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (proj n x)
  exact ⟨p, hp.symm⟩

/-- A polynomial representing the `n`-th component also represents the `m`-th one, `m ≤ n`. -/
theorem proj_eq_mk_of_le {x : HabiroRingB} {m n : ℕ} (h : m ≤ n) {p : ℤ[X]}
    (hp : proj n x = Ideal.Quotient.mk _ p) : proj m x = Ideal.Quotient.mk _ p := by
  rw [← factor_proj h, hp, Ideal.Quotient.factor_mk]

/-- Every element of the Habiro ring is represented by a coherent sequence of polynomials:
`P N` represents the `N`-th component, and `P N ≡ P M` modulo `(q)_M` for `M ≤ N`. -/
theorem exists_coherent (f : HabiroRingB) : ∃ P : ℕ → ℤ[X],
    (∀ N, proj N f = Ideal.Quotient.mk _ (P N)) ∧
      ∀ M N, M ≤ N → qPochhammer M ∣ P N - P M := by
  choose P hP using exists_proj_eq_mk f
  refine ⟨P, hP, fun M N h => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← hP M]
  exact (proj_eq_mk_of_le h (hP N)).symm

/-- An element whose `N`-th component is represented by a multiple of `(q)_N`, for every `N`,
is zero. -/
theorem eq_zero_of_forall_qPochhammer_dvd {f : HabiroRingB} {P : ℕ → ℤ[X]}
    (hP : ∀ N, proj N f = Ideal.Quotient.mk _ (P N)) (h : ∀ N, qPochhammer N ∣ P N) : f = 0 := by
  refine ext fun N => ?_
  rw [hP N, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact h N

/-- The projections of the Habiro ring onto the rings `ℤ[q]/((q)_n)` are surjective. -/
theorem proj_surjective (n : ℕ) : Function.Surjective (proj n) := fun y => by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨ofPolynomial p, rfl⟩

/-- The image of `(q)_n` in the Habiro ring has zero components up to level `n`. -/
theorem proj_ofPolynomial_qPochhammer {m n : ℕ} (h : m ≤ n) :
    proj m (ofPolynomial (qPochhammer n)) = 0 := by
  rw [proj_ofPolynomial, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact qPochhammer_dvd_qPochhammer h

/-! ### Evaluation at roots of unity -/

section Eval

variable {A : Type*} [CommRing A] {ζ : A}

/-- `ev_ζ` is computed from any component of level `n ≥ orderOf ζ` and any polynomial
representing it. -/
theorem eval_eq_aeval (hζ : IsOfFinOrder ζ) {n : ℕ} (hn : orderOf ζ ≤ n) {x : HabiroRingB}
    {p : ℤ[X]} (hp : proj n x = Ideal.Quotient.mk _ p) : eval ζ hζ x = aeval ζ p := by
  simp [eval, proj_eq_mk_of_le hn hp]

/-- On polynomials, `ev_ζ` is `f(q) ↦ f(ζ)`. -/
@[simp]
theorem eval_ofPolynomial (hζ : IsOfFinOrder ζ) (p : ℤ[X]) :
    eval ζ hζ (ofPolynomial p) = aeval ζ p :=
  eval_eq_aeval hζ le_rfl rfl

/-- `ev_ζ (∑ₙ aₙ (q)_n) = ∑_{n < ord ζ} aₙ(ζ) (q)_n(ζ)`: only the terms below the order of
`ζ` contribute. -/
theorem eval_ofSeries (hζ : IsOfFinOrder ζ) (a : ℕ → ℤ[X]) :
    eval ζ hζ (ofSeries a) =
      ∑ n ∈ Finset.range (orderOf ζ), aeval ζ (a n) * aeval ζ (qPochhammer n) := by
  rw [eval_eq_aeval hζ le_rfl (proj_ofSeries _ a)]
  simp [map_sum]

/-- More generally the sum may be cut at any level `N ≥ ord ζ`. -/
theorem eval_ofSeries_of_le (hζ : IsOfFinOrder ζ) (a : ℕ → ℤ[X]) {N : ℕ} (hN : orderOf ζ ≤ N) :
    eval ζ hζ (ofSeries a) =
      ∑ n ∈ Finset.range N, aeval ζ (a n) * aeval ζ (qPochhammer n) := by
  rw [eval_eq_aeval hζ hN (proj_ofSeries _ a)]
  simp [map_sum]

/-- Every value `ev_ζ(x)` lies in the subring `ℤ[ζ]` generated by `ζ`. -/
theorem eval_mem_adjoin (hζ : IsOfFinOrder ζ) (x : HabiroRingB) :
    eval ζ hζ x ∈ Algebra.adjoin ℤ {ζ} := by
  obtain ⟨p, hp⟩ := exists_proj_eq_mk x (orderOf ζ)
  rw [eval_eq_aeval hζ le_rfl hp, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p, rfl⟩

/-- `ev_ζ` maps the Habiro ring onto `ℤ[ζ]`. -/
theorem range_eval (hζ : IsOfFinOrder ζ) :
    Set.range (eval ζ hζ) = (Algebra.adjoin ℤ {ζ} : Set A) := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (eval_mem_adjoin hζ)) fun y hy => ?_
  rw [SetLike.mem_coe, Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨p, rfl⟩ := hy
  exact ⟨ofPolynomial p, eval_ofPolynomial hζ p⟩

/-- Evaluation commutes with ring homomorphisms: `φ(ev_ζ(x)) = ev_{φ(ζ)}(x)`. -/
theorem map_eval {B : Type*} [CommRing B] (φ : A →+* B) (hζ : IsOfFinOrder ζ)
    (hφζ : IsOfFinOrder (φ ζ)) (x : HabiroRingB) : φ (eval ζ hζ x) = eval (φ ζ) hφζ x := by
  obtain ⟨p, hp⟩ := exists_proj_eq_mk x (orderOf ζ)
  have hle : orderOf (φ ζ) ≤ orderOf ζ :=
    Nat.le_of_dvd (orderOf_pos_iff.mpr hζ) (orderOf_map_dvd φ.toMonoidHom ζ)
  rw [eval_eq_aeval hζ le_rfl hp, eval_eq_aeval hφζ hle hp, aeval_def, aeval_def, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

end Eval

/-! ### Taylor expansions -/

section Taylor

variable {A : Type*} [CommRing A] {ζ : A}

/-- The `k`-th coefficient of `ι_ζ(x)` is `taylorCoeff ζ hζ k x`. -/
theorem coeff_taylor (hζ : IsOfFinOrder ζ) (k : ℕ) (x : HabiroRingB) :
    PowerSeries.coeff k (taylor ζ hζ x) = taylorCoeff ζ hζ k x :=
  PowerSeries.coeff_mk k fun k => taylorCoeff ζ hζ k x

/-- The `k`-th coefficient of `ι_ζ(x)` is computed from any component of level
`n ≥ (k + 1) * orderOf ζ` and any polynomial representing it. -/
theorem coeff_taylor_eq (hζ : IsOfFinOrder ζ) {k n : ℕ} (hn : (k + 1) * orderOf ζ ≤ n)
    {x : HabiroRingB} {p : ℤ[X]} (hp : proj n x = Ideal.Quotient.mk _ p) :
    PowerSeries.coeff k (taylor ζ hζ x) =
      (Polynomial.taylor ζ (p.map (Int.castRingHom A))).coeff k :=
  (coeff_taylor hζ k x).trans (taylorCoeff_eq hζ hn hp)

/-- On polynomials, `ι_ζ` is `f(q) ↦ f(X + ζ)`. -/
theorem taylor_ofPolynomial (hζ : IsOfFinOrder ζ) (p : ℤ[X]) :
    taylor ζ hζ (ofPolynomial p) =
      ((Polynomial.taylor ζ (p.map (Int.castRingHom A)) : A[X]) : PowerSeries A) := by
  ext k
  rw [coeff_taylor_eq hζ le_rfl (proj_ofPolynomial _ p), Polynomial.coeff_coe]

/-- The constant coefficient of `ι_ζ(x)` is `ev_ζ(x)`. -/
@[simp]
theorem constantCoeff_taylor (hζ : IsOfFinOrder ζ) (x : HabiroRingB) :
    PowerSeries.constantCoeff (taylor ζ hζ x) = eval ζ hζ x := by
  obtain ⟨p, hp⟩ := exists_proj_eq_mk x ((0 + 1) * orderOf ζ)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylor_eq hζ le_rfl hp,
    eval_eq_aeval hζ (by simp) hp, taylor_coeff_zero]
  simp [aeval_def, eval₂_eq_eval_map]

/-- Elements with the same component of level `(k + 1) * orderOf ζ` have Taylor expansions
agreeing up to degree `k`. -/
theorem coeff_taylor_congr (hζ : IsOfFinOrder ζ) {k n : ℕ} (hn : (k + 1) * orderOf ζ ≤ n)
    {x y : HabiroRingB} (h : proj n x = proj n y) :
    PowerSeries.coeff k (taylor ζ hζ x) = PowerSeries.coeff k (taylor ζ hζ y) := by
  obtain ⟨p, hp⟩ := exists_proj_eq_mk x n
  rw [coeff_taylor_eq hζ hn hp, coeff_taylor_eq hζ hn (h ▸ hp)]

/-- The coefficients of `ι_ζ` on a polynomial are its divided derivatives at `ζ`. -/
theorem coeff_taylor_ofPolynomial (hζ : IsOfFinOrder ζ) (p : ℤ[X]) (k : ℕ) :
    PowerSeries.coeff k (taylor ζ hζ (ofPolynomial p)) = aeval ζ (hasseDeriv k p) := by
  have h : hasseDeriv k (p.map (Int.castRingHom A)) = (hasseDeriv k p).map (Int.castRingHom A) := by
    ext n
    simp [hasseDeriv_coeff]
  rw [taylor_ofPolynomial, Polynomial.coeff_coe, taylor_coeff, h, aeval_def, eval₂_eq_eval_map]
  rfl

/-- The coefficients of `ι_ζ(x)` lie in the subring `ℤ[ζ]` generated by `ζ`. -/
theorem coeff_taylor_mem_adjoin (hζ : IsOfFinOrder ζ) (x : HabiroRingB) (k : ℕ) :
    PowerSeries.coeff k (taylor ζ hζ x) ∈ Algebra.adjoin ℤ {ζ} := by
  obtain ⟨p, hp⟩ := exists_proj_eq_mk x ((k + 1) * orderOf ζ)
  rw [coeff_taylor_congr hζ le_rfl (hp.trans (proj_ofPolynomial _ p).symm),
    coeff_taylor_ofPolynomial, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨_, rfl⟩

/-- The `k`-th coefficient of `ι_ζ (∑ₙ aₙ (q)_n)` is that of the expansion of the partial sum
`∑_{n < N} aₙ (q)_n`, for any `N ≥ (k + 1) * orderOf ζ`. -/
theorem coeff_taylor_ofSeries (hζ : IsOfFinOrder ζ) (a : ℕ → ℤ[X]) {k N : ℕ}
    (hN : (k + 1) * orderOf ζ ≤ N) :
    PowerSeries.coeff k (taylor ζ hζ (ofSeries a)) =
      (Polynomial.taylor ζ
        ((∑ n ∈ Finset.range N, a n * qPochhammer n).map (Int.castRingHom A))).coeff k :=
  coeff_taylor_eq hζ hN (proj_ofSeries N a)

/-- Taylor expansion commutes with ring homomorphisms: applying `φ` to the coefficients of
`ι_ζ(x)` gives `ι_{φ(ζ)}(x)`. -/
theorem map_taylor {B : Type*} [CommRing B] (φ : A →+* B) (hζ : IsOfFinOrder ζ)
    (hφζ : IsOfFinOrder (φ ζ)) (x : HabiroRingB) :
    (taylor ζ hζ x).map φ = taylor (φ ζ) hφζ x := by
  ext k
  obtain ⟨p, hp⟩ := exists_proj_eq_mk x ((k + 1) * orderOf ζ)
  have hle : (k + 1) * orderOf (φ ζ) ≤ (k + 1) * orderOf ζ :=
    Nat.mul_le_mul_left _
      (Nat.le_of_dvd (orderOf_pos_iff.mpr hζ) (orderOf_map_dvd φ.toMonoidHom ζ))
  rw [PowerSeries.coeff_map, coeff_taylor_eq hζ le_rfl hp, coeff_taylor_eq hφζ hle hp,
    ← Polynomial.coeff_map, taylor_apply, taylor_apply, Polynomial.map_comp, Polynomial.map_map]
  congr 2
  · congr 1
    exact RingHom.ext_int _ _
  · simp

end Taylor

/-! ### The canonical map from polynomials -/

/-- The canonical map `ℤ[q] → ℤ[q]^` is injective: a polynomial divisible by every `(q)_n`
vanishes, since `(q)_n` has degree `n(n+1)/2` and leading coefficient `±1`. -/
theorem ofPolynomial_injective : Function.Injective ofPolynomial := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have h := congrArg (proj (p.natDegree + 1)) hp
  rw [proj_ofPolynomial, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  have h1 : ((X : ℤ[X]) - 1) ^ (p.natDegree + 1) ∣ p := (X_sub_one_pow_dvd_qPochhammer _).trans h
  have h2 := natDegree_le_of_dvd h1 hp0
  have h3 : ((X : ℤ[X]) - 1).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : ℤ)
  rw [natDegree_pow, h3, mul_one] at h2
  omega

/-! ### Series -/

/-- Every element of the Habiro ring is of the form `∑ₙ aₙ (q)_n`. -/
theorem exists_eq_ofSeries (x : HabiroRingB) : ∃ a : ℕ → ℤ[X], x = ofSeries a := by
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℕ → ℤ[X], p 0 = 0 ∧ ∀ n, proj n x = Ideal.Quotient.mk _ (p n) := by
    choose p hp using exists_proj_eq_mk x
    refine ⟨fun n => if n = 0 then 0 else p n, rfl, fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hp 0, Ideal.Quotient.eq]
      simp [qPochhammer_zero, Ideal.span_singleton_one]
    · simp [hp n, hn.ne']
  have hdvd : ∀ n, qPochhammer n ∣ p (n + 1) - p n := fun n => by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← hp n]
    exact (proj_eq_mk_of_le (Nat.le_succ n) (hp (n + 1))).symm
  choose a ha using hdvd
  refine ⟨a, ext fun n => ?_⟩
  have key : ∀ n, p n = ∑ k ∈ Finset.range n, a k * qPochhammer k := fun n => by
    induction n with
    | zero => simp [hp0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      linear_combination ha n
  rw [hp n, proj_ofSeries, key n]

/-- `q * ∑ₙ qⁿ (q)_n = 1` in the Habiro ring. -/
theorem ofPolynomial_X_mul_ofSeries_X_pow :
    ofPolynomial X * ofSeries (fun n => X ^ n) = 1 := by
  refine ext fun n => ?_
  rw [map_mul, proj_ofPolynomial, proj_ofSeries, ← map_mul, map_one,
    ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have key : ∀ n : ℕ, (X : ℤ[X]) * ∑ k ∈ Finset.range n, X ^ k * qPochhammer k - 1 =
      -qPochhammer n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, qPochhammer_succ]
      linear_combination ih
  rw [key n]
  exact (dvd_refl _).neg_right

/-- `q` is a unit of the Habiro ring. -/
theorem isUnit_ofPolynomial_X : IsUnit (ofPolynomial X) :=
  IsUnit.of_mul_eq_one _ ofPolynomial_X_mul_ofSeries_X_pow

/-- The value of `∑ₙ qⁿ (q)_n` at `ζ` is the inverse of `ζ`. -/
theorem mul_eval_ofSeries_X_pow {A : Type*} [CommRing A] {ζ : A} (hζ : IsOfFinOrder ζ) :
    ζ * eval ζ hζ (ofSeries fun n => X ^ n) = 1 := by
  have h := congrArg (eval ζ hζ) ofPolynomial_X_mul_ofSeries_X_pow
  rwa [map_mul, eval_ofPolynomial, aeval_X, map_one] at h

end HabiroRingB
