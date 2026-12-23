/-
The lowest power of the variable in the Kauffman polynomial of a diagram.
-/
import Canon.Lemmas.LinkPoly.SmoothingComponents
import Canon.Lemmas.LinkPoly.KauffmanDescent
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The lowest power of `x` in the Kauffman polynomial

Over the Laurent polynomials in `x`, with `a` a unit of the ring of coefficients and
`d = (a + a⁻¹) x⁻¹ - 1`, the value `LinkPoly.KauffmanDescent.value (-1) a x d D` of a diagram
with `c ≥ 1` components is `x ^ (1 - c)` times a polynomial in `x` whose constant term is not
zero.  The computation that defines the value shows it: a diagram that agrees with its target
has the value `a ^ w * d ^ (c - 1)`, a change of a crossing keeps the number of components, and
a smoothing adds at most one component.  The constant term is `(a + a⁻¹) ^ (c - 1) * u`, where
`u` becomes `1` under every ring homomorphism of the coefficients to a ring of characteristic
two that sends `a` to `1`.

Consequently a square matrix of values of diagrams is invertible over the field of fractions as
soon as the diagrams on the diagonal have `n` components and the others have fewer: this is the
step that makes the closures of the standard tangles of a relative skein module independent.

## Main results

* `LinkPoly.KauffmanDescent.numComponents_resolve_le`: a smoothing adds at most one component.
* `LinkPoly.KauffmanDescent.exists_polynomial_value`: the lowest power of `x` in the value.
* `LinkPoly.KauffmanDescent.det_ne_zero_of_toLaurent`: a matrix of Laurent polynomials that is
  diagonal with nonzero entries in lowest order has a nonzero determinant.
* `LinkPoly.KauffmanDescent.det_value_ne_zero`, `det_value_ne_zero_int`,
  `det_zpow_mul_value_ne_zero`: the determinant of a matrix of values of diagrams.
-/

open Diagram PD Equiv LinkPoly.Descent

namespace LinkPoly

namespace KauffmanDescent

/-- Multiplying a permutation by a transposition adds at most one cycle. -/
theorem numCycles_mul_swap_le {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α) (x y : α) :
    numCycles (f * swap x y) ≤ numCycles f + 1 := by
  by_cases hxy : x = y
  · subst hxy
    rw [swap_self]
    exact Nat.le_succ _
  · by_cases h : f.SameCycle x y
    · exact (numCycles_mul_swap_add_one f h hxy).le
    · have := numCycles_mul_swap_of_not_sameCycle f h
      omega

/-- **A smoothing adds at most one component.** -/
theorem numComponents_resolve_le (D : PD) (c : D.Crossing) (b : Bool) :
    (D.resolve c b).numComponentsB ≤ D.numComponentsB + 1 := by
  have h5 := numCycles_nextPass_resolve_add_eq D c b (p := (c, 0)) rfl
  have h1 := numCycles_mul_swap_le (nextPass D) ((c, 0) : D.Dart)
    (D.opp (D.smooth (fun _ => b) (c, 0)))
  have h2 := numCycles_mul_swap_le (nextPass D * swap ((c, 0) : D.Dart)
    (D.opp (D.smooth (fun _ => b) (c, 0)))) (D.opp (c, 0)) (D.smooth (fun _ => b) (c, 0))
  have c1 : ∀ E : PD, numCycles (E.oppPerm * E.edgePerm) = numCycles (nextPass E) := fun E =>
    numCycles_mul_comm _ _
  show numCycles ((D.resolve c b).oppPerm * (D.resolve c b).edgePerm) / 2 +
    (D.loops + D.resolveLoops c b) ≤ numCycles (D.oppPerm * D.edgePerm) / 2 + D.loops + 1
  rw [c1, c1]
  omega

open LaurentPolynomial Polynomial

variable {L : Type*} [CommRing L] {S : Type*} [CommRing S]

/-- The Laurent polynomial `v` is `x ^ (-k)` times a polynomial in `x` whose constant term is
`s ^ k * u` for some `u` that the homomorphism `ψ` sends to `1`. -/
def HasOrder (ψ : L →+* S) (s : L) (k : ℕ) (v : L[T;T⁻¹]) : Prop :=
  ∃ (p : L[X]) (u : L), T (k : ℤ) * v = toLaurent p ∧ p.coeff 0 = s ^ k * u ∧ ψ u = 1

/-- The value of a diagram that agrees with its target: a constant that `ψ` sends to `1`, times
the `k`-th power of `d = (s - x) x⁻¹`. -/
theorem hasOrder_base (ψ : L →+* S) (s : L) (k : ℕ) {u : L} (hu : ψ u = 1) {d : L[T;T⁻¹]}
    (hd : T 1 * d = LaurentPolynomial.C s - T 1) :
    HasOrder ψ s k (LaurentPolynomial.C u * d ^ k) := by
  refine ⟨Polynomial.C u * (Polynomial.C s - X) ^ k, u, ?_, ?_, hu⟩
  · have h1 : (T (k : ℤ) : L[T;T⁻¹]) = T 1 ^ k := by
      rw [T_pow, mul_one]
    rw [h1, mul_left_comm, ← mul_pow, hd, map_mul, map_pow, map_sub, Polynomial.toLaurent_C,
      Polynomial.toLaurent_C, Polynomial.toLaurent_X]
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [mul_comm]

/-- One step of the computation of the value: if the changed diagram has the lowest order `k`
of the diagram, and the two smoothings, of lowest orders `k₂` and `k₃`, have at most one
component more, then the combination `-v₁ + x (v₂ + v₃)` has the lowest order `k`.  Here `ψ`
goes to a ring of characteristic two and sends `s` to `0`. -/
theorem HasOrder.step [CharP S 2] {ψ : L →+* S} {s : L} (hs : ψ s = 0) {k k₂ k₃ : ℕ}
    {v₁ v₂ v₃ : L[T;T⁻¹]} (h₁ : HasOrder ψ s k v₁) (h₂ : HasOrder ψ s k₂ v₂)
    (h₃ : HasOrder ψ s k₃ v₃) (hk₂ : k₂ ≤ k + 1) (hk₃ : k₃ ≤ k + 1) :
    HasOrder ψ s k (-1 * v₁ + T 1 * (v₂ - -1 * v₃)) := by
  obtain ⟨p₁, u₁, e₁, c₁, w₁⟩ := h₁
  obtain ⟨p₂, u₂, e₂, c₂, w₂⟩ := h₂
  obtain ⟨p₃, u₃, e₃, c₃, w₃⟩ := h₃
  refine ⟨-p₁ + X ^ (k + 1 - k₂) * p₂ + X ^ (k + 1 - k₃) * p₃,
    -u₁ + s * ((if k₂ = k + 1 then u₂ else 0) + if k₃ = k + 1 then u₃ else 0), ?_, ?_, ?_⟩
  · have t₂ : (T ((k : ℤ) + 1) : L[T;T⁻¹]) = T ((k + 1 - k₂ : ℕ) : ℤ) * T (k₂ : ℤ) := by
      rw [← T_add]
      congr 1
      omega
    have t₃ : (T ((k : ℤ) + 1) : L[T;T⁻¹]) = T ((k + 1 - k₃ : ℕ) : ℤ) * T (k₃ : ℤ) := by
      rw [← T_add]
      congr 1
      omega
    rw [map_add, map_add, map_neg, map_mul, map_mul, Polynomial.toLaurent_X_pow,
      Polynomial.toLaurent_X_pow, ← e₁, ← e₂, ← e₃]
    have : T (k : ℤ) * (-1 * v₁ + T 1 * (v₂ - -1 * v₃)) =
        -(T (k : ℤ) * v₁) + T ((k + 1 - k₂ : ℕ) : ℤ) * T (k₂ : ℤ) * v₂ +
          T ((k + 1 - k₃ : ℕ) : ℤ) * T (k₃ : ℤ) * v₃ := by
      rw [← t₂, ← t₃, T_add]
      ring
    rw [this]
    ring
  · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_neg, c₁]
    have key : ∀ (j : ℕ) (q : L[X]) (w : L), j ≤ k + 1 → q.coeff 0 = s ^ j * w →
        (X ^ (k + 1 - j) * q).coeff 0 = s ^ k * (s * if j = k + 1 then w else 0) := by
      intro j q w hj hq
      by_cases h : j = k + 1
      · rw [if_pos h, h, Nat.sub_self, pow_zero, one_mul, hq, h, pow_succ]
        ring
      · rw [if_neg h, mul_zero, mul_zero]
        have : k + 1 - j = (k - j) + 1 := by omega
        rw [this, pow_succ, mul_assoc, mul_comm, Polynomial.coeff_zero_eq_eval_zero]
        simp
    rw [key k₂ p₂ u₂ hk₂ c₂, key k₃ p₃ u₃ hk₃ c₃]
    ring
  · rw [map_add, map_neg, map_mul, hs, zero_mul, add_zero, w₁, CharTwo.neg_eq]

/-- The value of a diagram computed towards a target has the lowest order given by its number
of components, if the values used for the smoothed diagrams do. -/
theorem hasOrder_descent [CharP S 2] {ψ : L →+* S} {α : Lˣ} (hα : ψ α = 1) {s : L}
    (hs : ψ s = 0) {d : L[T;T⁻¹]} (hd : T 1 * d = LaurentPolynomial.C s - T 1)
    (Q : PD → L[T;T⁻¹]) (n : ℕ)
    (hQ : ∀ E : PD, E.numCrossings + 1 = n → HasOrder ψ s (E.numComponentsB - 1) (Q E)) (m : ℕ) :
    ∀ D : PD, D.numCrossings = n → ∀ g : D.Crossing → Bool, (badSet D g).card = m →
      HasOrder ψ s (D.numComponentsB - 1)
        (descent (-1) (Units.map (LaurentPolynomial.C : L →+* L[T;T⁻¹]).toMonoidHom α) (T 1) d
          Q D g) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D hn g hm
    by_cases hne : (badSet D g).Nonempty
    · rw [descent_of_nonempty _ _ _ _ Q D g hne]
      have h₁ := ih _ (hm ▸ card_badSet_switch (Finset.min'_mem _ hne))
        (switch D ((badSet D g).min' hne)) hn g rfl
      have hr : ∀ b, (D.resolve ((badSet D g).min' hne) b).numCrossings + 1 = n := fun b => by
        rw [D.numCrossings_resolve_add_one, hn]
      have hc := numComponents_resolve_le D ((badSet D g).min' hne)
      exact HasOrder.step hs h₁ (hQ _ (hr false)) (hQ _ (hr true))
        (by have := hc false; omega) (by have := hc true; omega)
    · have he : badSet D g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [descent_of_empty _ _ _ _ Q D g he, ← map_zpow, Units.coe_map]
      refine hasOrder_base ψ s _ ?_ hd
      have h1 : Units.map (ψ : L →* S) α = 1 := Units.ext hα
      have h2 : ψ ((α ^ selfWrithe D : Lˣ) : L) =
          ((Units.map (ψ : L →* S) α ^ selfWrithe D : Sˣ) : S) := by
        rw [← map_zpow, Units.coe_map]
        rfl
      rw [h2, h1, one_zpow, Units.val_one]

/-- The value of a diagram has the lowest order given by its number of components. -/
theorem hasOrder_value [CharP S 2] {ψ : L →+* S} {α : Lˣ} (hα : ψ α = 1) {s : L}
    (hs : ψ s = 0) {d : L[T;T⁻¹]} (hd : T 1 * d = LaurentPolynomial.C s - T 1) (D : PD) :
    HasOrder ψ s (D.numComponentsB - 1)
      (value (-1) (Units.map (LaurentPolynomial.C : L →+* L[T;T⁻¹]).toMonoidHom α) (T 1) d D) := by
  have key : ∀ n : ℕ, ∀ D : PD, D.numCrossings = n → HasOrder ψ s (D.numComponentsB - 1)
      (value (-1) (Units.map (LaurentPolynomial.C : L →+* L[T;T⁻¹]).toMonoidHom α) (T 1) d
        D) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D hn
      rw [value_eq_descent]
      exact hasOrder_descent hα hs hd _ n (fun E hE => ih E.numCrossings (by omega) E rfl) _ D hn
        _ rfl
  exact key _ D rfl

/-- **The lowest power of `x` in the Kauffman polynomial.**  Over the Laurent polynomials in
`x` with coefficients in a domain, with `a` a unit of the coefficients such that `a + a⁻¹ ≠ 0`
and `x (d + 1) = a + a⁻¹`, the value of a diagram with `c` components is `x ^ (1 - c)` times a
polynomial in `x` whose constant term is not zero; for the diagram without components, read
`c - 1` as `0`.  The hypothesis on `a` is witnessed by a homomorphism of the coefficients to a
ring of characteristic two that sends `a` to `1`. -/
theorem exists_polynomial_value [IsDomain L] [CharP S 2] (ψ : L →+* S) {α : Lˣ} (hα : ψ α = 1)
    (hne : (α : L) + (α⁻¹ : Lˣ) ≠ 0) {a x : L[T;T⁻¹]ˣ}
    (ha : (a : L[T;T⁻¹]) = LaurentPolynomial.C (α : L)) (hx : (x : L[T;T⁻¹]) = T 1)
    {d : L[T;T⁻¹]} (hd : (x : L[T;T⁻¹]) * (d + 1) = a + (a⁻¹ : L[T;T⁻¹]ˣ)) (D : PD) :
    ∃ p : L[X], T ((D.numComponentsB - 1 : ℕ) : ℤ) * value (-1) a (x : L[T;T⁻¹]) d D =
      toLaurent p ∧ p.coeff 0 ≠ 0 := by
  have ha' : a = Units.map (LaurentPolynomial.C : L →+* L[T;T⁻¹]).toMonoidHom α :=
    Units.ext ha
  have hψ : ψ ((α : L) + (α⁻¹ : Lˣ)) = 0 := by
    have h1 : ψ ((α⁻¹ : Lˣ) : L) = 1 := by
      have h2 : ψ (α : L) * ψ ((α⁻¹ : Lˣ) : L) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rwa [hα, one_mul] at h2
    rw [map_add, hα, h1]
    exact CharTwo.add_self_eq_zero 1
  have hd' : T 1 * d = LaurentPolynomial.C ((α : L) + (α⁻¹ : Lˣ)) - T 1 := by
    have h3 : ((a⁻¹ : L[T;T⁻¹]ˣ) : L[T;T⁻¹]) = LaurentPolynomial.C ((α⁻¹ : Lˣ) : L) := by
      rw [ha', ← map_inv, Units.coe_map]
      rfl
    rw [hx, ha, h3] at hd
    rw [map_add, ← hd]
    ring
  obtain ⟨p, u, hp, hc, hu⟩ := hasOrder_value hα hψ hd' D
  have : Nontrivial S := CharP.nontrivial_of_char_ne_one (R := S) (v := 2) (by norm_num)
  refine ⟨p, ?_, ?_⟩
  · rw [ha', hx]
    exact hp
  · rw [hc]
    refine mul_ne_zero (pow_ne_zero _ hne) ?_
    rintro rfl
    rw [map_zero] at hu
    exact zero_ne_one hu

/-- A square matrix of Laurent polynomials over a domain whose entries, multiplied by `x ^ k`,
are polynomials in `x` with a nonzero constant term on the diagonal and a zero constant term
elsewhere, has a nonzero determinant. -/
theorem det_ne_zero_of_toLaurent [IsDomain L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L[T;T⁻¹]) (k : ℕ) (P : Matrix ι ι L[X])
    (hM : ∀ i j, T (k : ℤ) * M i j = toLaurent (P i j))
    (hd : ∀ i, (P i i).coeff 0 ≠ 0) (ho : ∀ i j, i ≠ j → (P i j).coeff 0 = 0) : M.det ≠ 0 := by
  intro h0
  have h1 : ((T (k : ℤ) : L[T;T⁻¹]) • M).det = toLaurent P.det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j => hM i j)
  have h2 : P.det ≠ 0 := by
    intro h
    have h3 := congrArg (Polynomial.constantCoeff (R := L)) h
    rw [RingHom.map_det, map_zero] at h3
    have hP : (Polynomial.constantCoeff (R := L)).mapMatrix P =
        Matrix.diagonal fun i => (P i i).coeff 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.diagonal_apply_ne _ hij, ho i j hij]
    rw [hP, Matrix.det_diagonal] at h3
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hd i) h3
  rw [Matrix.det_smul, h0, mul_zero] at h1
  exact h2 (Polynomial.toLaurent_eq_zero.1 h1.symm)

/-- **The determinant of a matrix of values.**  A square matrix whose entries are the values of
diagrams, with exactly `n` components on the diagonal and at least one and fewer than `n`
elsewhere, each multiplied by a constant that is not zero on the diagonal, has a nonzero
determinant. -/
theorem det_value_ne_zero [IsDomain L] [CharP S 2] (ψ : L →+* S) {α : Lˣ} (hα : ψ α = 1)
    (hne : (α : L) + (α⁻¹ : Lˣ) ≠ 0) {a x : L[T;T⁻¹]ˣ}
    (ha : (a : L[T;T⁻¹]) = LaurentPolynomial.C (α : L)) (hx : (x : L[T;T⁻¹]) = T 1)
    {d : L[T;T⁻¹]} (hd : (x : L[T;T⁻¹]) * (d + 1) = a + (a⁻¹ : L[T;T⁻¹]ˣ))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (D : ι → ι → PD) (f : ι → ι → L)
    (hf : ∀ i, f i i ≠ 0) (hdiag : ∀ i, (D i i).numComponentsB = n)
    (hoff : ∀ i j, i ≠ j → 1 ≤ (D i j).numComponentsB ∧ (D i j).numComponentsB < n) :
    (Matrix.of fun i j =>
      LaurentPolynomial.C (f i j) * value (-1) a (x : L[T;T⁻¹]) d (D i j)).det ≠ 0 := by
  choose p hp hp0 using fun i j => exists_polynomial_value ψ hα hne ha hx hd (D i j)
  refine det_ne_zero_of_toLaurent _ (n - 1)
    (Matrix.of fun i j => Polynomial.C (f i j) * X ^ (n - (D i j).numComponentsB) * p i j)
    (fun i j => ?_) (fun i => ?_) (fun i j hij => ?_)
  · have hT : (T ((n - 1 : ℕ) : ℤ) : L[T;T⁻¹]) =
        T ((n - (D i j).numComponentsB : ℕ) : ℤ) * T (((D i j).numComponentsB - 1 : ℕ) : ℤ) := by
      rw [← T_add]
      congr 1
      by_cases hij : i = j
      · subst hij
        have h1 := hdiag i
        omega
      · have h1 := hoff i j hij
        omega
    rw [Matrix.of_apply, Matrix.of_apply, map_mul, map_mul, Polynomial.toLaurent_C,
      Polynomial.toLaurent_X_pow, ← hp i j, hT]
    ring
  · rw [Matrix.of_apply, hdiag i, Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_mul]
    exact mul_ne_zero (hf i) (hp0 i i)
  · have h1 := hoff i j hij
    have h3 : n - (D i j).numComponentsB = (n - (D i j).numComponentsB - 1) + 1 := by omega
    rw [Matrix.of_apply, h3, pow_succ, Polynomial.coeff_zero_eq_eval_zero]
    simp

/-- The homomorphism of the Laurent polynomials over the integers to the integers modulo two
that sends the variable to `1` sends the unit `T 1` to `1`. -/
theorem eval₂_unit_T_one :
    LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 2)) (1 : (ZMod 2)ˣ)
      ((isUnit_T (R := ℤ) 1).unit : LaurentPolynomial ℤ) = 1 := by
  rw [IsUnit.unit_spec, LaurentPolynomial.eval₂_T]
  simp

/-- In the Laurent polynomials over the integers the sum of the variable and its inverse is not
zero. -/
theorem unit_T_add_inv_ne_zero :
    ((isUnit_T (R := ℤ) 1).unit : LaurentPolynomial ℤ) +
      (((isUnit_T (R := ℤ) 1).unit)⁻¹ : (LaurentPolynomial ℤ)ˣ) ≠ 0 := by
  intro h
  have h1 : ((isUnit_T (R := ℤ) 1).unit⁻¹ : (LaurentPolynomial ℤ)ˣ) =
      (isUnit_T (R := ℤ) (-1)).unit := by
    rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_mul_eq_one]
    ext1
    rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, ← T_add]
    rfl
  rw [h1, IsUnit.unit_spec, IsUnit.unit_spec] at h
  have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  rw [map_add, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, map_zero] at h2
  simp at h2

/-- The lowest power of `x` in the Kauffman polynomial over the integers: the value of a
diagram with `c` components in the Laurent polynomials in `x` over the Laurent polynomials in
`a` is `x ^ (1 - c)` times a polynomial in `x` whose constant term is not zero. -/
theorem exists_polynomial_value_int {a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.C (T 1))
    (hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = T 1)
    {d : LaurentPolynomial (LaurentPolynomial ℤ)}
    (hd : (x : LaurentPolynomial (LaurentPolynomial ℤ)) * (d + 1) =
      a + (a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)) (D : PD) :
    ∃ p : (LaurentPolynomial ℤ)[X], T ((D.numComponentsB - 1 : ℕ) : ℤ) *
      value (-1) a (x : LaurentPolynomial (LaurentPolynomial ℤ)) d D = toLaurent p ∧
        p.coeff 0 ≠ 0 :=
  exists_polynomial_value _ eval₂_unit_T_one unit_T_add_inv_ne_zero ha hx hd D

/-- The determinant of a matrix of values over the integers: in the Laurent polynomials in `x`
over the Laurent polynomials in `a`, a square matrix whose entries are the values of diagrams,
with exactly `n` components on the diagonal and at least one and fewer than `n` elsewhere, each
multiplied by a constant that is not zero on the diagonal, has a nonzero determinant. -/
theorem det_value_ne_zero_int {a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.C (T 1))
    (hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = T 1)
    {d : LaurentPolynomial (LaurentPolynomial ℤ)}
    (hd : (x : LaurentPolynomial (LaurentPolynomial ℤ)) * (d + 1) =
      a + (a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (D : ι → ι → PD)
    (f : ι → ι → LaurentPolynomial ℤ) (hf : ∀ i, f i i ≠ 0)
    (hdiag : ∀ i, (D i i).numComponentsB = n)
    (hoff : ∀ i j, i ≠ j → 1 ≤ (D i j).numComponentsB ∧ (D i j).numComponentsB < n) :
    (Matrix.of fun i j => LaurentPolynomial.C (f i j) *
      value (-1) a (x : LaurentPolynomial (LaurentPolynomial ℤ)) d (D i j)).det ≠ 0 :=
  det_value_ne_zero _ eval₂_unit_T_one unit_T_add_inv_ne_zero ha hx hd n D f hf hdiag hoff

/-- The determinant of a matrix of Kauffman polynomials of framed links, read off codes: in the
Laurent polynomials in `x` over the Laurent polynomials in `a`, with
`d = (a + a⁻¹) x⁻¹ - 1`, a square matrix whose entries are powers of `a` times the values of
diagrams, with exactly `n` components on the diagonal and at least one and fewer than `n`
elsewhere, has a nonzero determinant. -/
theorem det_zpow_mul_value_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.C (T 1))
    (hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = T 1)
    (n : ℕ) (D : ι → ι → PD) (e : ι → ι → ℤ) (hdiag : ∀ i, (D i i).numComponentsB = n)
    (hoff : ∀ i j, i ≠ j → 1 ≤ (D i j).numComponentsB ∧ (D i j).numComponentsB < n) :
    (Matrix.of fun i j => ((a ^ e i j : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
        LaurentPolynomial (LaurentPolynomial ℤ)) *
      value (-1) a (x : LaurentPolynomial (LaurentPolynomial ℤ))
        (((a : LaurentPolynomial (LaurentPolynomial ℤ)) +
          ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
            LaurentPolynomial (LaurentPolynomial ℤ))) *
          ((x⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
            LaurentPolynomial (LaurentPolynomial ℤ)) - 1) (D i j)).det ≠ 0 := by
  have hd : (x : LaurentPolynomial (LaurentPolynomial ℤ)) *
      ((((a : LaurentPolynomial (LaurentPolynomial ℤ)) +
        ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
          LaurentPolynomial (LaurentPolynomial ℤ))) *
        ((x⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
          LaurentPolynomial (LaurentPolynomial ℤ)) - 1) + 1) =
      a + (a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) := by
    rw [sub_add_cancel, mul_comm, mul_assoc, Units.inv_mul, mul_one]
  have ha' : a = Units.map (LaurentPolynomial.C : LaurentPolynomial ℤ →+*
      LaurentPolynomial (LaurentPolynomial ℤ)).toMonoidHom (isUnit_T (R := ℤ) 1).unit :=
    Units.ext ha
  have hpow : ∀ k : ℤ, ((a ^ k : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) =
        LaurentPolynomial.C (((isUnit_T (R := ℤ) 1).unit ^ k : (LaurentPolynomial ℤ)ˣ) :
          LaurentPolynomial ℤ) := by
    intro k
    rw [ha', ← map_zpow, Units.coe_map]
    rfl
  have h := det_value_ne_zero_int ha hx hd n D
    (fun i j => (((isUnit_T (R := ℤ) 1).unit ^ e i j : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ)) (fun i => Units.ne_zero _) hdiag hoff
  simp only [← hpow] at h
  exact h

end KauffmanDescent

end LinkPoly
