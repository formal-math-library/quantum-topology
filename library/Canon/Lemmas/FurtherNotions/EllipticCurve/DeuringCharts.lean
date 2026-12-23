import Canon.Lemmas.FurtherNotions.EllipticCurve.Deuring
import Canon.Lemmas.FurtherNotions.EllipticCurve.Gluing
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Functions on the charts of the curve `y² + 3bxy + y = x³`

## Main results

* `FurtherNotions.WeierstrassScheme.Deuring.IsDeuring.exists_eq_add`: functions on the overlap of the
  two charts are sums of functions on the charts and multiples of `x² / y`.
* `FurtherNotions.WeierstrassScheme.Deuring.IsDeuring.eq_zero_of_add`: the only relations come from the
  constants.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective
open Polynomial (aeval toLaurent)
open LaurentPolynomial (T trunc invert)

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme.Deuring

/-- Every function on the chart with coordinates `x` and `y` is a combination of `1`, `x`, `x²` with
coefficients in the polynomials in `y`. -/
theorem exists_polynomials {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] {b : A} {x y : S}
    (h : IsPoint (algebraMap A S b) x y) {s : S} (hs : s ∈ Algebra.adjoin A {x, y}) :
    ∃ p₀ p₁ p₂ : Polynomial A, s = aeval y p₀ + aeval y p₁ * x + aeval y p₂ * x ^ 2 := by
  unfold IsPoint at h
  have hx {s : S} (hs : ∃ p₀ p₁ p₂ : Polynomial A,
      s = aeval y p₀ + aeval y p₁ * x + aeval y p₂ * x ^ 2) : ∃ p₀ p₁ p₂ : Polynomial A,
      s * x = aeval y p₀ + aeval y p₁ * x + aeval y p₂ * x ^ 2 := by
    obtain ⟨p₀, p₁, p₂, rfl⟩ := hs
    refine ⟨p₂ * (.X ^ 2 + .X), p₀ + .C (3 * b) * .X * p₂, p₁, ?_⟩
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat]
    linear_combination -(aeval y p₂) * h
  let N : Subalgebra A S :=
    { carrier := {s | ∃ p₀ p₁ p₂ : Polynomial A,
        s = aeval y p₀ + aeval y p₁ * x + aeval y p₂ * x ^ 2}
      mul_mem' := by
        rintro s _ hs ⟨q₀, q₁, q₂, rfl⟩
        obtain ⟨r₀, r₁, r₂, hr⟩ := hx hs
        obtain ⟨t₀, t₁, t₂, ht⟩ := hx (hx hs)
        obtain ⟨p₀, p₁, p₂, rfl⟩ := hs
        refine ⟨q₀ * p₀ + q₁ * r₀ + q₂ * t₀, q₀ * p₁ + q₁ * r₁ + q₂ * t₁,
          q₀ * p₂ + q₁ * r₂ + q₂ * t₂, ?_⟩
        simp only [map_add, map_mul]
        linear_combination aeval y q₁ * hr + aeval y q₂ * ht
      add_mem' := by
        rintro _ _ ⟨p₀, p₁, p₂, rfl⟩ ⟨q₀, q₁, q₂, rfl⟩
        refine ⟨p₀ + q₀, p₁ + q₁, p₂ + q₂, ?_⟩
        simp only [map_add]
        ring
      algebraMap_mem' := fun a => ⟨.C a, 0, 0, by simp⟩ }
  have hN : Algebra.adjoin A {x, y} ≤ N := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (rfl | rfl)
    · exact ⟨0, 1, 0, by simp⟩
    · exact ⟨.X, 0, 0, by simp⟩
  exact hN hs

/-- The Laurent polynomials are the direct sum of `A[T]` and `T⁻¹ A[T⁻¹]`. -/
theorem eq_zero_of_toLaurent {A : Type*} [CommRing A] {p q : Polynomial A}
    (h : toLaurent p + T (-1) * invert (toLaurent q) = 0) : p = 0 ∧ q = 0 := by
  have hq (q : Polynomial A) : trunc (T (-1) * invert (toLaurent q)) = 0 := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, mul_add, map_add, hp, hq, add_zero]
    | monomial n a =>
      rw [Polynomial.toLaurent_C_mul_T, map_mul invert, LaurentPolynomial.invert_C,
        LaurentPolynomial.invert_T, mul_left_comm, ← LaurentPolynomial.T_add,
        LaurentPolynomial.trunc_C_mul_T, if_neg (by omega)]
  have hp := congrArg trunc h
  rw [map_add, hq q, add_zero, Polynomial.trunc_toLaurent, map_zero] at hp
  refine ⟨hp, ?_⟩
  rw [hp, map_zero, zero_add, (LaurentPolynomial.isUnit_T _).mul_right_eq_zero,
    EmbeddingLike.map_eq_zero_iff] at h
  exact Polynomial.toLaurent_injective (h.trans (map_zero _).symm)

/-- The functions `1`, `x`, `x²` are linearly independent over the Laurent polynomials in `y`. -/
theorem eq_zero_of_adjoinRoot {L : Type*} [CommRing L] {P : Polynomial L} (hP : P.Monic)
    (hd : P.degree = 3) {c₀ c₁ c₂ : L}
    (h : AdjoinRoot.of P c₀ + AdjoinRoot.of P c₁ * AdjoinRoot.root P +
      AdjoinRoot.of P c₂ * AdjoinRoot.root P ^ 2 = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  let g : Polynomial L := .C c₂ * .X ^ 2 + .C c₁ * .X + .C c₀
  have hg : g = 0 := by
    by_contra h0
    refine hP.not_dvd_of_degree_lt h0 ?_ (AdjoinRoot.mk_eq_zero.1 ?_)
    · rw [hd]
      exact Polynomial.degree_quadratic_le.trans_lt (by norm_num)
    · simp only [g, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      linear_combination h
  have h0 := congrArg (Polynomial.coeff · 0) hg
  have h1 := congrArg (Polynomial.coeff · 1) hg
  have h2 := congrArg (Polynomial.coeff · 2) hg
  simp [g, Polynomial.coeff_X, Polynomial.coeff_C] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- The Weierstrass curve `V` has the equation `y² + 3bxy + y = x³`. -/
structure IsDeuring {A : Type*} [CommRing A] (V : Projective A) (b : A) : Prop where
  a₁ : V.a₁ = 3 * b
  a₂ : V.a₂ = 0
  a₃ : V.a₃ = 1
  a₄ : V.a₄ = 0
  a₆ : V.a₆ = 0

variable {A : Type u} [CommRing A] {V : Projective A} {b : A} (hV : IsDeuring V b)

include hV

/-- The base change of the curve has the same equation. -/
theorem IsDeuring.baseChange (B : Type*) [CommRing B] [Algebra A B] :
    IsDeuring (V⁄B) (algebraMap A B b) where
  a₁ := (congrArg (algebraMap A B) hV.a₁).trans (by rw [map_mul, map_ofNat])
  a₂ := (congrArg (algebraMap A B) hV.a₂).trans (map_zero _)
  a₃ := (congrArg (algebraMap A B) hV.a₃).trans (map_one _)
  a₄ := (congrArg (algebraMap A B) hV.a₄).trans (map_zero _)
  a₆ := (congrArg (algebraMap A B) hV.a₆).trans (map_zero _)

/-- The discriminant of the curve. -/
theorem IsDeuring.Δ : V.Δ = 27 * (b ^ 3 - 1) := by
  rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, hV.a₁, hV.a₂, hV.a₃, hV.a₄, hV.a₆]
  ring

/-- The homogeneous equation of the curve. -/
theorem IsDeuring.equation_iff {B : Type*} [CommRing B] [Algebra A B] {P : Fin 3 → B} :
    (V⁄B).Equation P ↔
      P 1 ^ 2 * P 2 + 3 * algebraMap A B b * P 0 * P 1 * P 2 + P 1 * P 2 ^ 2 = P 0 ^ 3 := by
  rw [equation_algebra_iff, hV.a₁, hV.a₂, hV.a₃, hV.a₄, hV.a₆, map_mul, map_ofNat, map_zero,
    map_one]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- The equation on the chart `Z ≠ 0`. -/
theorem IsDeuring.isPoint_two :
    IsPoint (algebraMap A (ChartRing V 2) b) (chartCoord V 2 0) (chartCoord V 2 1) := by
  have := hV.equation_iff.1 (equation_chartCoord V 2)
  rw [chartCoord_self] at this
  unfold IsPoint
  linear_combination this

/-- The equation on the chart `Y ≠ 0`. -/
theorem IsDeuring.isPoint_one :
    IsPoint (algebraMap A (ChartRing V 1) b) (chartCoord V 1 0) (chartCoord V 1 2) := by
  have := hV.equation_iff.1 (equation_chartCoord V 1)
  rw [chartCoord_self] at this
  unfold IsPoint
  linear_combination this

omit hV

/-- The coordinates generate the functions on a chart. -/
theorem adjoin_chartCoord (V : Projective A) (j : Fin 3) :
    Algebra.adjoin A (Set.range (chartCoord V j)) = ⊤ := by
  rw [← MvPolynomial.aeval_range, AlgHom.range_eq_top]
  intro f
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  exact ⟨p, (mk_eq_aeval V j p).symm⟩

variable (V)

/-- The functions on the chart `Z ≠ 0` are generated by `x` and `y`. -/
theorem mem_adjoin_two (f : ChartRing V 2) :
    f ∈ Algebra.adjoin A {chartCoord V 2 0, chartCoord V 2 1} := by
  have hf : f ∈ Algebra.adjoin A (Set.range (chartCoord V 2)) := adjoin_chartCoord V 2 ▸ trivial
  refine Algebra.adjoin_le ?_ hf
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Algebra.subset_adjoin (Or.inl rfl)
  · exact Algebra.subset_adjoin (Or.inr rfl)
  · exact (chartCoord_self V 2).symm ▸ one_mem _

/-- The functions on the chart `Y ≠ 0` are generated by `x / y` and `1 / y`. -/
theorem mem_adjoin_one (f : ChartRing V 1) :
    f ∈ Algebra.adjoin A {chartCoord V 1 0, chartCoord V 1 2} := by
  have hf : f ∈ Algebra.adjoin A (Set.range (chartCoord V 1)) := adjoin_chartCoord V 1 ▸ trivial
  refine Algebra.adjoin_le ?_ hf
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Algebra.subset_adjoin (Or.inl rfl)
  · exact (chartCoord_self V 1).symm ▸ one_mem _
  · exact Algebra.subset_adjoin (Or.inr rfl)

/-- Functions on the chart `Z ≠ 0`, restricted to the overlap. -/
def restrictTwo : ChartRing V 2 →ₐ[A] OverlapRing V 2 1 := IsScalarTower.toAlgHom A _ _

/-- Functions on the chart `Y ≠ 0`, restricted to the overlap. -/
def restrictOne : ChartRing V 1 →ₐ[A] OverlapRing V 2 1 :=
  (transition V 2 1).comp (IsScalarTower.toAlgHom A _ _)

/-- The change of coordinates between the two charts. -/
theorem restrictTwo_mul_restrictOne (k : Fin 3) :
    restrictTwo V (chartCoord V 2 1) * restrictOne V (chartCoord V 1 k) =
      restrictTwo V (chartCoord V 2 k) := by
  have := transition_overlapCoord V 2 1 k
  exact (congrArg (restrictTwo V (chartCoord V 2 1) * ·) this).trans (overlapCoord'_mul V 2 1 k)

/-- The coordinates `1 / y` and `y` are inverse to each other on the overlap. -/
theorem restrictOne_mul_restrictTwo :
    restrictOne V (chartCoord V 1 2) * restrictTwo V (chartCoord V 2 1) = 1 := by
  rw [mul_comm, restrictTwo_mul_restrictOne, chartCoord_self, map_one]

variable {V} in
/-- Up to functions on the charts, a function on the overlap is a multiple of `x² / y`. -/
theorem IsDeuring.exists_eq_add (hV : IsDeuring V b) (s : OverlapRing V 2 1) : ∃ s₀ s₁ a,
    s = restrictOne V s₀ + restrictTwo V s₁ + algebraMap A (OverlapRing V 2 1) a *
      (restrictTwo V (chartCoord V 2 0) ^ 2 * restrictOne V (chartCoord V 1 2)) := by
  have hy := restrictOne_mul_restrictTwo V
  have ht := restrictTwo_mul_restrictOne V 0
  set x := restrictTwo V (chartCoord V 2 0) with hx
  set y := restrictTwo V (chartCoord V 2 1)
  set t := restrictOne V (chartCoord V 1 0)
  set w := restrictOne V (chartCoord V 1 2)
  let N : Submodule A (OverlapRing V 2 1) := (restrictOne V).toLinearMap.range ⊔
    (restrictTwo V).toLinearMap.range ⊔ Submodule.span A {x ^ 2 * w}
  have h0 (s) : restrictOne V s ∈ N := Submodule.mem_sup_left (Submodule.mem_sup_left ⟨s, rfl⟩)
  have h1 (s) : restrictTwo V s ∈ N := Submodule.mem_sup_left (Submodule.mem_sup_right ⟨s, rfl⟩)
  have hwx : w * x = t := by linear_combination t * hy - w * ht
  have hm (k n i : ℕ) (hi : i ≤ 2) : y ^ k * (w ^ n * x ^ i) ∈ N := by
    rcases le_or_gt n k with hnk | hnk
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hnk
      have : y ^ (m + n) * (w ^ n * x ^ i) =
          restrictTwo V (chartCoord V 2 1 ^ m * chartCoord V 2 0 ^ i) := by
        rw [pow_add, mul_assoc, ← mul_assoc (y ^ n), ← mul_pow, mul_comm y, hy, one_pow, one_mul,
          map_mul, map_pow, map_pow]
      rw [this]
      exact h1 _
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnk
      have : y ^ k * (w ^ (k + m + 1) * x ^ i) = w ^ (m + 1) * x ^ i := by
        rw [add_assoc, pow_add, mul_assoc, ← mul_assoc (y ^ k), ← mul_pow, mul_comm y, hy, one_pow,
          one_mul]
      rw [this]
      interval_cases i
      · rw [pow_zero, mul_one, ← map_pow]
        exact h0 _
      · rw [pow_one, pow_succ, mul_assoc, hwx, ← map_pow, ← map_mul]
        exact h0 _
      · obtain _ | m := m
        · refine Submodule.mem_sup_right (Submodule.subset_span ?_)
          rw [zero_add, pow_one, mul_comm]
          rfl
        · have : w ^ (m + 1 + 1) * x ^ 2 = w ^ m * (w * x) ^ 2 := by ring
          rw [this, hwx, ← map_pow, ← map_pow, ← map_mul]
          exact h0 _
  have hp (p : Polynomial A) (n i : ℕ) (hi : i ≤ 2) : aeval y p * (w ^ n * x ^ i) ∈ N := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, add_mul]
      exact N.add_mem hp hq
    | monomial k a =>
      rw [Polynomial.aeval_monomial, mul_assoc, ← Algebra.smul_def]
      exact N.smul_mem a (hm k n i hi)
  have hs : s ∈ N := by
    obtain ⟨n, f, hf⟩ := IsLocalization.Away.surj (chartCoord V 2 1) s
    obtain ⟨p₀, p₁, p₂, hp'⟩ := exists_polynomials hV.isPoint_two (mem_adjoin_two V f)
    have hf' : s * y ^ n = restrictTwo V f := hf
    have hsf : s = restrictTwo V f * w ^ n := by
      rw [← hf', mul_assoc, ← mul_pow, mul_comm y, hy, one_pow, mul_one]
    have hfy (p : Polynomial A) : restrictTwo V (aeval (chartCoord V 2 1) p) = aeval y p :=
      (Polynomial.aeval_algHom_apply _ _ _).symm
    have : s = aeval y p₀ * (w ^ n * x ^ 0) + aeval y p₁ * (w ^ n * x ^ 1) +
        aeval y p₂ * (w ^ n * x ^ 2) := by
      rw [hsf, hp', map_add, map_add, map_mul, map_mul, map_pow, hfy, hfy, hfy, ← hx]
      ring
    rw [this]
    exact N.add_mem (N.add_mem (hp _ _ _ (by norm_num)) (hp _ _ _ (by norm_num)))
      (hp _ _ _ le_rfl)
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.1 hs
  obtain ⟨_, ⟨s₀, rfl⟩, _, ⟨s₁, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨s₀, s₁, a, by rw [Algebra.smul_def]; rfl⟩

/-- The equation of the curve as a cubic polynomial in `x` over the Laurent polynomials in `y`. -/
def cubic (b : A) : Polynomial (LaurentPolynomial A) :=
  Cubic.toPoly ⟨1, 0, -LaurentPolynomial.C (3 * b) * T 1, -(T 2 + T 1)⟩

variable {V} in
/-- The functions on the overlap map to the cubic extension of the Laurent polynomials in `y`. -/
theorem IsDeuring.exists_algHom (hV : IsDeuring V b) :
    ∃ φ : OverlapRing V 2 1 →ₐ[A] AdjoinRoot (cubic b),
      φ (restrictTwo V (chartCoord V 2 0)) = AdjoinRoot.root (cubic b) ∧
      φ (restrictTwo V (chartCoord V 2 1)) = AdjoinRoot.of (cubic b) (T 1) := by
  have h : AdjoinRoot.mk (cubic b) (Cubic.toPoly
      ⟨1, 0, -LaurentPolynomial.C (3 * b) * T 1, -(T 2 + T 1)⟩) = 0 := AdjoinRoot.mk_self
  simp only [Cubic.toPoly, map_add, map_mul, map_pow, map_neg, map_one, map_zero, AdjoinRoot.mk_X,
    AdjoinRoot.mk_C] at h
  let P : Fin 3 → AdjoinRoot (cubic b) := ![AdjoinRoot.root _, AdjoinRoot.of _ (T 1), 1]
  have hP : (V⁄(AdjoinRoot (cubic b))).Equation P := by
    have hA : algebraMap A (AdjoinRoot (cubic b)) b =
      AdjoinRoot.of _ (LaurentPolynomial.C b) := rfl
    have hT : AdjoinRoot.of (cubic b) (T 2) = AdjoinRoot.of (cubic b) (T 1) ^ 2 := by
      rw [← map_pow, LaurentPolynomial.T_pow]
      rfl
    rw [hT, map_ofNat, map_ofNat] at h
    rw [hV.equation_iff, hA]
    change AdjoinRoot.of (cubic b) (T 1) ^ 2 * 1 + 3 * AdjoinRoot.of _ (LaurentPolynomial.C b) *
      AdjoinRoot.root _ * AdjoinRoot.of (cubic b) (T 1) * 1 + AdjoinRoot.of (cubic b) (T 1) * 1 ^ 2
        = AdjoinRoot.root _ ^ 3
    linear_combination -h
  refine ⟨overlapLift P hP rfl ((LaurentPolynomial.isUnit_T 1).map _), ?_, ?_⟩
  · exact overlapLift_overlapCoord P hP rfl _ 0
  · exact overlapLift_overlapCoord P hP rfl _ 1

variable {V} in
/-- No multiple of the function `x² / y` on the overlap is a sum of functions on the charts, and the
functions on the whole curve are constant. -/
theorem IsDeuring.eq_zero_of_add (hV : IsDeuring V b) {s₀ : ChartRing V 1} {s₁ : ChartRing V 2}
    {a : A} (h : restrictOne V s₀ + restrictTwo V s₁ + algebraMap A (OverlapRing V 2 1) a *
      (restrictTwo V (chartCoord V 2 0) ^ 2 * restrictOne V (chartCoord V 1 2)) = 0) :
    a = 0 ∧ ∃ a', s₀ = algebraMap A _ a' ∧ s₁ = algebraMap A _ (-a') := by
  nontriviality A
  obtain ⟨φ, hφx, hφy⟩ := hV.exists_algHom
  obtain ⟨p₀, p₁, p₂, rfl⟩ := exists_polynomials hV.isPoint_two (mem_adjoin_two V s₁)
  obtain ⟨q₀, q₁, q₂, rfl⟩ := exists_polynomials hV.isPoint_one (mem_adjoin_one V s₀)
  have hT : AdjoinRoot.of (cubic b) (T (-1)) * AdjoinRoot.of (cubic b) (T 1) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]
  have hφw : φ (restrictOne V (chartCoord V 1 2)) = AdjoinRoot.of (cubic b) (T (-1)) := by
    have := congrArg φ (restrictOne_mul_restrictTwo V)
    rw [map_mul, hφy, map_one] at this
    exact left_inv_eq_right_inv this ((mul_comm _ _).trans hT)
  have hφt : φ (restrictOne V (chartCoord V 1 0)) =
      AdjoinRoot.root (cubic b) * AdjoinRoot.of (cubic b) (T (-1)) := by
    have := congrArg φ (restrictTwo_mul_restrictOne V 0)
    rw [map_mul, hφy, hφx] at this
    rw [← this]
    linear_combination (-φ (restrictOne V (chartCoord V 1 0))) * hT
  have hp (p : Polynomial A) : φ (restrictTwo V (aeval (chartCoord V 2 1) p)) =
      AdjoinRoot.of (cubic b) (toLaurent p) := by
    have : ((φ.comp (restrictTwo V)).comp (aeval (chartCoord V 2 1))) =
        (AdjoinRoot.ofAlgHom A (cubic b)).comp Polynomial.toLaurentAlg :=
      Polynomial.algHom_ext (by simp [hφy])
    exact congrArg (· p) this
  have hq (p : Polynomial A) : φ (restrictOne V (aeval (chartCoord V 1 2) p)) =
      AdjoinRoot.of (cubic b) (invert (toLaurent p)) := by
    have : ((φ.comp (restrictOne V)).comp (aeval (chartCoord V 1 2))) =
        ((AdjoinRoot.ofAlgHom A (cubic b)).comp (invert (R := A)).toAlgHom).comp
          Polynomial.toLaurentAlg :=
      Polynomial.algHom_ext (by simp [hφw])
    exact congrArg (· p) this
  have h' := congrArg φ h
  simp only [map_add, map_mul, map_pow, hp, hq, hφw, hφt, hφx, AlgHom.commutes, map_zero] at h'
  have hm : (cubic b).Monic := Cubic.monic_of_a_eq_one'
  have hd : (cubic b).degree = 3 := Cubic.degree_of_a_ne_zero' one_ne_zero
  obtain ⟨h0, h1, h2⟩ := eq_zero_of_adjoinRoot hm hd
    (c₀ := toLaurent p₀ + invert (toLaurent q₀))
    (c₁ := toLaurent p₁ + T (-1) * invert (toLaurent q₁))
    (c₂ := toLaurent p₂ + T (-1) * invert (toLaurent (.C a + .X * q₂))) (by
      have ha : algebraMap A (AdjoinRoot (cubic b)) a =
        AdjoinRoot.of _ (LaurentPolynomial.C a) := rfl
      rw [ha] at h'
      rw [← h']
      simp only [map_add, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
        LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
      ring)
  obtain ⟨rfl, rfl⟩ := eq_zero_of_toLaurent h1
  obtain ⟨rfl, h3⟩ := eq_zero_of_toLaurent h2
  have ha : a = 0 := by simpa using congrArg (Polynomial.coeff · 0) h3
  have hq₂ : q₂ = 0 := by
    rw [ha, map_zero, zero_add] at h3
    exact (Polynomial.isRegular_X.left.mul_left_eq_zero_iff).1 h3
  have hp₀ := p₀.divX_mul_X_add
  obtain ⟨h4, h5⟩ := eq_zero_of_toLaurent (p := p₀.divX) (q := .C (p₀.coeff 0) + q₀) (by
    have hT' : (T (-1) * T 1 : LaurentPolynomial A) = 1 := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    rw [← hp₀, map_add, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X] at h0
    rw [map_add, map_add, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
    linear_combination T (-1) * h0 - toLaurent p₀.divX * hT')
  rw [h4, zero_mul, zero_add] at hp₀
  refine ⟨ha, -p₀.coeff 0, ?_, ?_⟩
  · rw [eq_neg_of_add_eq_zero_right h5, hq₂]
    simp
  · rw [← hp₀]
    simp

end FurtherNotions.WeierstrassScheme.Deuring
