/-
The Askey–Wilson operator on the symmetric Laurent polynomials and its eigenvectors.
-/
import Canon.Lemmas.FurtherNotions.RankOneDAHA.Spherical
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Askey–Wilson polynomials

At `t₃ = t₄ = 1` the Askey–Wilson operator keeps the symmetric Laurent polynomials. It sends
`X ^ n + X ^ (-n)` to its multiple by `λ n = t₁ q ^ (-2 n) + t₁⁻¹ q ^ (2 n)` plus terms of lower
degree. So over a field it is diagonalisable there as soon as the `λ n` are distinct; its
eigenvectors are the Askey–Wilson polynomials.

## Main definitions

* `FurtherNotions.RankOneDAHA.symmetricPolynomials R`: the symmetric Laurent polynomials.
* `FurtherNotions.RankOneDAHA.symmetricBasis R`: their basis `1, X + X⁻¹, X² + X⁻², …`.
* `FurtherNotions.RankOneDAHA.askeyWilsonValue q t₁ n`: the eigenvalue `λ n`.

## Main results

* `FurtherNotions.RankOneDAHA.exists_eigenbasis_of_triangular`: triangular operators with distinct
  diagonal entries are diagonalisable.
* `FurtherNotions.RankOneDAHA.exists_rationalAction_askeyWilson`: the Askey–Wilson operator is
  triangular with the diagonal entries `λ n`.
* `FurtherNotions.RankOneDAHA.askeyWilsonValue_injective`: for generic parameters these are distinct.
* `FurtherNotions.RankOneDAHA.exists_basis_askeyWilson`: the Askey–Wilson polynomials.
-/

open Skein LaurentPolynomial DAHA.RankOne

noncomputable section

namespace FurtherNotions.RankOneDAHA

section Triangular

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An operator that is triangular in a basis, with distinct diagonal entries, has a basis of
eigenvectors, triangular in the first one. -/
theorem exists_eigenbasis_of_triangular (f : Module.End K V) (b : Module.Basis ℕ K V) {c : ℕ → K}
    (hc : Function.Injective c)
    (h : ∀ n, f (b n) - c n • b n ∈ Submodule.span K (b '' Set.Iio n)) :
    ∃ p : Module.Basis ℕ K V, ∀ n, f (p n) = c n • p n ∧
      p n - b n ∈ Submodule.span K (b '' Set.Iio n) := by
  -- the eigenvectors, one degree after the other
  have key : ∀ n, ∃ v, f v = c n • v ∧ v - b n ∈ Submodule.span K (b '' Set.Iio n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      choose! w hw using ih
      have hspan : Submodule.span K (b '' Set.Iio n) ≤ Submodule.span K (w '' Set.Iio n) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        induction i using Nat.strong_induction_on with
        | _ i ihi =>
          have h1 : Submodule.span K (b '' Set.Iio i) ≤ Submodule.span K (w '' Set.Iio n) := by
            rw [Submodule.span_le]
            rintro _ ⟨j, hj, rfl⟩
            exact ihi j hj ((Set.mem_Iio.1 hj).trans hi)
          have h2 := sub_mem (Submodule.subset_span (Set.mem_image_of_mem w hi)) (h1 (hw i hi).2)
          rwa [sub_sub_cancel] at h2
      -- on what lies below, `f - c n` is onto
      have hsurj : ∀ x ∈ Submodule.span K (w '' Set.Iio n),
          ∃ y ∈ Submodule.span K (b '' Set.Iio n), f y - c n • y = x := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, hi, rfl⟩ := hx
          have hne : c i - c n ≠ 0 := sub_ne_zero.2 fun e => (ne_of_lt hi) (hc e)
          refine ⟨(c i - c n)⁻¹ • w i, Submodule.smul_mem _ _ ?_, ?_⟩
          · have hsub := Set.image_mono (f := b) (Set.Iio_subset_Iio (le_of_lt hi))
            have h1 := add_mem (Submodule.span_mono hsub (hw i hi).2)
              (Submodule.subset_span (s := b '' Set.Iio n) ⟨i, hi, rfl⟩)
            rwa [sub_add_cancel] at h1
          · rw [map_smul, (hw i hi).1, smul_comm (c n), ← smul_sub, ← sub_smul, smul_smul,
              inv_mul_cancel₀ hne, one_smul]
        | zero => exact ⟨0, zero_mem _, by simp⟩
        | add x y _ _ hx hy =>
          obtain ⟨x', hx', ex⟩ := hx
          obtain ⟨y', hy', ey⟩ := hy
          exact ⟨x' + y', add_mem hx' hy', by rw [map_add, smul_add, ← ex, ← ey]; abel⟩
        | smul a x _ hx =>
          obtain ⟨x', hx', ex⟩ := hx
          exact ⟨a • x', Submodule.smul_mem _ _ hx', by
            rw [map_smul, smul_comm (c n), ← smul_sub, ex]⟩
      obtain ⟨y, hy, ey⟩ := hsurj _ (hspan (h n))
      refine ⟨b n - y, ?_, by simpa using neg_mem hy⟩
      rw [map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub, ey]
  choose p hp hpb using key
  have hne : ∀ n, p n ≠ 0 := fun n h0 => by
    have h1 := hpb n
    rw [h0, zero_sub] at h1
    exact b.linearIndependent.notMem_span_image (s := Set.Iio n) (x := n) (by simp)
      (by simpa using neg_mem h1)
  have hli : LinearIndependent K p := Module.End.eigenvectors_linearIndependent' f c hc p
    fun n => ⟨Module.End.mem_eigenspace_iff.2 (hp n), hne n⟩
  have htop : ⊤ ≤ Submodule.span K (Set.range p) := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Nat.strong_induction_on with
    | _ i ihi =>
      have h1 : Submodule.span K (b '' Set.Iio i) ≤ Submodule.span K (Set.range p) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        exact ihi j hj
      have h2 := sub_mem (Submodule.subset_span (Set.mem_range_self i)) (h1 (hpb i))
      rwa [sub_sub_cancel] at h2
  exact ⟨Module.Basis.mk hli htop, fun n => by simp [hp, hpb]⟩

end Triangular

section Symmetric

variable {R : Type*} [CommRing R]

variable (R) in
/-- The symmetric Laurent polynomials, those with `f(X⁻¹) = f(X)`. -/
def symmetricPolynomials : Submodule R R[T;T⁻¹] :=
  LinearMap.eqLocus (invert (R := R)).toLinearMap LinearMap.id

variable (q t₁ t₂ : Rˣ)

/-- The eigenvalue `t₁ q ^ (-2 n) + t₁⁻¹ q ^ (2 n)` of the Askey–Wilson operator. -/
def askeyWilsonValue (n : ℕ) : R :=
  ((t₁ * q ^ (-2 * n : ℤ) : Rˣ) : R) + ((t₁⁻¹ * q ^ (2 * n : ℤ) : Rˣ) : R)

/-- The affine reflection at a power of the variable. -/
theorem polynomialReflection_T (n : ℤ) :
    polynomialReflection q (T n) = ((q ^ (-2 * n) : Rˣ) : R) • T (-n) := by
  rw [polynomialReflection, AlgHom.comp_apply, scaleVar_T, map_smul, ← zpow_mul]
  exact congrArg _ (invert_T n)

/-- The difference of `X ^ n + X ^ (-n)` and its affine reflection is a multiple of
`q⁻¹ X⁻¹ - q X`. -/
theorem sub_polynomialReflection_add (n : ℕ) :
    (T n + T (-n) : R[T;T⁻¹]) - polynomialReflection q (T n + T (-n)) =
      (((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1) *
        ((((q ^ n : Rˣ) : R) - ((q⁻¹ ^ n : Rˣ) : R)) •
          ∑ i ∈ Finset.range n, ((q ^ (n - 1 - 2 * i : ℤ) : Rˣ) : R) • T (n - 1 - 2 * i : ℤ)) := by
  have h : ∀ i : ℕ, (((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1 : R[T;T⁻¹]) *
      (((q ^ (n - 1 - 2 * i : ℤ) : Rˣ) : R) • T (n - 1 - 2 * i : ℤ)) =
        ((q ^ (n - 2 * (i + 1 : ℕ) : ℤ) : Rˣ) : R) • T (n - 2 * (i + 1 : ℕ) : ℤ) -
          ((q ^ (n - 2 * i : ℤ) : Rˣ) : R) • T (n - 2 * i : ℤ) := fun i => by
    rw [sub_mul, smul_mul_smul_comm, smul_mul_smul_comm, ← T_add, ← T_add, ← Units.val_mul,
      ← Units.val_mul, ← zpow_neg_one, ← zpow_add, ← zpow_one_add]
    push_cast
    ring_nf
  rw [mul_smul_comm, Finset.mul_sum, Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_range_sub (fun i : ℕ => ((q ^ (n - 2 * i : ℤ) : Rˣ) : R) • (T (n - 2 * i : ℤ) :
      R[T;T⁻¹])), map_add, polynomialReflection_T, polynomialReflection_T]
  have e1 : ((q ^ (-2 * n : ℤ) : Rˣ) : R) = ((q⁻¹ ^ n : Rˣ) : R) * ((q⁻¹ ^ n : Rˣ) : R) := by
    rw [← Units.val_mul, ← pow_add, inv_pow, ← zpow_natCast, ← zpow_neg]
    push_cast
    ring_nf
  have e2 : ((q ^ (-2 * -n : ℤ) : Rˣ) : R) = ((q ^ n : Rˣ) : R) * ((q ^ n : Rˣ) : R) := by
    rw [← Units.val_mul, ← pow_add, ← zpow_natCast]
    push_cast
    ring_nf
  have e3 : ((q ^ n : Rˣ) : R) * ((q⁻¹ ^ n : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
  have e4 : (n - 2 * n : ℤ) = -n := by ring
  have e5 : ((q ^ (-n : ℤ) : Rˣ) : R) = ((q⁻¹ ^ n : Rˣ) : R) := by
    rw [zpow_neg, inv_pow, zpow_natCast]
  have e6 : (n - 2 * (0 : ℕ) : ℤ) = n := by simp
  rw [e1, e2, e4, e5, e6, zpow_natCast, neg_neg]
  generalize ((q ^ n : Rˣ) : R) = a at *
  generalize ((q⁻¹ ^ n : Rˣ) : R) = b at *
  match_scalars
  · linear_combination -e3
  · linear_combination -e3

variable (R) in
/-- A symmetric Laurent polynomial lies among those when it does. -/
theorem mem_symmetricPolynomials {f : R[T;T⁻¹]} : f ∈ symmetricPolynomials R ↔ invert f = f :=
  Iff.rfl

variable (R) in
/-- The symmetric polynomial `X ^ n + X ^ (-n)`, or `1` for `n = 0`. -/
def symmetricMonomial (n : ℕ) : symmetricPolynomials R :=
  if n = 0 then ⟨1, (mem_symmetricPolynomials R).2 (map_one _)⟩ else ⟨T n + T (-n), by
    rw [mem_symmetricPolynomials, map_add, invert_T, invert_T, neg_neg, add_comm]⟩

variable (R) in
/-- The coefficients of a symmetric Laurent polynomial at the powers `X ^ n` with `n ≥ 0`. -/
def symmetricCoefficients : symmetricPolynomials R →ₗ[R] (ℕ →₀ R) where
  toFun f := f.1.coeff.comapDomain (Nat.cast : ℕ → ℤ) Nat.cast_injective.injOn
  map_add' f g := by ext; simp
  map_smul' a f := by ext; simp

/-- The coefficients of the monomials. -/
theorem symmetricCoefficients_symmetricMonomial (n : ℕ) :
    symmetricCoefficients R (symmetricMonomial R n) = Finsupp.single n 1 := by
  ext m
  show (symmetricMonomial R n).1.coeff m = _
  rw [symmetricMonomial, Finsupp.single_apply]
  split_ifs with h0 hm hm
  · simp [← T_zero, ← hm, h0]
  · have : (0 : ℤ) ≠ m := by omega
    simp [← T_zero, T_apply, this]
  · obtain rfl := hm
    simp [T_apply, h0]
  · have h1 : (-n : ℤ) ≠ m := by omega
    have h2 : (n : ℤ) ≠ m := by omega
    simp [T_apply, h1, h2]

variable (R) in
/-- The symmetric monomials are a basis of the symmetric Laurent polynomials. -/
def symmetricBasis : Module.Basis ℕ R (symmetricPolynomials R) :=
  .ofRepr <| LinearEquiv.ofBijective (symmetricCoefficients R) <| by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (LaurentPolynomial.ext ?_)
      have h0 : ∀ n : ℕ, f.1.coeff n = 0 := fun n => DFunLike.congr_fun hf n
      have hs : ∀ n : ℤ, f.1.coeff (-n) = f.1.coeff n := fun n => by
        rw [← invert_apply, (mem_symmetricPolynomials R).1 f.2]
      intro n
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact h0 m
      · exact (hs m).trans (h0 m)
    · intro c
      induction c using Finsupp.induction_linear with
      | zero => exact ⟨0, map_zero _⟩
      | add c d hc hd =>
        obtain ⟨f, rfl⟩ := hc
        obtain ⟨g, rfl⟩ := hd
        exact ⟨f + g, map_add _ _ _⟩
      | single n a =>
        exact ⟨a • symmetricMonomial R n, by
          rw [map_smul, symmetricCoefficients_symmetricMonomial, Finsupp.smul_single, smul_eq_mul,
            mul_one]⟩

/-- The vectors of the basis. -/
theorem symmetricBasis_apply (n : ℕ) : symmetricBasis R n = symmetricMonomial R n := by
  refine (symmetricBasis R).repr.injective (((symmetricBasis R).repr_self n).trans ?_)
  exact (symmetricCoefficients_symmetricMonomial n).symm

/-- The powers `X ^ j + X ^ (-j)` with `|j| < n` lie in the span of the monomials below `n`. -/
theorem add_mem_map_span {j : ℤ} {n : ℕ} (h : j.natAbs < n) :
    (T j + T (-j) : R[T;T⁻¹]) ∈
      (Submodule.span R (symmetricBasis R '' Set.Iio n)).map (symmetricPolynomials R).subtype := by
  have hm : symmetricMonomial R j.natAbs ∈ Submodule.span R (symmetricBasis R '' Set.Iio n) :=
    Submodule.subset_span ⟨_, h, symmetricBasis_apply _⟩
  rcases eq_or_ne j 0 with rfl | hj
  · refine ⟨(2 : R) • _, Submodule.smul_mem _ _ hm, ?_⟩
    simp [symmetricMonomial, two_smul, one_add_one_eq_two]
  · refine ⟨_, hm, ?_⟩
    rw [symmetricMonomial, if_neg (by simpa using hj)]
    show T (j.natAbs : ℤ) + T (-(j.natAbs : ℤ)) = _
    rcases j.natAbs_eq with e | e
    · rw [← e]
    · rw [show ((j.natAbs : ℕ) : ℤ) = -j by omega, neg_neg, add_comm]

variable [IsDomain R]

/-- The Askey–Wilson operator on a symmetric polynomial, by the value of `T₀`. -/
theorem rationalAction_askeyWilson {f g : R[T;T⁻¹]} (hf : invert f = f)
    (hg : rationalAction q (affineHeckeOperator q t₁ t₂) (ofPolynomial R f) = ofPolynomial R g) :
    rationalAction q (askeyWilson q t₁ t₂) (ofPolynomial R f) =
      ofPolynomial R (invert g + g - ((t₁ : R) - ↑t₁⁻¹) • f) := by
  have hs := rationalAction_s q f
  rw [hf] at hs
  have e : askeyWilson q t₁ t₂ = toDifferenceAlgebra q (s q) * affineHeckeOperator q t₁ t₂ +
      (affineHeckeOperator q t₁ t₂ - algebraMap R _ ((t₁ : R) - ↑t₁⁻¹)) *
        toDifferenceAlgebra q (s q) := rfl
  rw [e, map_add, map_mul, map_mul, map_sub (rationalAction q), AlgHom.commutes,
    LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hs, LinearMap.sub_apply, hg,
    rationalAction_s, Module.algebraMap_end_apply, map_sub (ofPolynomial R),
    map_add (ofPolynomial R), map_smul (ofPolynomial R), add_sub_assoc]

omit [IsDomain R] in
/-- A term of the numerator of `T₀`, made symmetric. -/
theorem invert_mul_add_mul (x y c : R) (j : ℤ) :
    invert ((x • T 1 + y • T 0) * (c • T j)) + (x • T 1 + y • T 0) * (c • T j) =
      (x * c) • (T (j + 1) + T (-(j + 1))) + (y * c) • (T j + T (-j) : R[T;T⁻¹]) := by
  rw [add_mul, smul_mul_smul_comm, smul_mul_smul_comm, ← T_add, ← T_add, map_add, map_smul,
    map_smul, invert_T, invert_T, add_comm 1 j, zero_add]
  module

/-- The Askey–Wilson operator is triangular: it sends `X ^ n + X ^ (-n)` to a multiple plus terms of
lower degree. -/
theorem exists_rationalAction_askeyWilson (n : ℕ) :
    ∃ v ∈ Submodule.span R (symmetricBasis R '' Set.Iio n),
      rationalAction q (askeyWilson q t₁ t₂) (ofPolynomial R (symmetricBasis R n)) =
        ofPolynomial R ↑(askeyWilsonValue q t₁ n • symmetricBasis R n + v) := by
  rcases n with - | n
  · refine ⟨0, zero_mem _, ?_⟩
    have h1 : ((symmetricBasis R 0 : symmetricPolynomials R) : R[T;T⁻¹]) = 1 := by
      rw [symmetricBasis_apply]; rfl
    have h0 := rationalAction_affineHeckeOperator q t₁ t₂ (f := 1) (d := 0) (by simp)
    rw [add_zero, Submodule.coe_smul, h1, rationalAction_askeyWilson q t₁ t₂ (map_one _) h0]
    congr 1
    simp only [askeyWilsonValue, map_one, mul_zero, sub_zero, Nat.cast_zero, zpow_zero, mul_one,
      map_smul]
    module
  · set S := (Submodule.span R (symmetricBasis R '' Set.Iio (n + 1))).map
      (symmetricPolynomials R).subtype with hS
    have hm : ((symmetricBasis R (n + 1) : symmetricPolynomials R) : R[T;T⁻¹]) =
        T (n + 1 : ℕ) + T (-(n + 1 : ℕ)) := by
      rw [symmetricBasis_apply]; rfl
    have hT := rationalAction_affineHeckeOperator q t₁ t₂ (sub_polynomialReflection_add q (n + 1))
    have hL := rationalAction_askeyWilson q t₁ t₂
      (by rw [map_add, invert_T, invert_T, neg_neg, add_comm]) hT
    suffices h : ∃ v ∈ S, rationalAction q (askeyWilson q t₁ t₂)
        (ofPolynomial R (symmetricBasis R (n + 1))) =
          ofPolynomial R (askeyWilsonValue q t₁ (n + 1) • ↑(symmetricBasis R (n + 1)) + v) by
      obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := h
      exact ⟨v, hv, h⟩
    rw [hm]
    refine ⟨_, ?_, hL.trans (congrArg (ofPolynomial R) (sub_eq_iff_eq_add'.1 rfl))⟩
    set a := ((q ^ (n + 1) : Rˣ) : R) with ha
    set b := ((q⁻¹ ^ (n + 1) : Rˣ) : R) with hb
    set x := (q : R) * (t₁ - ↑t₁⁻¹) with hx
    set y := (t₂ : R) - ↑t₂⁻¹ with hy
    have hsum : ∀ (c : ℕ → R) (j : ℕ → ℤ), invert ((x • T 1 + y • T 0) *
          ((a - b) • ∑ i ∈ Finset.range (n + 1), c i • (T (j i) : R[T;T⁻¹]))) +
        (x • T 1 + y • T 0) * ((a - b) • ∑ i ∈ Finset.range (n + 1), c i • T (j i)) =
          (a - b) • ∑ i ∈ Finset.range (n + 1), ((x * c i) • (T (j i + 1) + T (-(j i + 1))) +
            (y * c i) • (T (j i) + T (-(j i)))) := fun c j => by
      rw [mul_smul_comm, map_smul, ← smul_add, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => invert_mul_add_mul x y _ _)
    have h1 := hsum (fun i => ((q ^ ((n + 1 : ℕ) - 1 - 2 * i : ℤ) : Rˣ) : R))
      fun i => ((n + 1 : ℕ) - 1 - 2 * i : ℤ)
    beta_reduce at h1
    generalize (x • T 1 + y • T 0) * ((a - b) • ∑ i ∈ Finset.range (n + 1), (_ : R[T;T⁻¹])) = D
      at h1 ⊢
    have hP : ∑ i ∈ Finset.range n, (x * ((q ^ ((n + 1 : ℕ) - 1 - 2 * (i + 1 : ℕ) : ℤ) : Rˣ) : R)) •
        (T ((n + 1 : ℕ) - 1 - 2 * (i + 1 : ℕ) + 1 : ℤ) +
          T (-((n + 1 : ℕ) - 1 - 2 * (i + 1 : ℕ) + 1) : ℤ)) ∈ S :=
      sum_mem fun i hi => S.smul_mem _ (add_mem_map_span (by have := Finset.mem_range.1 hi; omega))
    have hQ : ∑ i ∈ Finset.range (n + 1), (y * ((q ^ ((n + 1 : ℕ) - 1 - 2 * i : ℤ) : Rˣ) : R)) •
        (T ((n + 1 : ℕ) - 1 - 2 * i : ℤ) + T (-((n + 1 : ℕ) - 1 - 2 * i) : ℤ)) ∈ S :=
      sum_mem fun i hi => S.smul_mem _ (add_mem_map_span (by have := Finset.mem_range.1 hi; omega))
    have e0 : ((n + 1 : ℕ) - 1 - 2 * (0 : ℕ) + 1 : ℤ) = (n + 1 : ℕ) := by push_cast; ring
    have e1 : x * ((q ^ ((n + 1 : ℕ) - 1 - 2 * (0 : ℕ) : ℤ) : Rˣ) : R) =
        (t₁ - ((t₁⁻¹ : Rˣ) : R)) * a := by
      rw [hx, mul_comm (q : R), mul_assoc, ← Units.val_mul, ← zpow_one_add, add_comm, e0,
        zpow_natCast]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ', e0, e1] at h1
    convert S.smul_mem (-(a - b)) (add_mem hP hQ) using 1
    generalize ∑ i ∈ Finset.range n, (x * _) • (_ : R[T;T⁻¹]) = P at h1 ⊢
    generalize ∑ i ∈ Finset.range (n + 1), (y * _) • (_ : R[T;T⁻¹]) = Q at h1 ⊢
    have h2 : ((q ^ (-2 * (n + 1 : ℕ) : ℤ) : Rˣ) : R) = b * b := by
      rw [hb, ← Units.val_mul, ← pow_add, inv_pow, ← zpow_natCast, ← zpow_neg]
      push_cast
      ring_nf
    have h3 : ((q ^ (2 * (n + 1 : ℕ) : ℤ) : Rˣ) : R) = a * a := by
      rw [ha, ← Units.val_mul, ← pow_add, ← zpow_natCast]
      push_cast
      ring_nf
    have hab : a * b = 1 := by
      rw [ha, hb, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
    rw [map_add (polynomialReflection q), polynomialReflection_T, polynomialReflection_T, neg_neg,
      show -2 * -((n + 1 : ℕ) : ℤ) = 2 * (n + 1 : ℕ) by ring, askeyWilsonValue, Units.val_mul,
      Units.val_mul, h2, h3, map_sub, map_smul, map_add, map_smul, map_smul, invert_T, invert_T,
      neg_neg, eq_sub_of_add_eq h1]
    match_scalars <;> first | ring1 | linear_combination ((t₁ : R) - ↑t₁⁻¹) * hab

end Symmetric

/-- The eigenvalues are distinct for generic parameters: `q²` is not a root of unity and `t₁²` is
none of the powers `q², q⁴, …`. -/
theorem askeyWilsonValue_injective {K : Type*} [Field K] {q t₁ : Kˣ}
    (hq : ∀ n : ℕ, 0 < n → q ^ (2 * n) ≠ 1) (ht : ∀ n : ℕ, 0 < n → t₁ ^ 2 ≠ q ^ (2 * n)) :
    Function.Injective (askeyWilsonValue q t₁) := fun n m h => by
  have hv : ∀ n : ℕ, askeyWilsonValue q t₁ n =
      (t₁ : K) * ((q ^ (2 * n) : Kˣ) : K)⁻¹ + (t₁ : K)⁻¹ * ((q ^ (2 * n) : Kˣ) : K) := fun n => by
    rw [askeyWilsonValue, ← Units.val_inv_eq_inv_val, ← Units.val_inv_eq_inv_val, ← Units.val_mul,
      ← Units.val_mul, ← zpow_natCast, ← zpow_neg]
    push_cast
    ring_nf
  rw [hv, hv] at h
  have key : (((q ^ (2 * n) : Kˣ) : K) - ((q ^ (2 * m) : Kˣ) : K)) *
      (((q ^ (2 * n) : Kˣ) : K) * ((q ^ (2 * m) : Kˣ) : K) - (t₁ : K) ^ 2) = 0 := by
    have h1 := (q ^ (2 * n)).ne_zero
    have h2 := (q ^ (2 * m)).ne_zero
    have h3 := t₁.ne_zero
    generalize ((q ^ (2 * n) : Kˣ) : K) = a at *
    generalize ((q ^ (2 * m) : Kˣ) : K) = b at *
    field_simp at h
    linear_combination h
  have hlt : ∀ i j : ℕ, i < j → q ^ (2 * i) ≠ q ^ (2 * j) := fun i j hij e =>
    hq (j - i) (by omega) (by
      rw [show 2 * j = 2 * i + 2 * (j - i) by omega, pow_add] at e
      exact left_eq_mul.1 e)
  rcases mul_eq_zero.1 key with h1 | h1
  · have h2 := Units.ext (sub_eq_zero.1 h1)
    exact le_antisymm (not_lt.1 fun hl => hlt _ _ hl h2.symm) (not_lt.1 fun hl => hlt _ _ hl h2)
  · have h2 : t₁ ^ 2 = q ^ (2 * (n + m)) := Units.ext (by
      rw [mul_add, pow_add, Units.val_pow_eq_pow_val, Units.val_mul, sub_eq_zero.1 h1])
    have h3 := Nat.eq_zero_of_not_pos fun h3 => ht _ h3 h2
    omega

/-- **The Askey–Wilson polynomials.** Over a field, when the values `λ n` are distinct, the
Askey–Wilson operator has a basis of eigenvectors in the symmetric Laurent polynomials, monic of
degree `n` with eigenvalue `λ n`. -/
theorem exists_basis_askeyWilson {K : Type*} [Field K] (q t₁ t₂ : Kˣ)
    (h : Function.Injective (askeyWilsonValue q t₁)) :
    ∃ p : Module.Basis ℕ K (symmetricPolynomials K), ∀ n : ℕ,
      rationalAction q (askeyWilson q t₁ t₂) (ofPolynomial K (p n)) =
          askeyWilsonValue q t₁ n • ofPolynomial K (p n) ∧
        (p n : K[T;T⁻¹]).coeff n = 1 ∧ ∀ m : ℤ, n < m → (p n : K[T;T⁻¹]).coeff m = 0 := by
  choose v hv e using exists_rationalAction_askeyWilson q t₁ t₂
  let b := symmetricBasis K
  let f : Module.End K (symmetricPolynomials K) :=
    b.constr K fun n => askeyWilsonValue q t₁ n • b n + v n
  have hf : ∀ g : symmetricPolynomials K,
      rationalAction q (askeyWilson q t₁ t₂) (ofPolynomial K ↑g) =
        ofPolynomial K ↑(f g) := fun g => by
    let i := (ofPolynomial K).toLinearMap ∘ₗ (symmetricPolynomials K).subtype
    refine LinearMap.congr_fun (f := rationalAction q (askeyWilson q t₁ t₂) ∘ₗ i) (g := i ∘ₗ f)
      (b.ext fun n => ?_) g
    have h1 : f (b n) = askeyWilsonValue q t₁ n • b n + v n := b.constr_basis K _ n
    exact (e n).trans (congrArg i h1.symm)
  obtain ⟨p, hp⟩ := exists_eigenbasis_of_triangular f b h fun n => by
    rw [b.constr_basis, add_sub_cancel_left]
    exact hv n
  have hc : ∀ n m : ℕ, n ≤ m → (p n : K[T;T⁻¹]).coeff m = Finsupp.single n 1 m := fun n m hm => by
    have h0 : b.repr (p n - b n) m = 0 := Finsupp.notMem_support_iff.1 fun hs =>
      not_lt_of_ge hm (b.mem_span_image.1 (hp n).2 hs)
    rw [map_sub, b.repr_self, Finsupp.sub_apply, sub_eq_zero] at h0
    exact h0
  refine ⟨p, fun n => ⟨?_, (hc n n le_rfl).trans Finsupp.single_eq_same, fun m hm => ?_⟩⟩
  · rw [hf, (hp n).1, Submodule.coe_smul, map_smul]
  · lift m to ℕ using by omega
    exact (hc n m (by omega)).trans (Finsupp.single_eq_of_ne (by omega))

end FurtherNotions.RankOneDAHA

end
