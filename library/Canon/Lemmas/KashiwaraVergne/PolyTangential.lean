import Mathlib.Algebra.TrivSqZeroExt.Basic
import Canon.Lemmas.RingTheory.FreeAlgebraWords

/-!
# Tangential derivations and last-letter derivatives of noncommutative polynomials

The two operators of the Kashiwara–Vergne calculus, on noncommutative polynomials rather than
on series: the operator `∂_k` that removes a last letter `k`, and the tangential derivation of a
tuple `b` of polynomials, which sends the letter `x` to the commutator of `x` with `b x`.

## Main definitions

* `KV.polyPartialDeriv K k`: the operator `∂_k`, with `p = ∑ k, (∂_k p) x_k` for `p` without
  constant term.
* `KV.polyTupleDer b`: the derivation with `x ↦ x * b x - b x * x`, linear in the tuple `b`.

## Main statements

* `KV.polyTupleDer_mul`, `KV.polyTupleDer_ι`: the Leibniz rule and the values on the letters.
* `KV.eq_polyTupleDer`: a linear map with the Leibniz rule and these values on the letters is
  the tangential derivation.
* `KV.polyTupleDer_mem_gradedPart`: the tangential derivation of a tuple of polynomials of
  degree `m` raises the degree by `m`.
-/

open FreeAlgebra (gradedPart basisFreeMonoid basisFreeMonoid_apply basisFreeMonoid_mul
  gradedPart_eq_span_basis)

namespace FreeAlgebra

variable {K : Type*} [CommSemiring K] {X : Type*}

/-- A letter is homogeneous of degree one. -/
theorem ι_mem_gradedPart_one (x : X) : ι K x ∈ gradedPart K X 1 := by
  have h := basisFreeMonoid_mem_gradedPart (K := K) (FreeMonoid.of x)
  rwa [basisFreeMonoid_apply, FreeMonoid.lift_eval_of, FreeMonoid.length_of] at h

/-- The polynomials homogeneous of degree zero are the constants. -/
theorem exists_algebraMap_eq_of_mem_gradedPart_zero {p : FreeAlgebra K X}
    (hp : p ∈ gradedPart K X 0) : ∃ c : K, algebraMap K (FreeAlgebra K X) c = p := by
  rw [gradedPart, pow_zero] at hp
  exact Submodule.mem_one.mp hp

end FreeAlgebra

namespace KV

section PartialDeriv

variable (K : Type*) [CommRing K] {X : Type*} [DecidableEq X]

/-- The operator `∂_k` on noncommutative polynomials: it collects the words that end with the
letter `k`, with that last letter removed, so that a polynomial `p` without constant term is
`∑ k, (∂_k p) x_k`. -/
noncomputable def polyPartialDeriv (k : X) : FreeAlgebra K X →ₗ[K] FreeAlgebra K X :=
  (basisFreeMonoid K X).constr K fun w =>
    if (FreeMonoid.toList w).getLast? = some k
    then basisFreeMonoid K X (FreeMonoid.ofList (FreeMonoid.toList w).dropLast) else 0

variable {K}

/-- `∂_k (p x_j)` is `p` if `j = k`, and zero otherwise. -/
theorem polyPartialDeriv_mul_ι (k j : X) (p : FreeAlgebra K X) :
    polyPartialDeriv K k (p * FreeAlgebra.ι K j) = if j = k then p else 0 := by
  have h : polyPartialDeriv K k ∘ₗ LinearMap.mulRight K (FreeAlgebra.ι K j) =
      if j = k then LinearMap.id else 0 := by
    apply (basisFreeMonoid K X).ext
    intro w
    have e1 : basisFreeMonoid K X w * FreeAlgebra.ι K j =
        basisFreeMonoid K X (w * FreeMonoid.of j) := by
      rw [← basisFreeMonoid_mul, basisFreeMonoid_apply K X (FreeMonoid.of j),
        FreeMonoid.lift_eval_of]
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, e1, polyPartialDeriv,
      Module.Basis.constr_basis, FreeMonoid.toList_mul, FreeMonoid.toList_of]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq,
      List.dropLast_concat]
    split_ifs
    · rfl
    · rfl
  have h' := LinearMap.congr_fun h p
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply] at h'
  rw [h']
  split_ifs <;> rfl

/-- `∂_k` lowers the degree of a homogeneous polynomial by one. -/
theorem polyPartialDeriv_mem_gradedPart (k : X) {e : ℕ} {p : FreeAlgebra K X}
    (hp : p ∈ gradedPart K X (e + 1)) : polyPartialDeriv K k p ∈ gradedPart K X e := by
  rw [gradedPart_eq_span_basis] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, hw, rfl⟩ := hp
    have hw : (FreeMonoid.toList w).length = e + 1 := hw
    rw [polyPartialDeriv, Module.Basis.constr_basis]
    split_ifs
    · have h1 : (FreeMonoid.ofList (FreeMonoid.toList w).dropLast).length = e := by
        change (FreeMonoid.toList w).dropLast.length = e
        rw [List.length_dropLast, hw]
        rfl
      exact h1 ▸ FreeAlgebra.basisFreeMonoid_mem_gradedPart _
    · exact Submodule.zero_mem _
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add p q _ _ hp hq =>
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  | smul r p _ hp =>
    rw [map_smul]
    exact Submodule.smul_mem _ r hp

end PartialDeriv

section TupleDer

variable {K : Type*} [CommRing K] {X : Type*}

/-- The algebra map from the noncommutative polynomials to their square-zero extension by
themselves that sends the letter `x` to `x + ε (x * b x - b x * x)`; its second component is the
tangential derivation of the tuple `b`. -/
noncomputable def polyTupleDerHom (b : X → FreeAlgebra K X) :
    FreeAlgebra K X →ₐ[K] TrivSqZeroExt (FreeAlgebra K X) (FreeAlgebra K X) :=
  FreeAlgebra.lift K fun x => TrivSqZeroExt.inl (FreeAlgebra.ι K x) +
    TrivSqZeroExt.inr (FreeAlgebra.ι K x * b x - b x * FreeAlgebra.ι K x)

/-- The first component of the algebra map into the square-zero extension is the identity. -/
theorem fst_polyTupleDerHom (b : X → FreeAlgebra K X) (p : FreeAlgebra K X) :
    TrivSqZeroExt.fst (polyTupleDerHom b p) = p := by
  have h : (TrivSqZeroExt.fstHom K (FreeAlgebra K X) (FreeAlgebra K X)).comp
      (polyTupleDerHom b) = AlgHom.id K (FreeAlgebra K X) := by
    ext x
    simp [polyTupleDerHom]
  exact AlgHom.congr_fun h p

/-- The second component of the algebra map into the square-zero extension has the Leibniz
rule. -/
theorem snd_polyTupleDerHom_mul (b : X → FreeAlgebra K X) (p q : FreeAlgebra K X) :
    TrivSqZeroExt.snd (polyTupleDerHom b (p * q)) =
      TrivSqZeroExt.snd (polyTupleDerHom b p) * q +
        p * TrivSqZeroExt.snd (polyTupleDerHom b q) := by
  rw [map_mul, TrivSqZeroExt.snd_mul, fst_polyTupleDerHom, fst_polyTupleDerHom, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, add_comm]

/-- The second component of the algebra map into the square-zero extension, on a letter. -/
theorem snd_polyTupleDerHom_ι (b : X → FreeAlgebra K X) (x : X) :
    TrivSqZeroExt.snd (polyTupleDerHom b (FreeAlgebra.ι K x)) =
      FreeAlgebra.ι K x * b x - b x * FreeAlgebra.ι K x := by
  simp [polyTupleDerHom]

/-- The second component of the algebra map into the square-zero extension kills the
constants. -/
theorem snd_polyTupleDerHom_algebraMap (b : X → FreeAlgebra K X) (r : K) :
    TrivSqZeroExt.snd (polyTupleDerHom b (algebraMap K (FreeAlgebra K X) r)) = 0 := by
  rw [AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_inl]

/-- The second component of the algebra map into the square-zero extension is additive in the
tuple. -/
theorem snd_polyTupleDerHom_add (b b' : X → FreeAlgebra K X) (p : FreeAlgebra K X) :
    TrivSqZeroExt.snd (polyTupleDerHom (b + b') p) =
      TrivSqZeroExt.snd (polyTupleDerHom b p) + TrivSqZeroExt.snd (polyTupleDerHom b' p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp only [snd_polyTupleDerHom_algebraMap, add_zero]
  | grade1 x =>
    rw [snd_polyTupleDerHom_ι, snd_polyTupleDerHom_ι, snd_polyTupleDerHom_ι, Pi.add_apply,
      mul_add, add_mul]
    abel
  | mul p q hp hq =>
    rw [snd_polyTupleDerHom_mul, snd_polyTupleDerHom_mul, snd_polyTupleDerHom_mul, hp, hq,
      add_mul, mul_add]
    abel
  | add p q hp hq =>
    rw [map_add, map_add, map_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_add, hp, hq]
    abel

/-- The second component of the algebra map into the square-zero extension is homogeneous in
the tuple. -/
theorem snd_polyTupleDerHom_smul (c : K) (b : X → FreeAlgebra K X) (p : FreeAlgebra K X) :
    TrivSqZeroExt.snd (polyTupleDerHom (c • b) p) =
      c • TrivSqZeroExt.snd (polyTupleDerHom b p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp only [snd_polyTupleDerHom_algebraMap, smul_zero]
  | grade1 x =>
    rw [snd_polyTupleDerHom_ι, snd_polyTupleDerHom_ι, Pi.smul_apply, mul_smul_comm,
      smul_mul_assoc, smul_sub]
  | mul p q hp hq =>
    rw [snd_polyTupleDerHom_mul, snd_polyTupleDerHom_mul, hp, hq, smul_mul_assoc,
      mul_smul_comm, smul_add]
  | add p q hp hq =>
    rw [map_add, map_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, hp, hq, smul_add]

/-- The tangential derivation of a tuple `b` of noncommutative polynomials: the derivation of
the free algebra that sends the letter `x` to the commutator `x * b x - b x * x`, so a word
`x₁ ⋯ x_n` to the sum over `j` of `x₁ ⋯ (x_j * b x_j - b x_j * x_j) ⋯ x_n`. It is linear in
the tuple. -/
noncomputable def polyTupleDer :
    (X → FreeAlgebra K X) →ₗ[K] FreeAlgebra K X →ₗ[K] FreeAlgebra K X :=
  LinearMap.mk₂ K
    (fun (b : X → FreeAlgebra K X) (p : FreeAlgebra K X) =>
      TrivSqZeroExt.snd (polyTupleDerHom b p))
    snd_polyTupleDerHom_add snd_polyTupleDerHom_smul
    (fun b p q => by rw [map_add, TrivSqZeroExt.snd_add])
    (fun c b p => by rw [map_smul, TrivSqZeroExt.snd_smul])

/-- The tangential derivation is the second component of the algebra map into the square-zero
extension. -/
theorem polyTupleDer_apply (b : X → FreeAlgebra K X) (p : FreeAlgebra K X) :
    polyTupleDer b p = TrivSqZeroExt.snd (polyTupleDerHom b p) :=
  rfl

/-- The tangential derivation has the Leibniz rule. -/
theorem polyTupleDer_mul (b : X → FreeAlgebra K X) (p q : FreeAlgebra K X) :
    polyTupleDer b (p * q) = polyTupleDer b p * q + p * polyTupleDer b q := by
  simp only [polyTupleDer_apply, snd_polyTupleDerHom_mul]

/-- The tangential derivation of a tuple `b` sends the letter `x` to `x * b x - b x * x`. -/
theorem polyTupleDer_ι (b : X → FreeAlgebra K X) (x : X) :
    polyTupleDer b (FreeAlgebra.ι K x) = FreeAlgebra.ι K x * b x - b x * FreeAlgebra.ι K x := by
  rw [polyTupleDer_apply, snd_polyTupleDerHom_ι]

/-- The tangential derivation kills the constants. -/
theorem polyTupleDer_one (b : X → FreeAlgebra K X) : polyTupleDer b 1 = 0 := by
  have h := polyTupleDer_mul b 1 1
  simp only [mul_one, one_mul] at h
  exact left_eq_add.mp h

/-- A linear map of the noncommutative polynomials that has the Leibniz rule and sends every
letter `x` to `x * b x - b x * x` is the tangential derivation of `b`. -/
theorem eq_polyTupleDer {b : X → FreeAlgebra K X} {φ : FreeAlgebra K X →ₗ[K] FreeAlgebra K X}
    (hL : ∀ p q, φ (p * q) = φ p * q + p * φ q)
    (hφ : ∀ x, φ (FreeAlgebra.ι K x) = FreeAlgebra.ι K x * b x - b x * FreeAlgebra.ι K x) :
    φ = polyTupleDer b := by
  have h1 : φ 1 = 0 := by
    have h := hL 1 1
    simp only [mul_one, one_mul] at h
    exact left_eq_add.mp h
  refine LinearMap.ext fun p => ?_
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1, polyTupleDer_one]
  | grade1 x => rw [hφ, polyTupleDer_ι]
  | mul p q hp hq => rw [hL, polyTupleDer_mul, hp, hq]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

/-- The tangential derivation of a tuple of constants vanishes. -/
theorem polyTupleDer_eq_zero_of_mem_gradedPart_zero {b : X → FreeAlgebra K X}
    (hb : ∀ x, b x ∈ gradedPart K X 0) : polyTupleDer b = 0 := by
  refine (eq_polyTupleDer (φ := 0) (fun p q => ?_) fun x => ?_).symm
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, zero_mul, mul_zero,
      add_zero]
  · obtain ⟨c, hc⟩ := FreeAlgebra.exists_algebraMap_eq_of_mem_gradedPart_zero (hb x)
    rw [LinearMap.zero_apply, ← hc, Algebra.commutes, sub_self]

/-- The tangential derivation of a tuple of polynomials homogeneous of degree `m` raises the
degree by `m`. -/
theorem polyTupleDer_mem_gradedPart {b : X → FreeAlgebra K X} {m : ℕ}
    (hb : ∀ x, b x ∈ gradedPart K X m) {n : ℕ} {p : FreeAlgebra K X}
    (hp : p ∈ gradedPart K X n) : polyTupleDer b p ∈ gradedPart K X (m + n) := by
  have hι : ∀ x, FreeAlgebra.ι K x ∈ gradedPart K X 1 := FreeAlgebra.ι_mem_gradedPart_one
  have hw : ∀ w : FreeMonoid X, polyTupleDer b (basisFreeMonoid K X w) ∈
      gradedPart K X (m + w.length) := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one =>
      rw [basisFreeMonoid_apply, map_one, polyTupleDer_one]
      exact Submodule.zero_mem _
    | of_mul x w ih =>
      rw [← basisFreeMonoid_mul, polyTupleDer_mul, basisFreeMonoid_apply K X (FreeMonoid.of x),
        FreeMonoid.lift_eval_of, polyTupleDer_ι, FreeMonoid.length_mul, FreeMonoid.length_of]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 : FreeAlgebra.ι K x * b x - b x * FreeAlgebra.ι K x ∈ gradedPart K X (m + 1) :=
          Submodule.sub_mem _ (add_comm 1 m ▸ SetLike.mul_mem_graded (hι x) (hb x))
            (SetLike.mul_mem_graded (hb x) (hι x))
        have h2 := SetLike.mul_mem_graded h1 (FreeAlgebra.basisFreeMonoid_mem_gradedPart w)
        rwa [add_assoc] at h2
      · have h2 := SetLike.mul_mem_graded (hι x) ih
        rwa [← add_assoc, add_comm 1 m, add_assoc] at h2
  rw [gradedPart_eq_span_basis] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, hw', rfl⟩ := hp
    have hw' : w.length = n := hw'
    exact hw' ▸ hw w
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add p q _ _ hp hq =>
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  | smul r p _ hp =>
    rw [map_smul]
    exact Submodule.smul_mem _ r hp

end TupleDer

end KV
