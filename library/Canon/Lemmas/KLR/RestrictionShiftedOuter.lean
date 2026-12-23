/-
Restriction decompositions by shifted outer tensor products.
-/
import Canon.Lemmas.GradedModule.OuterShift
import Canon.Lemmas.KLR.GrothendieckRing
import Canon.Lemmas.KLR.RestrictionOuter
import Canon.Lemmas.KTheory.GradedK0

/-!
# Restriction decompositions by shifted outer tensor products

The restriction of a graded `R(ν' + ν'')`-module may be given as a direct sum of outer tensor
products `(M j ⊠ N j){s j}` whose gradings are shifted. As `(M ⊠ N){s}` is `M{s} ⊠ N`, this is
a restriction decomposition by the families `(M j){s j}` and `N j`, and the class
`q^{s} [M] ⊗ [N]` is `[M{s}] ⊗ [N]`.

## Main statements

* `GradedModuleCatB.outerShiftLeftIso`: `M{a} ⊠ N` is `(M ⊠ N){a}`.
* `KLRAlgebra.IsRestrictionDecomposition.nonempty_iso_biproduct_shift`: a restriction
  decomposition by `M j` and `N j` is an isomorphism of the restriction with the direct sum of
  the `((M j){-s j} ⊠ N j){s j}`, for any integers `s j`.
* `KLRAlgebra.isRestrictionDecomposition_of_iso_biproduct_shift`: an isomorphism of the
  restriction with the direct sum of the `(M j ⊠ N j){s j}` is a restriction decomposition by
  `(M j){s j}` and `N j`.
* `KTheory.GradedK0.T_smul_of_tmul_of`: `q^{s} [M] ⊗ [N] = [M{s}] ⊗ [N]`.
* `KLRAlgebra.isRestrictionDecomposition_regular_zero`: the restriction of `R(0)` to
  `R(0) ⊗ R(0)` is `R(0) ⊠ R(0)`.
* `KLRAlgebra.K0.one_eq_lof_of_regular`, `KLRAlgebra.K0.map_lof_of_regular_shift_tmul`: the unit
  of `K₀(R)` is the class of `R(0)`, and `[R(0){a}] ⊗ [R(0)]` is `q^a (1 ⊗ 1)`.
* `KLRAlgebra.K0.T_smul_one_tmul_one_ne`: `q^a (1 ⊗ 1) ≠ 1 ⊗ 1` in `K₀(R) ⊗ K₀(R)` for
  `a ≠ 0`.
-/

universe u v

open CategoryTheory CategoryTheory.Limits LaurentPolynomial
open scoped TensorProduct

namespace GradedModuleCatB

variable {k : Type v} {A B : Type u} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The outer tensor product turns a shift of the first factor into a shift: `M{a} ⊠ N` is
`(M ⊠ N){a}`, by the map `m ⊗ n ↦ m ⊗ n`. -/
noncomputable def outerShiftLeftIso (M : GradedModuleCatB 𝒜) (N : GradedModuleCatB ℬ) (a : ℤ) :
    outer (M.shift a) N ≅ (outer M N).shift a :=
  outerIso (Iso.refl _) (shiftZeroIso N).symm ≪≫ outerShiftIso M N a 0 ≪≫
    eqToIso (congrArg (fun b => (outer M N).shift b) (add_zero a))

/-- A graded module is its shift by `-a` shifted by `a`, by the identity map. -/
def shiftNegShiftIso {A : Type u} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℤ → σ} [GradedRing 𝒜] (M : GradedModuleCatB 𝒜) (a : ℤ) :
    M ≅ (M.shift (-a)).shift a :=
  (shiftZeroIso M).symm ≪≫ eqToIso (congrArg (fun b => M.shift b) (neg_add_cancel a).symm) ≪≫
    shiftAddIso M (-a) a

end GradedModuleCatB

namespace KTheory.GradedK0

open GradedModuleCatB

variable {k : Type v} {A B : Type u} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The monomial `q^a` acts on `[M] ⊗ [N]` by shifting the grading of `M` up by `a`. -/
theorem T_smul_of_tmul_of {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ} (a : ℤ)
    (hM : isFGProjective 𝒜 M) (hN : isFGProjective ℬ N) :
    (T a : ℤ[T;T⁻¹]) • ((of M hM : GradedK0 𝒜) ⊗ₜ[ℤ[T;T⁻¹]] (of N hN : GradedK0 ℬ)) =
      (of (M.shift a) hM : GradedK0 𝒜) ⊗ₜ[ℤ[T;T⁻¹]] (of N hN : GradedK0 ℬ) := by
  rw [TensorProduct.smul_tmul', T_smul_of_eq]

/-- The monomial `q^a` takes `[M{-a}] ⊗ [N]` to `[M] ⊗ [N]`. -/
theorem T_smul_of_shift_neg_tmul_of {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ} (a : ℤ)
    (hM : isFGProjective 𝒜 M) (hN : isFGProjective ℬ N) :
    (T a : ℤ[T;T⁻¹]) • ((of (M.shift (-a)) hM : GradedK0 𝒜) ⊗ₜ[ℤ[T;T⁻¹]]
      (of N hN : GradedK0 ℬ)) = (of M hM : GradedK0 𝒜) ⊗ₜ[ℤ[T;T⁻¹]] (of N hN : GradedK0 ℬ) := by
  rw [T_smul_of_tmul_of (M := M.shift (-a)) a hM hN,
    of_eq_of_iso (shiftNegShiftIso M a).symm hM hM]

end KTheory.GradedK0

namespace KLRAlgebra

open GradedModuleCatB

variable {I : Type u} {k : Type v} [Field k] {c : I → I → ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsHomogeneous c Q)] {ν' ν'' : Multiset I}
  {X : GradedModuleCatB (grading c Q (ν' + ν''))} {n : ℕ}
  {M : Fin n → GradedModuleCatB (grading c Q ν')}
  {N : Fin n → GradedModuleCatB (grading c Q ν'')}

/-- A restriction decomposition of `X` by the families `M` and `N` is an isomorphism of the
restriction of `X` with the direct sum of the shifted outer tensor products
`((M j){-s j} ⊠ N j){s j}`, for any integers `s j`. -/
theorem IsRestrictionDecomposition.nonempty_iso_biproduct_shift
    (h : IsRestrictionDecomposition c Q X M N) (s : Fin n → ℤ) :
    Nonempty ((parabolicRes c Q ν' ν'').obj X ≅
      ⨁ fun j => (outer ((M j).shift (-(s j))) (N j)).shift (s j)) := by
  obtain ⟨e⟩ := (isRestrictionDecomposition_iff_nonempty_iso c Q X M N).1 h
  exact ⟨e ≪≫ biproduct.mapIso fun j =>
    outerIso (shiftNegShiftIso (M j) (s j)) (Iso.refl _) ≪≫
      outerShiftLeftIso ((M j).shift (-(s j))) (N j) (s j)⟩

/-- An isomorphism of the restriction of `X` with the direct sum of the shifted outer tensor
products `(M j ⊠ N j){s j}` is a restriction decomposition of `X` by the families `(M j){s j}`
and `N j`. -/
theorem isRestrictionDecomposition_of_iso_biproduct_shift {s : Fin n → ℤ}
    (e : (parabolicRes c Q ν' ν'').obj X ≅ ⨁ fun j => (outer (M j) (N j)).shift (s j)) :
    IsRestrictionDecomposition c Q X (fun j => (M j).shift (s j)) N :=
  (isRestrictionDecomposition_iff_nonempty_iso c Q X _ N).2
    ⟨e ≪≫ biproduct.mapIso fun j => (outerShiftLeftIso (M j) (N j) (s j)).symm⟩

/-- The restriction of the module `R(0)` to `R(0) ⊗ R(0)` is the outer tensor product
`R(0) ⊠ R(0)`. -/
theorem isRestrictionDecomposition_regular_zero (c : I → I → ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] :
    IsRestrictionDecomposition c Q
      (regular (grading c Q ((0 : Multiset I) + 0)) : GradedModuleCatB (grading c Q (0 + 0)))
      (fun _ : Fin 1 => regular (grading c Q (0 : Multiset I)))
      (fun _ : Fin 1 => regular (grading c Q (0 : Multiset I))) :=
  exists_restriction_decomposition_right c Q 0
    (regular (grading c Q ((0 : Multiset I) + 0)) : GradedModuleCatB (grading c Q (0 + 0)))
    (regular (grading c Q ((0 : Multiset I) + 0)) : GradedModuleCatB (grading c Q (0 + 0)))
    (AddMonoidHom.id _) Function.bijective_id
    (fun r m => (congrArg (· • m) ((juxt_zero_zero Q r 1).trans (mul_one r))).symm)
    fun _ _ h => h

/-- The unit of `K₀(R)` is the class of `R(0)`, in the summand of weight `0`. -/
theorem K0.one_eq_lof_of_regular [DecidableEq I] (c : I → I → ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] :
    (1 : DirectSum (Multiset I) (K₀ c Q)) = DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0
      (KTheory.GradedK0.of (regular (grading c Q (0 : Multiset I))) isFGProjective_regular) := by
  rw [← K0.one_eq_of_regular]
  rfl

/-- The tensor `[R(0){a}] ⊗ [R(0)]`, carried into `K₀(R) ⊗ K₀(R)`, is `q^a (1 ⊗ 1)`. -/
theorem K0.map_lof_of_regular_shift_tmul [DecidableEq I] (c : I → I → ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] (a : ℤ) :
    TensorProduct.map (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0)
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0)
        ((KTheory.GradedK0.of ((regular (grading c Q (0 : Multiset I))).shift a)
            (isFGProjective_regular (𝒜 := grading c Q (0 : Multiset I))) : K₀ c Q 0) ⊗ₜ[ℤ[T;T⁻¹]]
          (KTheory.GradedK0.of (regular (grading c Q (0 : Multiset I)))
            isFGProjective_regular : K₀ c Q 0)) =
      (T a : ℤ[T;T⁻¹]) • ((1 : DirectSum (Multiset I) (K₀ c Q)) ⊗ₜ[ℤ[T;T⁻¹]]
        (1 : DirectSum (Multiset I) (K₀ c Q))) := by
  rw [TensorProduct.map_tmul, ← KTheory.GradedK0.T_smul_of_eq a
    (isFGProjective_regular (𝒜 := grading c Q (0 : Multiset I))), map_smul,
    ← K0.one_eq_lof_of_regular, TensorProduct.smul_tmul']

/-- In `K₀(R) ⊗ K₀(R)` the element `q^a (1 ⊗ 1)` is not `1 ⊗ 1` for `a ≠ 0`: the shift of the
grading is not forgotten. -/
theorem K0.T_smul_one_tmul_one_ne [DecidableEq I] (c : I → I → ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] {a : ℤ} (ha : a ≠ 0) :
    (T a : ℤ[T;T⁻¹]) • ((1 : DirectSum (Multiset I) (K₀ c Q)) ⊗ₜ[ℤ[T;T⁻¹]]
      (1 : DirectSum (Multiset I) (K₀ c Q))) ≠ 1 ⊗ₜ[ℤ[T;T⁻¹]] 1 := by
  obtain ⟨F, hF⟩ := K0.exists_form_gdim c Q
  have h1 : F ((1 : DirectSum (Multiset I) (K₀ c Q)) ⊗ₜ[ℤ[T;T⁻¹]]
      (1 : DirectSum (Multiset I) (K₀ c Q))) = 1 :=
    (hF (K0.one c Q) (K0.one c Q)).trans (by rw [K0.gdim_one, mul_one])
  intro h
  have h2 := congrArg F h
  rw [map_smul, h1, smul_eq_mul, mul_one] at h2
  have h3 := congrArg LaurentPolynomial.degree h2
  rw [degree_T, ← T_zero, degree_T] at h3
  exact ha (by exact_mod_cast WithBot.coe_injective h3)

end KLRAlgebra
