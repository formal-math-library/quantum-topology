import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.PowerBasis

/-!
# Gradings of `ℚ[X]/(Xⁿ)` by the degree of the generator

The ring `ℚ[X]/(Xⁿ)` has the basis `1, X, …, Xⁿ⁻¹`.  Whatever integer `c` is taken for the degree
of the generator `X`, the spans of the powers `Xⁱ` with `c i = d` form a grading of the algebra:
they are multiplicative, and the ring is their internal direct sum.  The derivative of `X^{n+1}`
is associated with `Xⁿ`, so that the Milnor ring of `X^{n+1}` is this ring: the isomorphism
`x ↦ X` carries the grading back, and is graded.
-/

namespace KhovanovRozansky

namespace CohomologyRing

open Polynomial in
/-- In `ℚ[X]/(Xⁿ)` the `n`-th power of the generator vanishes. -/
theorem root_pow_self (n : ℕ) : AdjoinRoot.root (X ^ n : ℚ[X]) ^ n = 0 := by
  have h : AdjoinRoot.mk (X ^ n : ℚ[X]) (X ^ n) = 0 := AdjoinRoot.mk_self
  rwa [map_pow, AdjoinRoot.mk_X] at h

open Polynomial in
/-- In `ℚ[X]/(Xⁿ)` the powers of the generator with exponent at least `n` vanish. -/
theorem root_pow_eq_zero_of_le {n m : ℕ} (h : n ≤ m) :
    AdjoinRoot.root (X ^ n : ℚ[X]) ^ m = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, root_pow_self, zero_mul]

open Polynomial in
/-- The basis `1, X, …, Xⁿ⁻¹` of `ℚ[X]/(Xⁿ)`. -/
noncomputable def powBasis (n : ℕ) : Module.Basis (Fin n) ℚ (AdjoinRoot (X ^ n : ℚ[X])) :=
  (AdjoinRoot.powerBasis' (monic_X_pow n)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow]))

open Polynomial in
/-- The `i`-th element of the basis `1, X, …, Xⁿ⁻¹` of `ℚ[X]/(Xⁿ)` is `Xⁱ`. -/
theorem powBasis_apply (n : ℕ) (i : Fin n) :
    powBasis n i = AdjoinRoot.root (X ^ n : ℚ[X]) ^ (i : ℕ) := by
  simp [powBasis]

open Polynomial in
/-- With the generator of `ℚ[X]/(Xⁿ)` in degree `c`, the span of the powers `Xⁱ` with `c i = d`
is spanned by the basis elements `Xⁱ`, `i < n`, with `c i = d`. -/
theorem span_root_pow_eq_span_powBasis (n : ℕ) (c d : ℤ) :
    Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧ a = AdjoinRoot.root (X ^ n : ℚ[X]) ^ i}
      = Submodule.span ℚ (powBasis n '' {i | c * ((i : ℕ) : ℤ) = d}) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, hi, rfl⟩
    by_cases h : i < n
    · exact Submodule.subset_span ⟨⟨i, h⟩, hi, powBasis_apply n ⟨i, h⟩⟩
    · rw [root_pow_eq_zero_of_le (not_lt.1 h)]
      exact Submodule.zero_mem _
  · rintro _ ⟨i, hi, rfl⟩
    rw [powBasis_apply]
    exact Submodule.subset_span ⟨i, hi, rfl⟩

/-- Whatever degree `c` is given to an element `x` of a commutative `ℚ`-algebra, the spans of the
powers of `x` of each degree are multiplicative: the unit has degree `0`, and a product of
elements of degrees `d` and `e` has degree `d + e`. -/
theorem gradedMonoid_span_pow {M : Type*} [CommRing M] [Algebra ℚ M] (x : M) (c : ℤ) :
    SetLike.GradedMonoid fun d : ℤ =>
      Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧ a = x ^ i} where
  one_mem := Submodule.subset_span ⟨0, by simp, by simp⟩
  mul_mem := by
    intro d e a b ha hb
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl, rfl⟩ := ha
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨j, rfl, rfl⟩ := hb
        rw [← pow_add]
        exact Submodule.subset_span ⟨i + j, by push_cast; ring, rfl⟩
      | zero => simp
      | add b b' _ _ hb hb' => rw [mul_add]; exact Submodule.add_mem _ hb hb'
      | smul r b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hb
    | zero => simp
    | add a a' _ _ ha ha' => rw [add_mul]; exact Submodule.add_mem _ ha ha'
    | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

open Polynomial in
/-- With the generator of `ℚ[X]/(Xⁿ)` in degree `c`, the spans of the powers of each degree are
multiplicative: the unit has degree `0`, and a product of elements of degrees `d` and `e` has
degree `d + e`. -/
theorem gradedMonoid_span_root_pow (n : ℕ) (c : ℤ) :
    SetLike.GradedMonoid fun d : ℤ =>
      Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧ a = AdjoinRoot.root (X ^ n : ℚ[X]) ^ i} :=
  gradedMonoid_span_pow _ c

open Polynomial in
/-- With the generator of `ℚ[X]/(Xⁿ)` in degree `c`, the ring is the internal direct sum of the
spans of the powers of each degree. -/
theorem isInternal_span_root_pow (n : ℕ) (c : ℤ) :
    DirectSum.IsInternal fun d : ℤ =>
      Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧ a = AdjoinRoot.root (X ^ n : ℚ[X]) ^ i} := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun d => ?_) ?_
  · have h : ⨆ (d') (_ : d' ≠ d), Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d' ∧
        a = AdjoinRoot.root (X ^ n : ℚ[X]) ^ i}
        = Submodule.span ℚ (powBasis n '' {i | c * ((i : ℕ) : ℤ) ≠ d}) := by
      simp_rw [span_root_pow_eq_span_powBasis]
      rw [← Submodule.span_iUnion₂, ← Set.image_iUnion₂]
      congr 2
      ext a
      simp
    show Disjoint (Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧
        a = AdjoinRoot.root (X ^ n : ℚ[X]) ^ i}) _
    rw [h, span_root_pow_eq_span_powBasis]
    exact (powBasis n).linearIndependent.disjoint_span_image
      (Set.disjoint_left.2 fun a ha ha' => ha' ha)
  · have h : ⨆ d, Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧
        a = AdjoinRoot.root (X ^ n : ℚ[X]) ^ i}
        = Submodule.span ℚ (powBasis n '' Set.univ) := by
      simp_rw [span_root_pow_eq_span_powBasis]
      rw [← Submodule.span_iUnion, ← Set.image_iUnion]
      congr 2
      ext a
      simp
    rw [h, Set.image_univ, (powBasis n).span_eq]

open Polynomial in
/-- With the generator of `ℚ[X]/(Xⁿ)` in any degree `c`, the spans of the powers of each degree
make the ring a graded algebra. -/
theorem nonempty_gradedAlgebra_span_root_pow (n : ℕ) (c : ℤ) :
    Nonempty (GradedAlgebra fun d : ℤ =>
      Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧
        a = AdjoinRoot.root (X ^ n : ℚ[X]) ^ i}) := by
  classical
  exact ⟨{ gradedMonoid_span_root_pow n c,
    (isInternal_span_root_pow n c).chooseDecomposition with }⟩

open Polynomial in
/-- The derivative `(n + 1) Xⁿ` of `X^{n+1}` generates the same ideal of `ℚ[X]` as `Xⁿ`: the two
polynomials are associated. -/
theorem associated_derivative_X_pow (n : ℕ) :
    Associated (derivative (X ^ (n + 1) : ℚ[X])) (X ^ n) := by
  have hu : IsUnit (C (((n + 1 : ℕ) : ℚ))) :=
    Polynomial.isUnit_C.2 (IsUnit.mk0 _ (by positivity))
  rw [derivative_X_pow, Nat.add_sub_cancel]
  exact associated_unit_mul_left _ _ hu

/-- A family of subspaces that is independent is determined by a smaller family that spans: if
each part of `ℬ` lies in the part of `𝒜` of the same index, `𝒜` is independent and the parts of
`ℬ` span everything, then `𝒜 = ℬ`. -/
theorem eq_of_le_of_iSupIndep_of_iSup_eq_top {ι M : Type*} [AddCommGroup M] [Module ℚ M]
    {𝒜 ℬ : ι → Submodule ℚ M} (hle : ∀ d, ℬ d ≤ 𝒜 d) (hA : iSupIndep 𝒜)
    (hB : ⨆ d, ℬ d = ⊤) : 𝒜 = ℬ := by
  funext d
  refine le_antisymm (le_of_eq ?_) (hle d)
  have hsplit : (⊤ : Submodule ℚ M) ≤ ℬ d ⊔ ⨆ (e) (_ : e ≠ d), 𝒜 e := by
    rw [← hB]
    refine iSup_le fun e => ?_
    by_cases he : e = d
    · subst he
      exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le e he (hle e))
  calc 𝒜 d = 𝒜 d ⊓ (ℬ d ⊔ ⨆ (e) (_ : e ≠ d), 𝒜 e) :=
        (inf_eq_left.2 (le_top.trans hsplit)).symm
    _ = ℬ d ⊔ 𝒜 d ⊓ ⨆ (e) (_ : e ≠ d), 𝒜 e := by
        rw [inf_comm, sup_inf_assoc_of_le _ (hle d), inf_comm]
    _ = ℬ d := by
        rw [disjoint_iff.1 (hA d), sup_bot_eq]

/-- An isomorphism of `ℚ`-algebras takes the span of the powers `xⁱ` with `c i = d` onto the span
of the powers of the image of `x` with `c i = d`. -/
theorem map_span_pow {M A : Type*} [CommRing M] [CommRing A] [Algebra ℚ M] [Algebra ℚ A]
    (e : M ≃ₐ[ℚ] A) (x : M) (c d : ℤ) :
    (Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧ a = x ^ i}).map e.toLinearMap
      = Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧ a = e x ^ i} := by
  rw [Submodule.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨x ^ i, ⟨i, hi, rfl⟩, by simp⟩

/-- An isomorphism of `ℚ`-algebras is graded, when `x` and its image are given the same degree
`c`: an element lies in the span of the powers `xⁱ` with `c i = d` exactly when its image lies in
the span of the powers of the image of `x` with `c i = d`. -/
theorem mem_span_pow_iff {M A : Type*} [CommRing M] [CommRing A] [Algebra ℚ M] [Algebra ℚ A]
    (e : M ≃ₐ[ℚ] A) (x : M) (c d : ℤ) (a : M) :
    a ∈ Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧ a = x ^ i} ↔
      e a ∈ Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧ a = e x ^ i} := by
  rw [← map_span_pow]
  exact (Function.Injective.mem_set_image e.injective).symm

/-- If an isomorphism of `ℚ`-algebras takes `x` to an element whose powers span, degree by degree,
an internal direct sum, then the spans of the powers of `x` make up an internal direct sum too. -/
theorem isInternal_span_pow {M A : Type*} [CommRing M] [CommRing A] [Algebra ℚ M] [Algebra ℚ A]
    (e : M ≃ₐ[ℚ] A) (x : M) (c : ℤ)
    (h : DirectSum.IsInternal fun d : ℤ =>
      Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧ a = e x ^ i}) :
    DirectSum.IsInternal fun d : ℤ =>
      Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧ a = x ^ i} := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  have hmap : (fun d : ℤ => Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧ a = e x ^ i})
      = Submodule.orderIsoMapComap e.toLinearEquiv ∘ fun d : ℤ =>
        Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧ a = x ^ i} :=
    funext fun d => (map_span_pow e x c d).symm
  rw [hmap] at h
  refine ⟨(iSupIndep_map_orderIso_iff _).1 h.1, ?_⟩
  have h2 : Submodule.orderIsoMapComap e.toLinearEquiv (⨆ d : ℤ,
      Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧ a = x ^ i}) = ⊤ := by
    rw [OrderIso.map_iSup]
    exact h.2
  exact (map_eq_top_iff _).1 h2

open Polynomial in
/-- With the generator of the Milnor ring `ℚ[x]/((n + 1) xⁿ)` of `x^{n+1}` in any degree `c`, the
spans of the powers of each degree make the ring a graded algebra. -/
theorem nonempty_gradedAlgebra_span_milnor_root_pow (n : ℕ) (c : ℤ) :
    Nonempty (GradedAlgebra fun d : ℤ =>
      Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧
        a = AdjoinRoot.root (derivative (X ^ (n + 1) : ℚ[X])) ^ i}) := by
  classical
  have h := isInternal_span_pow
    (AdjoinRoot.algEquivOfAssociated ℚ _ _ (associated_derivative_X_pow n))
    (AdjoinRoot.root _) c
    (by rw [AdjoinRoot.algEquivOfAssociated_root]; exact isInternal_span_root_pow n c)
  exact ⟨{ gradedMonoid_span_pow _ c, h.chooseDecomposition with }⟩

open Polynomial in
/-- The isomorphism `x ↦ X` from the Milnor ring of `x^{n+1}` to `ℚ[X]/(Xⁿ)` is graded, whatever
degree `c` the two generators are given: an element lies in the span of the powers `xⁱ` with
`c i = d` exactly when its image lies in the span of the powers `Xⁱ` with `c i = d`. -/
theorem mem_span_milnor_root_pow_iff (n : ℕ) (c d : ℤ)
    (a : AdjoinRoot (derivative (X ^ (n + 1) : ℚ[X]))) :
    a ∈ Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧
        a = AdjoinRoot.root (derivative (X ^ (n + 1) : ℚ[X])) ^ i} ↔
      AdjoinRoot.algEquivOfAssociated ℚ _ _ (associated_derivative_X_pow n) a ∈
        Submodule.span ℚ {a | ∃ i : ℕ, c * (i : ℤ) = d ∧
          a = AdjoinRoot.root (X ^ n : ℚ[X]) ^ i} := by
  rw [mem_span_pow_iff (AdjoinRoot.algEquivOfAssociated ℚ _ _ (associated_derivative_X_pow n)),
    AdjoinRoot.algEquivOfAssociated_root]

end CohomologyRing

end KhovanovRozansky
