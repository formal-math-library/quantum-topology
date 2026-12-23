import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Homology of a differential module over a field

A differential module is a module `M` with an endomorphism `d` such that `d ∘ d = 0`.  Its
homology is the quotient of the cycles `ker d` by the boundaries, written here with Mathlib
pieces as `LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)`.

Over a field and for finite-dimensional `M` the dimension of the homology is
`dim M - 2 * rank d`.  The rank of an explicit matrix is in turn certified by a rank
factorisation, so these lemmas reduce the dimension of the homology of an explicit finite
complex to finitely many matrix identities.

## Main results

* `DifferentialModule.homologyCongr`: a linear equivalence intertwining two differentials induces
  an equivalence of their homologies.
* `DifferentialModule.finrank_homology_add`: `dim H + 2 * rank d = dim M`.
* `DifferentialModule.rank_eq_of_factorization`: a matrix `B * C` with `B` left invertible and
  `C` right invertible, the middle index type having `r` elements, has rank `r`.
* `DifferentialModule.finrank_homology_mulVecLin`: the two combined, for the endomorphism of
  `ι → K` given by a square matrix.
* `DifferentialModule.homologyCongrOfEquiv`: relabelling the indices of a square matrix along a
  bijection does not change the homology.
-/

namespace DifferentialModule

open Module

section Congr

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A linear equivalence intertwining two differentials carries cycles onto cycles. -/
theorem map_ker_eq (e : M ≃ₗ[R] N) (d : M →ₗ[R] M) (d' : N →ₗ[R] N)
    (h : ∀ x, e (d x) = d' (e x)) :
    (LinearMap.ker d).map (e : M →ₗ[R] N) = LinearMap.ker d' := by
  ext y
  rw [Submodule.mem_map, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker] at hx
    change d' (e x) = 0
    rw [← h, hx, map_zero]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [LinearMap.mem_ker]
    apply e.injective
    rw [h, e.apply_symm_apply, hy, map_zero]

/-- The equivalence between the cycles of two differential modules induced by a linear
equivalence intertwining the differentials. -/
def kerCongr (e : M ≃ₗ[R] N) (d : M →ₗ[R] M) (d' : N →ₗ[R] N) (h : ∀ x, e (d x) = d' (e x)) :
    LinearMap.ker d ≃ₗ[R] LinearMap.ker d' :=
  e.ofSubmodules _ _ (map_ker_eq e d d' h)

/-- The equivalence of cycles induced by an intertwining equivalence acts as that equivalence. -/
theorem coe_kerCongr (e : M ≃ₗ[R] N) (d : M →ₗ[R] M) (d' : N →ₗ[R] N)
    (h : ∀ x, e (d x) = d' (e x)) (x : LinearMap.ker d) :
    (kerCongr e d d' h x : N) = e x := rfl

/-- The equivalence between the homologies `ker d / im d` of two differential modules induced
by a linear equivalence intertwining the differentials. -/
def homologyCongr (e : M ≃ₗ[R] N) (d : M →ₗ[R] M) (d' : N →ₗ[R] N)
    (h : ∀ x, e (d x) = d' (e x)) :
    (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[R]
      (LinearMap.ker d' ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d')) :=
  Submodule.Quotient.equiv _ _ (kerCongr e d d' h) (by
    ext y
    rw [Submodule.mem_map]
    change (∃ x : LinearMap.ker d, (x : M) ∈ LinearMap.range d ∧ kerCongr e d d' h x = y) ↔
      (y : N) ∈ LinearMap.range d'
    constructor
    · rintro ⟨x, ⟨w, hw⟩, rfl⟩
      refine ⟨e w, ?_⟩
      rw [coe_kerCongr, ← hw, h]
    · rintro ⟨w, hw⟩
      refine ⟨(kerCongr e d d' h).symm y, ⟨e.symm w, ?_⟩, LinearEquiv.apply_symm_apply _ y⟩
      apply e.injective
      rw [h, e.apply_symm_apply, hw, ← coe_kerCongr e d d' h, LinearEquiv.apply_symm_apply])

end Congr

section Linear

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- In a differential module every boundary is a cycle. -/
theorem range_le_ker (d : M →ₗ[K] M) (h : d ∘ₗ d = 0) : LinearMap.range d ≤ LinearMap.ker d := by
  rintro _ ⟨x, rfl⟩
  exact LinearMap.congr_fun h x

/-- The dimension of the homology `ker d / im d` of a finite-dimensional differential module,
plus twice the rank of `d`, is the dimension of the module. -/
theorem finrank_homology_add [FiniteDimensional K M] (d : M →ₗ[K] M) (h : d ∘ₗ d = 0) :
    finrank K (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) +
      2 * finrank K (LinearMap.range d) = finrank K M := by
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range d).submoduleOf (LinearMap.ker d))
  have h2 : finrank K ((LinearMap.range d).submoduleOf (LinearMap.ker d)) =
      finrank K (LinearMap.range d) :=
    (Submodule.submoduleOfEquivOfLe (range_le_ker d h)).finrank_eq
  have h3 := LinearMap.finrank_range_add_finrank_ker d
  omega

/-- The dimension of the homology of a finite-dimensional differential module whose
differential has rank `r`. -/
theorem finrank_homology_eq [FiniteDimensional K M] (d : M →ₗ[K] M) (h : d ∘ₗ d = 0) {r : ℕ}
    (hr : finrank K (LinearMap.range d) = r) :
    finrank K (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) =
      finrank K M - 2 * r := by
  have := finrank_homology_add d h
  omega

end Linear

section Matrix

variable {K : Type*} [Field K]
variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq p]

/-- **Rank factorisation certificate.** If `M = B * C` where `B` has a left inverse and `C` has a
right inverse, then the rank of `M` is the number of elements of the middle index type. -/
theorem rank_eq_of_factorization (M : Matrix m n K) (B : Matrix m p K) (C : Matrix p n K)
    (B' : Matrix p m K) (C' : Matrix n p K) (hM : M = B * C) (hB : B' * B = 1) (hC : C * C' = 1) :
    M.rank = Fintype.card p := by
  apply le_antisymm
  · rw [hM]
    exact (Matrix.rank_mul_le_left B C).trans (Matrix.rank_le_card_width B)
  · have h1 : (1 : Matrix p p K) = B' * M * C' := by
      rw [hM, ← Matrix.mul_assoc, hB, Matrix.one_mul, hC]
    calc Fintype.card p = (1 : Matrix p p K).rank := Matrix.rank_one.symm
      _ = (B' * M * C').rank := by rw [← h1]
      _ ≤ (B' * M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_mul_le_right _ _

/-- The homology of the differential module `x ↦ M *ᵥ x` on `n → K`, for a square matrix `M`
with `M * M = 0` and a rank factorisation certificate `M = B * C` through the index type `p`,
has dimension `card n - 2 * card p`. -/
theorem finrank_homology_mulVecLin (M : Matrix n n K) (hMM : M * M = 0) (B : Matrix n p K)
    (C : Matrix p n K) (B' : Matrix p n K) (C' : Matrix n p K) (hM : M = B * C)
    (hB : B' * B = 1) (hC : C * C' = 1) :
    finrank K (LinearMap.ker M.mulVecLin ⧸
      (LinearMap.range M.mulVecLin).submoduleOf (LinearMap.ker M.mulVecLin)) =
      Fintype.card n - 2 * Fintype.card p := by
  have hd : M.mulVecLin ∘ₗ M.mulVecLin = 0 := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hMM, Matrix.zero_mulVec, LinearMap.zero_apply]
  have hr : finrank K (LinearMap.range M.mulVecLin) = Fintype.card p :=
    rank_eq_of_factorization M B C B' C' hM hB hC
  rw [finrank_homology_eq _ hd hr, Module.finrank_fintype_fun_eq_card]

end Matrix

section Reindex

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Relabelling the indices of a square matrix along a bijection gives an equivalence between the
homologies `ker / im` of the endomorphisms `v ↦ v ᵥ* L` of the two function modules; it is
induced by `f ↦ f ∘ e.symm`. -/
def homologyCongrOfEquiv (e : ι ≃ κ) (L' : Matrix ι ι R) (L : Matrix κ κ R)
    (h : ∀ x y, L' x y = L (e x) (e y)) :
    (LinearMap.ker L'.vecMulLinear ⧸
      (LinearMap.range L'.vecMulLinear).submoduleOf (LinearMap.ker L'.vecMulLinear)) ≃ₗ[R]
    (LinearMap.ker L.vecMulLinear ⧸
      (LinearMap.range L.vecMulLinear).submoduleOf (LinearMap.ker L.vecMulLinear)) :=
  homologyCongr (LinearEquiv.funCongrLeft R R e.symm) _ _ (by
    intro f
    funext y
    show Matrix.vecMul f L' (e.symm y) = Matrix.vecMul (fun z => f (e.symm z)) L y
    simp only [Matrix.vecMul, dotProduct]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h, Equiv.symm_apply_apply, Equiv.apply_symm_apply])

end Reindex

end DifferentialModule
