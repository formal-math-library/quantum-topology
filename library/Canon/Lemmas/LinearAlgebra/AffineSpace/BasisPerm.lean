/-
Affine maps that permute the points of an affine basis.
-/
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Determinant

/-!
# Affine maps permuting the points of an affine basis

Let `b` be an affine basis of a finite-dimensional vector space `E` over a field, for instance
the vertices of a simplex of full dimension, and `σ` a permutation of its index set.

* `AffineBasis.exists_affineMap_apply_eq_perm`: there is an affine map `F` of `E` with
  `F (b i) = b (σ i)` for all `i`.
* `AffineBasis.det_linear_of_apply_eq_perm`: the linear part of such a map has determinant the
  signature of `σ`.

Both follow from the case of a transposition, `AffineBasis.exists_affineMap_swap`, where the map
is `p ↦ p + (b.coord y p - b.coord x p) • (b x - b y)`, whose linear part is a reflection.
-/

open Module

namespace AffineBasis

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]

/-- For two distinct points of an affine basis there is an affine map exchanging them and fixing
the other points of the basis; its linear part has determinant `-1`. -/
theorem exists_affineMap_swap (b : AffineBasis ι k E) {x y : ι} (hxy : x ≠ y) :
    ∃ S : E →ᵃ[k] E, (∀ i, S (b i) = b (Equiv.swap x y i)) ∧ LinearMap.det S.linear = -1 := by
  let w : E := b x - b y
  let S : E →ᵃ[k] E := AffineMap.id k E +
    (LinearMap.toSpanSingleton k E w).toAffineMap.comp (b.coord y - b.coord x)
  have hS : ∀ p, S p = p + (b.coord y p - b.coord x p) • w := fun p => rfl
  refine ⟨S, fun i => ?_, ?_⟩
  · rw [hS]
    by_cases hix : i = x
    · subst hix
      rw [Equiv.swap_apply_left, b.coord_apply_ne hxy.symm, b.coord_apply_eq]
      simp only [w]
      module
    · by_cases hiy : i = y
      · subst hiy
        rw [Equiv.swap_apply_right, b.coord_apply_eq, b.coord_apply_ne hxy]
        simp only [w]
        module
      · rw [Equiv.swap_apply_of_ne_of_ne hix hiy, b.coord_apply_ne (Ne.symm hiy),
          b.coord_apply_ne (Ne.symm hix)]
        simp
  · have hlin : S.linear = LinearMap.transvection ((b.coord y).linear - (b.coord x).linear) w := by
      ext v
      simp [S, LinearMap.transvection.apply]
    have hw : ((b.coord y).linear - (b.coord x).linear) w = -2 := by
      have h1 : (b.coord y).linear w = b.coord y (b x) - b.coord y (b y) :=
        (b.coord y).linearMap_vsub (b x) (b y)
      have h2 : (b.coord x).linear w = b.coord x (b x) - b.coord x (b y) :=
        (b.coord x).linearMap_vsub (b x) (b y)
      rw [LinearMap.sub_apply, h1, h2, b.coord_apply_eq, b.coord_apply_eq,
        b.coord_apply_ne hxy, b.coord_apply_ne hxy.symm]
      ring
    rw [hlin, LinearMap.transvection.det, hw]
    ring

/-- An affine map that permutes the points of an affine basis by a permutation `σ` has a linear
part of determinant the signature of `σ`. -/
theorem det_linear_of_apply_eq_perm (b : AffineBasis ι k E) (σ : Equiv.Perm ι) (F : E →ᵃ[k] E)
    (hF : ∀ i, F (b i) = b (σ i)) :
    LinearMap.det F.linear = ((Equiv.Perm.sign σ : ℤ) : k) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing F with
  | one =>
    obtain ⟨i₀⟩ := b.nonempty
    have h : F.linear = LinearMap.id := by
      refine (b.basisOf i₀).ext fun j => ?_
      rw [b.basisOf_apply, F.linearMap_vsub, hF, hF]
      rfl
    rw [h, LinearMap.det_id]
    simp
  | swap_mul τ x y hxy ih =>
    obtain ⟨S, hS, hdet⟩ := b.exists_affineMap_swap hxy
    have hG : ∀ i, (S.comp F) (b i) = b (τ i) := by
      intro i
      rw [AffineMap.comp_apply, hF, hS, Equiv.Perm.mul_apply, Equiv.swap_apply_self]
    have h1 := ih (S.comp F) hG
    rw [AffineMap.comp_linear, LinearMap.det_comp, hdet] at h1
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
    push_cast
    linear_combination -h1

/-- Every permutation of the points of an affine basis is induced by an affine map. -/
theorem exists_affineMap_apply_eq_perm (b : AffineBasis ι k E) (σ : Equiv.Perm ι) :
    ∃ F : E →ᵃ[k] E, ∀ i, F (b i) = b (σ i) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨AffineMap.id k E, fun i => rfl⟩
  | swap_mul τ x y hxy ih =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨S, hS, -⟩ := b.exists_affineMap_swap hxy
    exact ⟨S.comp F, fun i => by rw [AffineMap.comp_apply, hF, hS, Equiv.Perm.mul_apply]⟩

end AffineBasis
