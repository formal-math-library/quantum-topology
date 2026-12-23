import Canon.Lemmas.Frobenius.Copairing
import Canon.Lemmas.TensorCat.ModuleCatAlgebra
import Canon.Other.Proofs.Category.Frobenius.Symmetric
import Canon.TensorCat.SeparableAlgebra

/-!
# Separable algebras and inverse copairings in two versions

Separable algebras occur in the library as algebras over a commutative ring with a separability
idempotent, `Canon.IsSeparableAlgebra`, and as algebra objects of a monoidal category whose
multiplication has a section of bimodules, `TensorCat.IsSeparableAlgebra`. The algebra objects of
the category of `k`-modules are the `k`-algebras, and for them the two notions agree.

The copairing inverse to a bilinear form is defined by the snake relations alone in
`Canon.IsInverseCopairing`, for a form on any module, and together with the laws of a Frobenius
form in `Frobenius.IsInverseCopairing`, for a form on an algebra. The two agree for the associative
forms, those with `b(x * y, z) = b(x, y * z)`, and an example shows that they differ for others.

## Main results

* `Published.Links.Frobenius.isSeparableAlgebra_iff`: the two notions of separability agree for
  algebras over a commutative ring.
* `Published.Links.Frobenius.isSeparableAlgebra_monObj_iff`: they agree for every algebra object of
  the category of `k`-modules.
* `Published.Links.Frobenius.isSeparableAlgebra_ulift_iff`: the first result for a ring and an
  algebra in different universes.
* `Published.Links.Frobenius.isInverseCopairing_iff`: the two notions of inverse copairing agree
  for associative forms.
* `Published.Links.Frobenius.exists_isInverseCopairing_not_isInverseCopairing`: they differ for a
  form on `ℚ × ℚ` that is not associative.
-/

universe v u

open CategoryTheory TensorCat.ModuleCatAlgebra
open scoped TensorProduct

namespace Published.Links.Frobenius

section Separable

/-- Separable algebras `Canon.IsSeparableAlgebra` are separable algebra objects
`TensorCat.IsSeparableAlgebra`: an algebra `A` over a commutative ring `k` has a separability
idempotent exactly when `A`, as an algebra object of the category of `k`-modules, has a
multiplication with a section of bimodules. -/
theorem isSeparableAlgebra_iff (k A : Type u) [CommRing k] [Ring A] [Algebra k A] :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
    Canon.IsSeparableAlgebra k A ↔ TensorCat.IsSeparableAlgebra (ModuleCat.of k A) := by
  let _ := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
  constructor
  · rintro ⟨e, hc, he⟩
    refine ⟨ModuleCat.ofHom (mulLeftTmulOne e), ?_, ?_, ?_⟩
    · ext a
      rw [ofHom_comp_mul_apply, mulLeftTmulOne_apply, mul'_tmul_one_mul, he, mul_one]
      rfl
    · refine ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_
      rw [whiskerLeft_ofHom_mul_apply, mul_comp_ofHom_apply, mulLeftTmulOne_apply,
        mulLeftTmulOne_apply, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    · refine ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_
      rw [whiskerRight_ofHom_mul_apply, mul_comp_ofHom_apply, mulLeftTmulOne_apply,
        mulLeftTmulOne_apply, mul_assoc, ← hc b, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  · rintro ⟨s, h, hl, hr⟩
    refine ⟨s.hom (1 : A), fun w => ?_, congr($(h).hom (1 : A))⟩
    have hl := congr($(hl).hom (w ⊗ₜ[k] (1 : A)))
    have hr := congr($(hr).hom ((1 : A) ⊗ₜ[k] w))
    rw [← ModuleCat.ofHom_hom s, whiskerLeft_ofHom_mul_apply, mul_comp_ofHom_apply, mul_one] at hl
    rw [← ModuleCat.ofHom_hom s, whiskerRight_ofHom_mul_apply, mul_comp_ofHom_apply, one_mul] at hr
    exact hl.trans hr.symm

open ModuleCat.MonModuleEquivalenceAlgebra in
/-- An algebra object `M` of the category of `k`-modules is separable in the sense of
`TensorCat.IsSeparableAlgebra` exactly when the `k`-algebra `M` is separable in the sense of
`Canon.IsSeparableAlgebra`. -/
theorem isSeparableAlgebra_monObj_iff (k : Type u) [CommRing k] (M : ModuleCat.{u} k) [MonObj M] :
    Canon.IsSeparableAlgebra k M ↔ TensorCat.IsSeparableAlgebra M := by
  have h : inverseObj (AlgCat.of k M) = ‹MonObj M› := by
    ext : 2
    exact TensorProduct.ext rfl
  have := isSeparableAlgebra_iff k M
  rwa [h] at this

/-- Separability passes along a surjective homomorphism of algebras, also when the ground ring is
replaced by an algebra over it. -/
theorem isSeparableAlgebra_of_surjective {k k' A A' : Type*} [CommRing k] [CommRing k'] [Ring A]
    [Ring A'] [Algebra k A] [Algebra k k'] [Algebra k' A'] [Algebra k A'] [IsScalarTower k k' A']
    (f : A →ₐ[k] A') (hf : Function.Surjective f) (h : Canon.IsSeparableAlgebra k A) :
    Canon.IsSeparableAlgebra k' A' := by
  obtain ⟨e, hc, he⟩ := h
  let g : A ⊗[k] A →ₐ[k] A' ⊗[k'] A' := Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k'] A').comp f)
    (((Algebra.TensorProduct.includeRight : A' →ₐ[k'] A' ⊗[k'] A').restrictScalars k).comp f)
    fun x y => by simp [commute_iff_eq]
  have hg (x y : A) : g (x ⊗ₜ[k] y) = f x ⊗ₜ[k'] f y :=
    (Algebra.TensorProduct.lift_tmul _ _ _ x y).trans (by simp)
  refine ⟨g e, fun w => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := hf w
    have := congrArg g (hc w)
    simpa [hg] using this
  · have hm (t : A ⊗[k] A) : LinearMap.mul' k' A' (g t) = f (LinearMap.mul' k A t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [hg]
      | add s t hs ht => simp [hs, ht]
    rw [hm, he, map_one]

attribute [local instance] ULift.algebra' in
/-- Separable algebras `Canon.IsSeparableAlgebra` are separable algebra objects
`TensorCat.IsSeparableAlgebra`, for a ring `k` and an algebra `A` in different universes: both are
first lifted to a common one. -/
theorem isSeparableAlgebra_ulift_iff (k : Type u) (A : Type v) [CommRing k] [Ring A]
    [Algebra k A] :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj
      (AlgCat.of (ULift.{v} k) (ULift.{u} A))
    Canon.IsSeparableAlgebra k A ↔
      TensorCat.IsSeparableAlgebra (ModuleCat.of (ULift.{v} k) (ULift.{u} A)) := by
  rw [← isSeparableAlgebra_iff]
  constructor
  · exact isSeparableAlgebra_of_surjective (ULift.algEquiv (R := k) (A := A)).symm.toAlgHom
      (ULift.algEquiv (R := k) (A := A)).symm.surjective
  · exact isSeparableAlgebra_of_surjective (k := ULift.{v} k)
      (ULift.algEquiv (R := ULift.{v} k) (A := A)).toAlgHom
      (ULift.algEquiv (R := ULift.{v} k) (A := A)).surjective

end Separable

section Copairing

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The copairings `Canon.IsInverseCopairing` inverse to a bilinear form on a module are the
tensors that satisfy the snake relations `Frobenius.SnakeRelations` with it. -/
theorem isInverseCopairing_iff_snakeRelations {M : Type*} [AddCommMonoid M] [Module k M]
    (b : M →ₗ[k] M →ₗ[k] k) (e : M ⊗[k] M) :
    Canon.IsInverseCopairing b e ↔ _root_.Frobenius.SnakeRelations b e :=
  and_comm

/-- The inverse copairings `Frobenius.IsInverseCopairing` on an algebra are the inverse copairings
`Canon.IsInverseCopairing` of the associative forms, those with `b(x * y, z) = b(x, y * z)`. -/
theorem isInverseCopairing_iff (b : A →ₗ[k] A →ₗ[k] k) (e : A ⊗[k] A) :
    _root_.Frobenius.IsInverseCopairing b e ↔
      Canon.IsInverseCopairing b e ∧ ∀ x y z : A, b (x * y) z = b x (y * z) :=
  ⟨fun h => ⟨h.snake.symm, h.assoc⟩, fun h =>
    _root_.Frobenius.isInverseCopairing_of_assoc_of_snakeRelations h.2 h.1.symm⟩

/-- The form `((a, b), (c, d)) ↦ a * d + b * c` on `ℚ × ℚ` has a copairing inverse to it in the
sense of `Canon.IsInverseCopairing`, and none in the sense of `Frobenius.IsInverseCopairing`: it
is not associative. -/
theorem exists_isInverseCopairing_not_isInverseCopairing :
    ∃ b : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ, (∃ e, Canon.IsInverseCopairing b e) ∧
      ¬ ∃ e, _root_.Frobenius.IsInverseCopairing b e := by
  let p : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ
  let q : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ
  refine ⟨p.smulRight q + q.smulRight p,
    ⟨((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ) + ((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ),
      fun x => ?_, fun x => ?_⟩, ?_⟩
  · ext <;> simp [p, q]
  · ext <;> simp [p, q]
  · rintro ⟨e, he⟩
    simpa [p, q] using he.assoc (1, 0) (1, 0) (0, 1)

end Copairing

end Published.Links.Frobenius
