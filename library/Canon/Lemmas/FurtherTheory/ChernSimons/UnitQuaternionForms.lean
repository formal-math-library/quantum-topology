/-
The invariant polynomials of the unit quaternions.
-/
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionSimple
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionWessZumino

/-!
# The invariant polynomials of the unit quaternions

The adjoint action of the unit quaternions is transitive on the spheres of their Lie algebra, the
space of the imaginary quaternions. So an invariant polynomial is a multiple of a power of the norm,
and zero if its degree is odd.

## Main results

* `FurtherTheory.UnitQuaternion.exists_adjoint_eq`: elements of the same norm are conjugate.
* `FurtherTheory.UnitQuaternion.invariantForms_apply_eq_zero`: an invariant polynomial of odd degree
  is zero.
* `FurtherTheory.UnitQuaternion.normForm`: the square of the norm.
* `FurtherTheory.UnitQuaternion.exists_invariantForms_apply`: an invariant polynomial of degree two
  is a multiple of it.
-/

open Metric Quaternion
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace FurtherTheory.UnitQuaternion

attribute [local instance] fact_finrank_eq_three_add_one lieGroup_infty_unitSphere

/-- The imaginary quaternion of an element of the Lie algebra. -/
def imaginary : GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ) 1) →L[ℝ] ℍ :=
  LieGroup.algebraDeriv (𝓡 3) unitSphereHom

/-- An element is determined by its quaternion. -/
theorem imaginary_injective : Function.Injective imaginary :=
  injective_mvfderiv_subtypeVal_sphere 1

/-- The quaternions of the elements are those with real part zero. -/
theorem mem_range_imaginary {p : ℍ} : p ∈ Set.range imaginary ↔ p.re = 0 := by
  have h : p ∈ (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ) 1 → ℍ) 1).range ↔ p.re = 0 := by
    rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right,
      Quaternion.inner_def]
    simp
  exact h

/-- Elements of the Lie algebra of the same norm are conjugate. -/
theorem exists_adjoint_eq {x y : GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ) 1)}
    (h : ‖imaginary x‖ = ‖imaginary y‖) :
    ∃ g, LieGroup.adjoint (𝓡 3) (sphere (0 : ℍ) 1) g x = y := by
  obtain ⟨g, hg, he⟩ := exists_mul_eq_mul_of_re_eq (p := imaginary x) (q := imaginary y)
    ((mem_range_imaginary.1 ⟨x, rfl⟩).trans (mem_range_imaginary.1 ⟨y, rfl⟩).symm)
    (by rw [normSq_eq_norm_mul_self, normSq_eq_norm_mul_self, h])
  let u : sphere (0 : ℍ) 1 := ⟨‖g‖⁻¹ • g, by simp [norm_smul, hg]⟩
  refine ⟨u, imaginary_injective ?_⟩
  have hu : unitSphereHom u * unitSphereHom u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  refine (LieGroup.algebraDeriv_adjoint (𝓡 3) unitSphereHom contMDiff_unitSphereHom u x).trans ?_
  have h1 : unitSphereHom u * imaginary x = imaginary y * unitSphereHom u := by
    show (‖g‖⁻¹ • g) * imaginary x = imaginary y * (‖g‖⁻¹ • g)
    rw [smul_mul_assoc, mul_smul_comm, he]
  exact (congrArg (· * unitSphereHom u⁻¹) h1).trans (by rw [mul_assoc, hu, mul_one])

/-- An invariant polynomial of odd degree is zero. -/
theorem invariantForms_apply_eq_zero {k : ℕ}
    (P : LieGroup.invariantForms (𝓡 3) (sphere (0 : ℍ) 1) (2 * k + 1))
    (x : GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ) 1)) : P.1 (fun _ => x) = 0 := by
  obtain ⟨g, hg⟩ := exists_adjoint_eq (x := x) (y := -x) (by rw [map_neg, norm_neg])
  have h := P.2.2 g fun _ => x
  have h1 := P.1.map_smul_univ (fun _ => (-1 : ℝ)) fun _ => x
  simp only [hg] at h
  simp only [neg_smul, one_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  rw [Odd.neg_one_pow ⟨k, rfl⟩, neg_smul, one_smul] at h1
  linarith

/-- The square of the norm, as an invariant form. -/
def normForm : LieGroup.invariantForms (𝓡 3) (sphere (0 : ℍ) 1) 2 :=
  LieGroup.pullbackTraceForm (𝓡 3) unitSphereHom contMDiff_unitSphereHom
    (-LinearMap.toContinuousLinearMap
      { toFun := fun q : ℍ => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
    fun a b => congrArg Neg.neg (by simp only [re_mul]; ring : (a * b).re = (b * a).re)

/-- Its values. -/
theorem normForm_apply (x : GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ) 1)) :
    normForm.1 (fun _ => x) = ‖imaginary x‖ ^ 2 := by
  have h : (imaginary x).re = 0 := mem_range_imaginary.1 ⟨x, rfl⟩
  rw [sq, ← normSq_eq_norm_mul_self, normSq_def']
  show -(imaginary x * imaginary x).re = _
  simp [h]
  ring

/-- An invariant polynomial of degree two is a multiple of the square of the norm. -/
theorem exists_invariantForms_apply
    (P : LieGroup.invariantForms (𝓡 3) (sphere (0 : ℍ) 1) 2) :
    ∃ c : ℝ, ∀ x, P.1 (fun _ => x) = c * ‖imaginary x‖ ^ 2 := by
  obtain ⟨i, h0, h1, h2, h3⟩ : ∃ i : ℍ, i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨e, he⟩ := mem_range_imaginary.2 h0
  have he1 : ‖imaginary e‖ = 1 := by
    rw [he, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← normSq_eq_norm_mul_self, normSq_def',
      h0, h1, h2, h3]
    norm_num
  refine ⟨P.1 fun _ => e, fun x => ?_⟩
  obtain ⟨g, hg⟩ := exists_adjoint_eq (x := ‖imaginary x‖ • e) (y := x) (by
    rw [map_smul, norm_smul, he1, mul_one, norm_norm])
  have h := P.2.2 g fun _ => ‖imaginary x‖ • e
  have h4 := P.1.map_smul_univ (fun _ => ‖imaginary x‖) fun _ => e
  simp only [hg] at h
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h4
  rw [h, h4, smul_eq_mul, mul_comm]

end FurtherTheory.UnitQuaternion
