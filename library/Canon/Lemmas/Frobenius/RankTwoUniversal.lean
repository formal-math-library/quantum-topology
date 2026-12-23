/-
Every rank two Frobenius extension is a twist of a quadratic algebra with the coordinate trace.
-/
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Rank two Frobenius extensions are twists of quadratic algebras

Let `A` be a commutative algebra over `R` that is free of rank two.  Then `1` extends to a basis
`1, X` of `A`, so `A` is the quadratic algebra `R[X]/(X² - h X - t)`.  A nondegenerate functional
on `A` is the coefficient of `X` precomposed with multiplication by a unit.

## Main results

* `RankTwoFrobenius.exists_basis_one`: a basis whose first vector is `1`.
* `RankTwoFrobenius.exists_algEquiv_twist`: the isomorphism with a quadratic algebra and the
  unit of the twist.
-/

namespace RankTwoFrobenius

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The coordinates of `1` in a basis of two elements generate the unit ideal. -/
theorem exists_coord_one_bezout (b : Module.Basis (Fin 2) R A) :
    ∃ r s : R, b.repr 1 0 * r + b.repr 1 1 * s = 1 := by
  refine ⟨b.repr (b 0 * b 0) 0, b.repr (b 0 * b 1) 0, ?_⟩
  have h : b.repr 1 0 • (b 0 * b 0) + b.repr 1 1 • (b 0 * b 1) = b 0 := by
    conv_rhs => rw [← mul_one (b 0), ← b.sum_repr 1, Fin.sum_univ_two, mul_add]
    rw [mul_smul_comm, mul_smul_comm]
  have := congrArg (fun a => b.repr a 0) h
  simpa using this

/-- A free algebra of rank two has a basis whose first vector is `1`. -/
theorem exists_basis_one (b : Module.Basis (Fin 2) R A) :
    ∃ c : Module.Basis (Fin 2) R A, c 0 = 1 := by
  obtain ⟨r, s, hrs⟩ := exists_coord_one_bezout b
  let u := b.repr 1 0
  let v := b.repr 1 1
  let T : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
    { toFun := fun x => ![x 0 * u - x 1 * s, x 0 * v + x 1 * r]
      invFun := fun x => ![x 0 * r + x 1 * s, -(x 0 * v) + x 1 * u]
      map_add' := fun x y => by
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun a x => by
        funext i
        fin_cases i <;> simp <;> ring
      left_inv := fun x => by
        funext i
        fin_cases i <;> simp
        · linear_combination (x 0) * hrs
        · linear_combination (x 1) * hrs
      right_inv := fun x => by
        funext i
        fin_cases i <;> simp
        · linear_combination (x 0) * hrs
        · linear_combination (x 1) * hrs }
  refine ⟨Module.Basis.ofEquivFun (b.equivFun.trans T.symm), ?_⟩
  apply (b.equivFun.trans T.symm).injective
  rw [Module.Basis.coe_ofEquivFun]
  simp only [LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply]
  refine T.injective ?_
  rw [LinearEquiv.apply_symm_apply]
  funext i
  fin_cases i <;> simp [T, u, v]

/-- A free algebra of rank two is a quadratic algebra over the ground ring. -/
theorem exists_algEquiv_quadraticAlgebra (b : Module.Basis (Fin 2) R A) :
    ∃ h t : R, Nonempty (QuadraticAlgebra R t h ≃ₐ[R] A) := by
  obtain ⟨c, hc⟩ := exists_basis_one b
  refine ⟨c.repr (c 1 * c 1) 1, c.repr (c 1 * c 1) 0, ?_⟩
  have hX : c 1 * c 1 = c.repr (c 1 * c 1) 0 • (1 : A) + c.repr (c 1 * c 1) 1 • c 1 := by
    conv_lhs => rw [← c.sum_repr (c 1 * c 1), Fin.sum_univ_two, hc]
  let f := QuadraticAlgebra.lift ⟨c 1, hX⟩
  have hf : ∀ z, f z = z.re • c 0 + z.im • c 1 := fun z => by
    rw [hc]
    simp [f, QuadraticAlgebra.lift]
  refine ⟨AlgEquiv.ofBijective f ⟨fun z w hzw => ?_, fun a => ⟨⟨c.repr a 0, c.repr a 1⟩, ?_⟩⟩⟩
  · rw [hf, hf] at hzw
    have h0 := congrArg (fun a => c.repr a 0) hzw
    have h1 := congrArg (fun a => c.repr a 1) hzw
    simp at h0 h1
    exact QuadraticAlgebra.ext h0 h1
  · rw [hf]
    conv_rhs => rw [← c.sum_repr a, Fin.sum_univ_two]

/-- An element of a quadratic algebra is determined by the coefficients of `ω` in it and in its
product with `ω`. -/
theorem eq_of_im_eq {h t : R} {z w : QuadraticAlgebra R t h} (h₁ : z.im = w.im)
    (h₂ : (z * ⟨0, 1⟩).im = (w * ⟨0, 1⟩).im) : z = w := by
  refine QuadraticAlgebra.ext ?_ h₁
  simp [h₁] at h₂
  exact h₂

/-- **Universality in rank two.**  A nondegenerate functional on a free algebra of rank two is
the coefficient of `X` in a quadratic algebra isomorphic to it, twisted by a unit. -/
theorem exists_algEquiv_twist (hrank : Nonempty (Module.Basis (Fin 2) R A))
    (ε : A →ₗ[R] R) (hε : Function.Bijective fun a : A => ε ∘ₗ LinearMap.mulLeft R a) :
    ∃ (h t : R) (e : QuadraticAlgebra R t h ≃ₐ[R] A) (y : Aˣ),
      ∀ a, ε a = (e.symm (y * a)).im := by
  obtain ⟨h, t, ⟨e⟩⟩ := exists_algEquiv_quadraticAlgebra hrank.some
  let y₀ : QuadraticAlgebra R t h := ⟨ε (e ⟨0, 1⟩) - h * ε 1, ε 1⟩
  have key : ∀ z, ε (e z) = (y₀ * z).im := fun z => by
    have hz : z = z.re • (1 : QuadraticAlgebra R t h) + z.im • ⟨0, 1⟩ := by
      refine QuadraticAlgebra.ext ?_ ?_ <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, map_one, smul_eq_mul]
    simp [y₀]
    ring
  obtain ⟨b, hb⟩ := hε.2 ((QuadraticAlgebra.imₗ (R := R) (a := t) (b := h)) ∘ₗ
    e.symm.toAlgHom.toLinearMap)
  have hb' : ∀ z, (y₀ * e.symm b * z).im = z.im := fun z => by
    have := LinearMap.congr_fun hb (e z)
    simp at this
    rw [mul_assoc, ← key, map_mul, e.apply_symm_apply, this]
  have hy : y₀ * e.symm b = 1 :=
    eq_of_im_eq (by simpa using hb' 1) (by rw [one_mul]; exact hb' _)
  refine ⟨h, t, e, ⟨e y₀, b, ?_, ?_⟩, fun a => ?_⟩
  · rw [← e.apply_symm_apply b, ← map_mul, hy, map_one]
  · rw [mul_comm, ← e.apply_symm_apply b, ← map_mul, hy, map_one]
  · rw [map_mul, e.symm_apply_apply, ← key, e.apply_symm_apply]

end RankTwoFrobenius
