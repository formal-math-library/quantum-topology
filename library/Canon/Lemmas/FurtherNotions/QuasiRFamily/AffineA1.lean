/-
The quasi-R-matrix of the affine quantum group of type `A₁⁽¹⁾` in degree `α₀ + α₁`.
-/
import Canon.Lemmas.FurtherNotions.QuasiRFamily.AffineComponent
import Canon.Lemmas.FurtherNotions.QuasiRFamily.KacMoody

/-!
# The quasi-R-matrix of type `A₁⁽¹⁾` in degree `α₀ + α₁`

For the affine Cartan datum of type `A₁⁽¹⁾` the component of degree `α₀ + α₁` of the quasi-R-matrix
over `ℚ(X)` has the coefficient `(X - X⁻¹) / (X + X⁻¹)`.  So it is not a combination with
coefficients in `ℤ[X, X⁻¹]` of tensors of elements of Lusztig's integral forms, and it has no value
at the complex number `i`.

* `FurtherNotions.QuasiRFamily.affineA1_apply`: the component.
* `FurtherNotions.QuasiRFamily.affineA1_not_isQuasiRMatrix`: there is no quasi-R-matrix at a unit `ζ`
  with `ζ + ζ⁻¹ = 0` of a commutative ring with `2 ≠ 0`.
-/

open scoped TensorProduct

namespace FurtherNotions.QuasiRFamily

open QuantumGroup QuantumGroup.Uq CartanDatum

/-- The component of degree `α₀ + α₁` of the quasi-R-matrix of type `A₁⁽¹⁾`. -/
theorem affineA1_apply {k : Type*} [Field k] {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {Θ : (Fin 2 →₀ ℤ) → Uq k q (RootDatum.rootLattice affineA1) ⊗[k]
      Uq k q (RootDatum.rootLattice affineA1)} (h : IsQuasiRMatrix k q affineA1 Θ) :
    Θ ((RootDatum.rootLattice affineA1).root 0 + (RootDatum.rootLattice affineA1).root 1) =
      affineComponent k q := by
  refine eq_affineComponent hq
    (h.mem_tensorSpan (by rw [map_add, height_root, height_root]; norm_num)) (fun i j hij => ?_)
    (h.comul_F_mul _)
  have hsum : (RootDatum.rootLattice affineA1).root 0 + (RootDatum.rootLattice affineA1).root 1 -
      (RootDatum.rootLattice affineA1).root i = (RootDatum.rootLattice affineA1).root j := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    exacts [add_sub_cancel_left _ _, add_sub_cancel_right _ _]
  rw [hsum, apply_root hq h, show affineA1.d j = 1 from rfl, pow_one, Units.val_inv_eq_inv_val]

/-- **The quasi-R-matrix of type `A₁⁽¹⁾` has a pole**: at a unit `ζ` of a commutative ring with
`ζ + ζ⁻¹ = 0` and `2 ≠ 0`, such as the complex number `i`, its component of degree `α₀ + α₁` has no
value. -/
theorem affineA1_not_isQuasiRMatrix {B : Type*} [CommRing B] {ζ : Bˣ}
    (hζ : (ζ : B) + ((ζ⁻¹ : Bˣ) : B) = 0) (h2 : (2 : B) ≠ 0)
    (Θ : (Fin 2 →₀ ℤ) → RestrictedUq (RootDatum.rootLattice affineA1) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice affineA1) B ζ) :
    ¬ RestrictedUq.IsQuasiRMatrix affineA1 B ζ Θ := by
  rintro ⟨Θ₀, ⟨h₀, h⟩, -⟩
  obtain ⟨d, hd, n, x, y, -, hxy, -⟩ := h
    ((RootDatum.rootLattice affineA1).root 0 + (RootDatum.rootLattice affineA1).root 1)
  rw [affineA1_apply genericParameter_pow_ne_one h₀] at hxy
  obtain ⟨r, hr⟩ := exists_mul_eq_of_smul_affineComponent x y d hxy
  have h1 := congrArg (RestrictedUq.specializationHom B ζ) hr
  have hp := RestrictedUq.map_parameterUnit B ζ
  have h3 : RestrictedUq.specializationHom B ζ (RestrictedUq.parameterUnit : _) = ζ :=
    congrArg Units.val hp
  have h4 : RestrictedUq.specializationHom B ζ
      ((RestrictedUq.parameterUnit⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) : _) = ((ζ⁻¹ : Bˣ) : B) :=
    congrArg (fun u : Bˣ => ((u⁻¹ : Bˣ) : B)) hp
  rw [map_mul, map_mul, map_add, map_sub, h3, h4, hζ, zero_mul] at h1
  have h5 : (ζ : B) - ((ζ⁻¹ : Bˣ) : B) = 0 := hd.mul_left_eq_zero.1 h1.symm
  refine h2 (ζ.isUnit.mul_left_eq_zero.1 ?_)
  linear_combination hζ + h5

end FurtherNotions.QuasiRFamily
