/-
The Taft Hopf algebra of dimension nine, in coordinates and by generators and relations.
-/
import Canon.Lemmas.Hopf.Taft
import Canon.Published.Hopf.TaftAlgebra

/-!
# The Taft Hopf algebra of dimension nine

`Published.Taft.taftHopfAlgebra` is the Taft Hopf algebra of a primitive `n`-th root of unity `q` in
a field, by generators and relations, with the relation `g x = q x g`. `Hopf.Taft ζ` is an algebra
of dimension nine in coordinates, for a root `ζ` of `X² + X + 1` in a commutative ring, with the
relation `x g = ζ g x`. Over a field, the second is the first for `n = 3` and `q = ζ⁻¹ = ζ²`.

## Main results

* `Published.Links.TaftAlgebra.exists_bialgEquiv`: the two Hopf algebras are isomorphic, and the
  isomorphism matches the generators.
* `Published.Links.TaftAlgebra.equiv`: the underlying isomorphism of algebras. It matches the
  universal properties, the coproducts, the counits, the antipodes, the characters and the
  integrals.
* `Published.Links.TaftAlgebra.exists_sq_eq`: every Taft Hopf algebra with `n = 3` arises in this
  way.
* `Published.Links.TaftAlgebra.isPrimitiveRoot_sq_iff`: in characteristic three, `ζ²` is not a
  primitive cube root of unity, and `Hopf.Taft ζ` is not the Taft Hopf algebra of a primitive root.
-/

open MulOpposite TensorProduct

namespace Published.Links.TaftAlgebra

universe u

variable {k : Type u} [Field k] (ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0})

/-- The relation `x g = ζ g x`, solved for `g x`. -/
theorem g_mul_x :
    Hopf.Taft.g ζ * Hopf.Taft.x ζ = (ζ : k) ^ 2 • (Hopf.Taft.x ζ * Hopf.Taft.g ζ) := by
  rw [Hopf.Taft.x_mul_g, smul_smul, ← pow_succ, Hopf.pow_three_eq_one_of_root ζ.2, one_smul]

/-- The relation `g x = ζ² x g`, solved for `x g`. -/
theorem x_mul_g : Taft.x ((ζ : k) ^ 2) 3 * Taft.g ((ζ : k) ^ 2) 3 =
    (ζ : k) • (Taft.g ((ζ : k) ^ 2) 3 * Taft.x ((ζ : k) ^ 2) 3) := by
  rw [Taft.g_mul_x, smul_smul, ← pow_succ', Hopf.pow_three_eq_one_of_root ζ.2, one_smul]

/-- The isomorphism of algebras between the Taft algebra of `ζ²`, by generators and relations, and
the algebra in coordinates. -/
noncomputable def equiv : TaftAlgebra k ((ζ : k) ^ 2) 3 ≃ₐ[k] Hopf.Taft ζ :=
  .ofAlgHom
    (Taft.lift (Hopf.Taft.g ζ) (Hopf.Taft.x ζ) (Hopf.Taft.g_pow_three ζ) (Hopf.Taft.x_pow_three ζ)
      (g_mul_x ζ))
    (Hopf.Taft.lift (Taft.g _ 3) (Taft.x _ 3) (Taft.g_pow _ 3) (Taft.x_pow _ 3) (x_mul_g ζ))
    (Hopf.Taft.algHom_ext (by simp) (by simp))
    (Taft.algHom_ext (by simp) (by simp))

/-- The generator `Hopf.Taft.g` of the algebra in coordinates is the generator `Published.Taft.g` of
the Taft algebra. -/
@[simp]
theorem equiv_g : equiv ζ (Taft.g _ 3) = Hopf.Taft.g ζ := Taft.lift_g ..

/-- The generator `Hopf.Taft.x` of the algebra in coordinates is the generator `Published.Taft.x` of
the Taft algebra. -/
@[simp]
theorem equiv_x : equiv ζ (Taft.x _ 3) = Hopf.Taft.x ζ := Taft.lift_x ..

/-- The generator `Hopf.TaftBase.gen` of the group algebra, as a coefficient of the algebra in
coordinates, is the generator `Published.Taft.g` of the Taft algebra. -/
theorem equiv_g_eq_coeffHom : equiv ζ (Taft.g _ 3) = Hopf.SkewCube.coeffHom _ Hopf.TaftBase.gen :=
  equiv_g ζ

section lift

variable {ζ} {B : Type*} [Ring B] [Algebra k B]

/-- For the algebra in coordinates, the universal property `Hopf.SkewCube.lift` is the universal
property `Published.Taft.lift` of the Taft algebra: an algebra map `ψ` on the group algebra and an
element `Y` give the map with `g ↦ ψ g` and `x ↦ Y`. In general, `Hopf.SkewCube.lift` also serves
other rings of coefficients. -/
theorem skewCubeLift_comp_equiv {ψ : Hopf.TaftBase k →ₐ[k] B} {Y : B} (hY : Y ^ 3 = 0)
    (hσ : ∀ a, Y * ψ a =
      ψ (Hopf.TaftBase.twist (ζ : k) (Hopf.pow_three_eq_one_of_root ζ.2) a) * Y) :
    ∃ (hG : ψ .gen ^ 3 = 1) (hGX : ψ .gen * Y = (ζ : k) ^ 2 • (Y * ψ .gen)),
      (Hopf.SkewCube.lift ψ Y hY hσ).comp (equiv ζ).toAlgHom =
        Taft.lift (ψ .gen) Y hG hY hGX := by
  have hG : ψ .gen ^ 3 = 1 := by rw [← map_pow, Hopf.TaftBase.gen_pow_three, map_one]
  have h : Hopf.TaftBase.twist (ζ : k) (Hopf.pow_three_eq_one_of_root ζ.2) .gen =
      (ζ : k) • .gen := by ext <;> simp
  have hGX : ψ .gen * Y = (ζ : k) ^ 2 • (Y * ψ .gen) := by
    rw [hσ, h, map_smul, smul_mul_assoc, smul_smul, ← pow_succ,
      Hopf.pow_three_eq_one_of_root ζ.2, one_smul]
  exact ⟨hG, hGX, Taft.algHom_ext (by simp [Hopf.Taft.g]) (by simp [Hopf.Taft.x])⟩

end lift

/-- The counit `Hopf.Taft.counitAlgHom` of the algebra in coordinates is the counit
`Published.Taft.counit` of the Taft algebra. -/
theorem counitAlgHom_comp_equiv :
    (Hopf.Taft.counitAlgHom ζ).comp (equiv ζ).toAlgHom = Taft.counit :=
  Taft.algHom_ext (by simp) (by simp)

/-- The antipode `Hopf.Taft.antipodeAlgHom` of the algebra in coordinates is the antipode
`Published.Taft.antipode` of the Taft algebra. -/
theorem antipodeAlgHom_comp_equiv :
    (Hopf.Taft.antipodeAlgHom ζ).comp (equiv ζ).toAlgHom =
      (AlgHom.op (equiv ζ).toAlgHom).comp Taft.antipode :=
  Taft.algHom_ext (by simp) (by simp)

/-- The character `Hopf.Taft.character` of the algebra in coordinates is the character
`Published.Taft.character` of the Taft algebra with the same value on `g`. -/
theorem character_comp_equiv (c : k) (hc : c ^ 3 = 1) :
    (Hopf.Taft.character ζ c hc).comp (equiv ζ).toAlgHom = Taft.character c hc :=
  Taft.algHom_ext (by simp [Taft.character]) (by simp [Taft.character])

/-- The element `Hopf.Taft.cointegral` of the algebra in coordinates is the right integral
`Published.Taft.rightIntegral` of the Taft algebra. -/
theorem equiv_rightIntegral : equiv ζ (Taft.rightIntegral _ 3) = Hopf.Taft.cointegral ζ := by
  simp [Taft.rightIntegral, Hopf.Taft.cointegral, Finset.sum_range_succ]

/-- The element `Hopf.Taft.leftCointegral` of the algebra in coordinates is the left integral
`Published.Taft.leftIntegral` of the Taft algebra. -/
theorem equiv_leftIntegral : equiv ζ (Taft.leftIntegral _ 3) = Hopf.Taft.leftCointegral ζ := by
  simp [Taft.leftIntegral, Hopf.Taft.leftCointegral, Finset.sum_range_succ]

section hopf

variable {ζ} (hζ : IsPrimitiveRoot ((ζ : k) ^ 2) 3)

/-- The coproduct `Hopf.Taft.comulAlgHom` of the algebra in coordinates is the coproduct
`Published.Taft.comul` of the Taft algebra. -/
theorem comulAlgHom_comp_equiv :
    (Hopf.Taft.comulAlgHom ζ).comp (equiv ζ).toAlgHom =
      (Algebra.TensorProduct.map (equiv ζ).toAlgHom (equiv ζ).toAlgHom).comp (Taft.comul hζ) :=
  Taft.algHom_ext (by simp) (by simp)

/-- The Hopf algebra `Hopf.Taft ζ` in coordinates is the Taft Hopf algebra
`Published.Taft.taftHopfAlgebra` of the primitive cube root of unity `ζ²`: an isomorphism of Hopf
algebras matches the generators. -/
theorem exists_bialgEquiv : ∃ e : Taft.taftHopfAlgebra hζ ≃ₐc[k] Hopf.Taft ζ,
    e (Taft.g _ 3) = Hopf.Taft.g ζ ∧ e (Taft.x _ 3) = Hopf.Taft.x ζ := by
  let _ := Taft.hopfAlgebra hζ
  exact ⟨.ofAlgEquiv (equiv ζ) (counitAlgHom_comp_equiv ζ) (comulAlgHom_comp_equiv hζ).symm,
    equiv_g ζ, equiv_x ζ⟩

end hopf

/-- Every primitive cube root of unity `q` is the square of a root of `X² + X + 1`, so `Hopf.Taft`
gives every Taft Hopf algebra `Published.Taft.taftHopfAlgebra` of dimension nine. -/
theorem exists_sq_eq {q : k} (hq : IsPrimitiveRoot q 3) :
    ∃ ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0}, (ζ : k) ^ 2 = q := by
  have h : 1 + q + q ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hq.geom_sum_eq_zero (by norm_num)
  exact ⟨⟨q ^ 2, by linear_combination (q ^ 2 - q + 1) * h⟩, by linear_combination q * (q - 1) * h⟩

/-- The square of a root of `X² + X + 1` is a primitive cube root of unity exactly if three is not
zero in the field. If three is zero, then `Hopf.Taft ζ` is still defined, but `ζ²` is not the
parameter of a Taft Hopf algebra `Published.Taft.taftHopfAlgebra`. -/
theorem isPrimitiveRoot_sq_iff : IsPrimitiveRoot ((ζ : k) ^ 2) 3 ↔ (3 : k) ≠ 0 := by
  constructor
  · intro h h3
    have h1 : ((ζ : k) - 1) ^ 2 = 0 := by linear_combination ζ.2 - (ζ : k) * h3
    have h2 : (ζ : k) = 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    exact h.ne_one (by norm_num) (by rw [h2, one_pow])
  · intro h3
    refine IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime ?_ fun h => h3 ?_)
    · rw [← pow_mul, pow_mul', Hopf.pow_three_eq_one_of_root ζ.2, one_pow]
    · linear_combination h - ((ζ : k) - 2) * (ζ.2 - h)

end Published.Links.TaftAlgebra
