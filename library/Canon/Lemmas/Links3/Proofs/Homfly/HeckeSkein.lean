/-
The Hecke algebra in the HOMFLY skein category, and the standard isomorphism of the skein algebra of
oriented tangles with the Hecke algebra.
-/
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Field
import Canon.Lemmas.ComparisonTheorems.TangleSkein.StandardIso
import Canon.Lemmas.FurtherTheory.HomflySkein.Faithful
import Canon.Lemmas.Hecke.Seminormal.BaseChange
import Canon.QuantumGroup.QNumber

/-!
# The Hecke algebra in the HOMFLY skein category

`FurtherTheory.HomflySkein.heckeEquiv` identifies the Hecke algebra with the quadratic relation
`T² = z T + 1` with the endomorphisms of `n` upward points in the skein category.  Read backwards,
with the generators rescaled to `g = s T`, it is the standard isomorphism
`MixedLemmas.Homfly.IsStandardIso` onto the Hecke algebra with `g² = (s² - 1) g + s²`, and the only
one. The value `FurtherTheory.HomflySkein.circleAt` of a circle is a quantum integer.

## Main results

* `Published3.Links.Homfly.circleAt_eq_qInt`
* `Published3.Links.Homfly.isStandardIso_iff`
* `Published3.Links.Homfly.existsUnique_isStandardIso`
-/

noncomputable section

open FurtherTheory.HomflySkein MixedLemmas.Homfly
open ComparisonTheorems.TangleSkein (fieldEquiv fieldEquiv_ofBraid isStandardIso_standardIso)

namespace Published3.Links.Homfly

/-- **The value of a circle**: the Laurent polynomial `circleAt M` is the quantum integer
`[M]` at the unit `T ^ (2 M)`. -/
theorem circleAt_eq_qInt {k : Type*} [Field k] (M : ℕ) :
    (circleAt M : LaurentPolynomial k) =
      QuantumGroup.qInt (LaurentPolynomial.isUnit_T (2 * M : ℤ)).unit M := by
  let f : Multiplicative ℤ →* LaurentPolynomial k :=
    { toFun := fun m => LaurentPolynomial.T m.toAdd
      map_one' := LaurentPolynomial.T_zero
      map_mul' := fun _ _ => LaurentPolynomial.T_add _ _ }
  have hf : (LaurentPolynomial.isUnit_T (R := k) (2 * M : ℤ)).unit =
      f.toHomUnits (.ofAdd (2 * M : ℤ)) := Units.ext rfl
  rcases M.eq_zero_or_pos with rfl | hM
  · simp [circleAt, QuantumGroup.qInt]
  rw [circleAt, QuantumGroup.qInt, Int.sign_natCast_of_ne_zero hM.ne', Int.natAbs_natCast, hf,
    Int.cast_one, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_comm]
  rfl

/-- **There is exactly one standard isomorphism** from the skein algebra of tangles to the Hecke
algebra for the square root `s` of `q`, over every commutative ring in which `z = s - s⁻¹` is
invertible. -/
theorem existsUnique_isStandardIso {R : Type*} [CommRing R] (x v s : Rˣ) {z q : R} (n : ℕ)
    (hz : z = (s : R) - (↑s⁻¹ : R)) (hz0 : IsUnit z) (hq : q = (s : R) ^ 2) :
    ∃! φ : TangleAlgebra R x v z n ≃ₐ[R] HeckeAlgebraB R (q - 1) q n, IsStandardIso (s : R) φ := by
  have key : ∀ φ : TangleAlgebra R x v z n ≃ₐ[R] HeckeAlgebraB R (q - 1) q n,
      IsStandardIso (s : R) φ → ∀ i, φ.symm (HeckeAlgebraB.T (q - 1) q i) =
        ((s : R) * ↑x⁻¹) • TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ i) := by
    rintro φ ⟨u, hu, -, -, h⟩ i
    obtain rfl : u = s := Units.ext hu
    rw [AlgEquiv.symm_apply_eq, map_smul, h, smul_smul, mul_assoc, Units.inv_mul_cancel_left,
      Units.mul_inv, one_smul]
  subst hz hq
  have h₀ := isStandardIso_standardIso x v s hz0 n
  exact ⟨_, h₀, fun φ hφ => AlgEquiv.symm_bijective.injective (AlgEquiv.coe_toAlgHom_injective
    (HeckeAlgebraB.algHom_ext _ _ fun i => (key φ hφ i).trans (key _ h₀ i).symm))⟩

variable {k : Type} [Field k] (x V s : kˣ) {z : k} (n : ℕ)

/-- **The Hecke algebra in the skein category**: the standard isomorphism sends tangles to
the skein category, then follows the inverse of `heckeEquiv` and rescales the generators by `s`. -/
theorem isStandardIso_iff (hz : z = (s : k) - (↑s⁻¹ : k)) (hz0 : z ≠ 0)
    (φ : TangleAlgebra k x V z n ≃ₐ[k] HeckeAlgebraB k ((s : k) ^ 2 - 1) ((s : k) ^ 2) n) :
    IsStandardIso (s : k) φ ↔
      φ = (fieldEquiv x V hz0 n).trans
        (((heckeEquiv x V s hz hz0 (mul_div_cancel₀ _ hz0) n).symm.trans
          (HeckeAlgebraB.rescale n s z 1)).trans
            (HeckeAlgebraB.congrParam n (by rw [hz, mul_sub, Units.mul_inv, pow_two])
              (mul_one _))) := by
  let e : HeckeAlgebraB k z 1 n ≃ₐ[k] Published2.MortonTraczyk.TangleAlgebra k x V z n :=
    heckeEquiv x V s hz hz0 (mul_div_cancel₀ _ hz0) n
  let f : HeckeAlgebraB k z 1 n ≃ₐ[k] TangleAlgebra k x V z n := e.trans (fieldEquiv x V hz0 n).symm
  set ψ : TangleAlgebra k x V z n ≃ₐ[k] HeckeAlgebraB k ((s : k) ^ 2 - 1) ((s : k) ^ 2) n :=
    (fieldEquiv x V hz0 n).trans
      (((heckeEquiv x V s hz hz0 (mul_div_cancel₀ _ hz0) n).symm.trans
        (HeckeAlgebraB.rescale n s z 1)).trans (HeckeAlgebraB.congrParam n _ (mul_one _)))
  have hf : ∀ i : Fin (n - 1), f (HeckeAlgebraB.T z 1 i) =
      (↑x⁻¹ : k) • TangleAlgebra.ofBraid x V z (Braid.BraidGroup.σ i) := fun i => by
    have he : e (HeckeAlgebraB.T z 1 i) =
        (↑x⁻¹ : k) • Published2.MortonTraczyk.TangleAlgebra.ofBraid x V z (Braid.BraidGroup.σ i) :=
      heckeEquiv_T x V s hz hz0 _ n i
    change (fieldEquiv x V hz0 n).symm (e _) = _
    rw [he, AlgEquiv.symm_apply_eq, map_smul, fieldEquiv_ofBraid]
  have hT : ∀ i : Fin (n - 1), ψ (TangleAlgebra.ofBraid x V z (Braid.BraidGroup.σ i)) =
      ((x : k) * ↑s⁻¹) • HeckeAlgebraB.T ((s : k) ^ 2 - 1) ((s : k) ^ 2) i := fun i => by
    have h : TangleAlgebra.ofBraid x V z (Braid.BraidGroup.σ i) =
        f ((x : k) • HeckeAlgebraB.T z 1 i) := by
      rw [map_smul, hf, smul_smul, Units.mul_inv, one_smul]
    rw [h]
    change HeckeAlgebraB.congrParam n _ _ (HeckeAlgebraB.rescaleHom n s z 1 (f.symm (f _))) = _
    rw [f.symm_apply_apply, map_smul, HeckeAlgebraB.rescaleHom_T, smul_smul, map_smul,
      HeckeAlgebraB.congrParam_apply_T]
  constructor
  · rintro ⟨u, hu, -, -, h⟩
    obtain rfl : u = s := Units.ext hu
    have h' : φ.toAlgHom.comp f.toAlgHom = ψ.toAlgHom.comp f.toAlgHom :=
      HeckeAlgebraB.algHom_ext _ _ fun i => by
        change φ (f _) = ψ (f _)
        rw [hf, map_smul, map_smul, h, hT]
    refine AlgEquiv.ext fun a => ?_
    obtain ⟨y, rfl⟩ := f.surjective a
    exact DFunLike.congr_fun h' y
  · rintro rfl
    exact ⟨s, rfl, hz, rfl, hT⟩

end Published3.Links.Homfly
