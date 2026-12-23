/-
The homomorphism from the integral idempotented quantum group intertwines bar and reflection.
-/
import Canon.Lemmas.KacMoody.Canonical.ReflectionClasses
import Canon.Lemmas.QuantumGroup.IdempotentedBarIntegral
import Canon.Lemmas.QuantumGroup.IdempotentedLift

/-!
# Bar and reflection

A linear map from the integral form that sends products of divided powers to the classes of the
divided-power 1-morphisms carries the bar involution to the reflection of classes.

## Main statements

* `KacMoody.U.k0Reflect_gamma`: the compatibility.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory QuantumGroup

namespace KacMoody.U

/-- An additive map that turns `T ^ n` into `T ^ (-n)` is semilinear along `T ↦ T⁻¹`. -/
theorem map_smul_invert {M : Type*} [AddCommGroup M] [Module (LaurentPolynomial ℤ) M] (f : M →+ M)
    (hf : ∀ (n : ℤ) (x : M), f ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x) =
      (LaurentPolynomial.T (-n) : LaurentPolynomial ℤ) • f x)
    (p : LaurentPolynomial ℤ) (x : M) :
    f (p • x) = LaurentPolynomial.invert p • f x := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
  | C_mul_T n a =>
    rw [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, mul_smul, mul_smul,
      eq_intCast LaurentPolynomial.C, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul,
      hf]

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] (C : CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The reflection of classes is semilinear along `T ↦ T⁻¹`. -/
theorem k0Reflect_smul (lam mu : X) (p : LaurentPolynomial ℤ) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ x : (SplitGrothendieck.mk (Shifted.mk (obj k α h Q c lam)) :
        SplitGrothendieck (Shifted (U k α h Q c))) ⟶
        SplitGrothendieck.mk (Shifted.mk (obj k α h Q c mu)),
      k0Reflect C hα hQ0 hQ lam mu (p • x) =
        (LaurentPolynomial.invert p : LaurentPolynomial ℤ) • k0Reflect C hα hQ0 hQ lam mu x := by
  let := grading k α h Q c C hα hQ0 hQ
  intro x
  exact map_smul_invert _ (fun n => k0Reflect_T_smul C hα hQ0 hQ lam mu n) p x

/-- A linear map that sends products of divided powers to their classes carries the bar
involution to the reflection. -/
theorem k0Reflect_gamma (lam mu : X) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ (γ : AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
      ((SplitGrothendieck.mk (Shifted.mk (obj k α h Q c lam)) :
        SplitGrothendieck (Shifted (U k α h Q c))) ⟶
          SplitGrothendieck.mk (Shifted.mk (obj k α h Q c mu)))),
      (∀ (w : List (ℤˣ × I × ℕ)) (hw : lam + Udot.wtDiv α w = mu),
        γ (AUdot.divWord C α h w lam mu hw) = divClass k α h Q c C hα hQ0 hQ w lam mu hw) →
      ∀ x : AUdot.Hom C α h lam mu,
        k0Reflect C hα hQ0 hQ lam mu (γ x) =
          γ ⟨Udot.bar C α h lam mu x.1, AUdot.bar_val_mem C α h lam mu x⟩ := by
  let := grading k α h Q c C hα hQ0 hQ
  intro γ hγ x
  induction x using AUdot.induction_on with
  | divWord w hw =>
    rw [hγ, k0Reflect_divClass, ← hγ]
    exact congrArg γ (Subtype.ext (AUdot.bar_val_divWord C α h w lam mu hw).symm)
  | zero =>
    rw [map_zero, map_zero]
    exact ((congrArg γ (Subtype.ext (map_zero (Udot.bar C α h lam mu)))).trans (map_zero γ)).symm
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    exact (map_add γ _ _).symm.trans
      (congrArg γ (Subtype.ext (map_add (Udot.bar C α h lam mu) x.1 y.1).symm))
  | smul p x hx =>
    rw [map_smul, k0Reflect_smul, hx]
    exact (map_smul γ _ _).symm.trans
      (congrArg γ (Subtype.ext (AUdot.bar_val_smul C α h lam mu p x).symm))

end KacMoody.U
