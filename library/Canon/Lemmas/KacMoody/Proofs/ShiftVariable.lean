/-
The variable of Rouquier's graded Grothendieck rings.
-/
import Canon.KacMoody.HalfDecategorification.Proofs
import Canon.Lemmas.QuantumGroup.IdempotentedBarIntegral
import Canon.Lemmas.QuantumGroup.IntegrableForm

/-!
# The variable of the graded Grothendieck rings

Rouquier's variable `v` acts on the classes of graded objects by `v [M] = [T⁻¹ M]`, where `T` is the
grading shift.  The variable that acts by `T` itself is the inverse of `v`.  The bar involution of
the quantum group inverts the variable and fixes the divided powers.  So the divided powers go to
the classes of the divided powers by maps that are linear for either action.

## Main results

* `KacMoody.exists_ringHom_gradedDivClass_inv`: the ring morphism from the integral form of
  `U_v^+(g)` that is linear for `v [M] = [T⁻¹ M]`.
* `KacMoody.exists_functor_gradedDivClass_inv`: the functor from the integral form of `U_v(g)` that
  is linear for `v [M] = [T⁻¹ M]`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory QuantumGroup LaurentPolynomial

namespace KacMoody

/-- **Decategorification of `B` for the variable `v [M] = [T⁻¹ M]`.**  Let the variable act on the
classes by the inverse of the grading shift.  Then a ring morphism from the integral form of
`U_v^+(g)` to `B_{•i}^{≤1}` is linear over the Laurent polynomials and sends the divided powers to
the classes of the divided powers. -/
theorem exists_ringHom_gradedDivClass_inv {I : Type u} {X : Type v} [AddCommGroup X]
    (a : Matrix I I ℤ) (α : I → X) (h : I → X →+ ℤ) (hα : ∀ s t, h s (α t) = a s t)
    (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (hQa : IsQMatrix a Q)
    (C : CartanDatum I) (hC : ∀ s t, h s (α t) = C.cartan s t)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) :
    ∃ γ : LusztigAlgebraB.integralForm C →+* B.gradedK0 k Q C hQ,
      (∀ x y : LusztigAlgebraB.integralForm C, (y : LusztigAlgebraB C) =
          (RatFunc.X : RatFunc ℚ) • (x : LusztigAlgebraB C) →
        γ y = (T (-1) : LaurentPolynomial ℤ) • γ x) ∧
      ∀ (s : I) (r : ℕ) (x : LusztigAlgebraB.integralForm C),
        (x : LusztigAlgebraB C) = QuantumGroup.dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ)
          RatFunc.X_ne_zero ^ C.d s) (LusztigAlgebraB.theta C s) r →
        γ x = B.gradedDivClass k Q C hQ s r := by
  obtain ⟨⟨γ, h1, h2⟩, -⟩ := (exists_ringHom_divClass_proved a α h hα k Q hQa).2.2 C hC hQ
  let ψ : LusztigAlgebraB.integralForm C →+* LusztigAlgebraB.integralForm C :=
    (LusztigAlgebraB.bar C).restrict _ _ fun x hx => LusztigAlgebraB.bar_mem_integralForm C _
      (fun _ => ratFuncBar_mem_laurentSubalgebra_int) hx
  refine ⟨γ.comp ψ, fun x y hxy => ?_, fun s r x hx => ?_⟩
  · have h : (ψ x : LusztigAlgebraB C) = (RatFunc.X : RatFunc ℚ) • (ψ y : LusztigAlgebraB C) := by
      change LusztigAlgebraB.bar C x = (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.bar C y
      rw [hxy, LusztigAlgebraB.bar_smul, ratFuncBar_X, smul_smul,
        mul_inv_cancel₀ RatFunc.X_ne_zero, one_smul]
    change γ (ψ y) = _ • γ (ψ x)
    rw [h1 _ _ h, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  · refine (congrArg γ (Subtype.ext ?_)).trans (h2 s r x hx)
    change LusztigAlgebraB.bar C x = x
    rw [hx, LusztigAlgebraB.bar_dividedPower_theta]

/-- **Decategorification of `A` for the variable `v [M] = [T⁻¹ M]`.**  Let the variable act on the
classes by the inverse of the grading shift.  Then a functor from the integral form of `U_v(g)` to
`A_{•≤1}^i` is linear over the Laurent polynomials and sends the divided powers to the classes of
the divided powers. -/
theorem exists_functor_gradedDivClass_inv {I : Type u} {X : Type v} [AddCommGroup X]
    (a : Matrix I I ℤ) (α : I → X) (h : I → X →+ ℤ) (hα : ∀ s t, h s (α t) = a s t)
    (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (hQa : IsQMatrix a Q)
    (C : CartanDatum I) (hC : ∀ s t, h s (α t) = C.cartan s t)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) :
    letI := A.grading k α h Q C hC hQa.diag hQ
    ∃ γ : ∀ lam mu : X, AUdot.Hom C α h lam mu →+
        ((SplitGrothendieck.mk (Shifted.mk (A.obj k α h Q lam)) :
          SplitGrothendieck (Shifted (A k α h Q))) ⟶
            SplitGrothendieck.mk (Shifted.mk (A.obj k α h Q mu))),
      (∀ (lam mu : X) (c : LaurentPolynomial ℤ) (x : AUdot.Hom C α h lam mu),
        γ lam mu (c • x) = invert c • γ lam mu x) ∧
      (∀ lam : X, γ lam lam (AUdot.one C α h lam) = 𝟙 _) ∧
      (∀ (lam mu nu : X) (x : AUdot.Hom C α h mu nu) (y : AUdot.Hom C α h lam mu),
        γ lam nu (AUdot.comp C α h lam mu nu x y) = γ lam mu y ≫ γ mu nu x) ∧
      ∀ (ε : ℤˣ) (s : I) (r : ℕ) (lam mu : X) (hw : lam + Udot.wtDiv α [(ε, s, r)] = mu),
        γ lam mu (AUdot.divWord C α h [(ε, s, r)] lam mu hw) =
          A.gradedDivClass k α h Q C hC hQa.diag hQ [(ε, s, r)] lam mu hw := by
  obtain ⟨-, δ, h3, h4, h5⟩ := (exists_ringHom_divClass_proved a α h hα k Q hQa).2.2 C hC hQ
  let ψ (lam mu : X) (x : AUdot.Hom C α h lam mu) : AUdot.Hom C α h lam mu :=
    ⟨Udot.bar C α h lam mu x.1, AUdot.bar_val_mem C α h lam mu x⟩
  refine ⟨fun lam mu => (δ lam mu).toAddMonoidHom.comp (AddMonoidHom.mk' (ψ lam mu) fun x y =>
    Subtype.ext (map_add _ x.1 y.1)), fun lam mu c x => ?_, fun lam => ?_,
    fun lam mu nu x y => ?_, fun ε s r lam mu hw => ?_⟩
  · exact (congrArg (δ lam mu) (Subtype.ext (AUdot.bar_val_smul C α h lam mu c x))).trans
      (map_smul (δ lam mu) (invert c) (ψ lam mu x))
  · exact (congrArg (δ lam lam) (Subtype.ext (AUdot.bar_val_one C α h lam))).trans (h3 lam)
  · exact (congrArg (δ lam nu) (Subtype.ext (AUdot.bar_val_comp C α h lam mu nu x y))).trans
      (h4 lam mu nu (ψ mu nu x) (ψ lam mu y))
  · exact (congrArg (δ lam mu) (Subtype.ext (AUdot.bar_val_divWord C α h _ lam mu hw))).trans
      (h5 ε s r lam mu hw)

end KacMoody
