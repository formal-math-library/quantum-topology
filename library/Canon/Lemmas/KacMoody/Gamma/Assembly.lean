/-
The homomorphism from the integral idempotented quantum group to the split Grothendieck
category of the 2-category `U`: assembly.
-/
import Canon.KacMoody.DividedPower
import Canon.QuantumGroup.Idempotented
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Canon.Lemmas.QuantumGroup.IdempotentedLift
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The homomorphism `γ` from `AU̇` to `K₀(U̇)`: assembly

Khovanov and Lauda's homomorphism `γ` sends the product of divided powers `E_w 1_λ` of the
integral form `AU̇` of the idempotented quantum group to the class `[E_w 1_λ]` of the
divided-power 1-morphism of their 2-category `U`.  This file builds it from two properties of
the split Grothendieck category of the shifted 1-morphisms of `U`:

* its morphism groups are free over `ℤ[T, T⁻¹]` (a consequence of the Krull–Schmidt property
  of the 1-morphisms of `U`, see `Canon/Lemmas/KacMoody/GrothendieckFree.lean`);
* the classes of the divided-power 1-morphisms satisfy the quantum Serre relations.

The other relations of `AU̇` between these classes (`[E_i F_i 1_λ] - [F_i E_i 1_λ] =
[⟨h_i, λ⟩]_i [1_λ]`, `[E_i F_j 1_λ] = [F_j E_i 1_λ]`, `[E_i]^n = [n]_i! [E_i^(n)]`,
multiplicativity) are those of `Canon/Lemmas/KacMoody/DividedPowerClasses.lean`, and the maps
are those of `QuantumGroup.AUdot.exists_linearMap_of_divClass`.

* `KacMoody.U.exists_linearMap_AUdot_of_free_of_serre`: the maps `γ`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody

namespace U

variable {I : Type u} {X : Type v} [AddCommGroup X] (C : QuantumGroup.CartanDatum I)
  (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- **The homomorphism `γ` from `AU̇` to the split Grothendieck category of `U`**, given that
the morphism groups of the split Grothendieck category of the shifted 1-morphisms of `U`
between the weights are free over `ℤ[T, T⁻¹]` and that the classes of the divided-power
1-morphisms satisfy the quantum Serre relations
`∑_l (-1)^l [E_i^(n-l) E_j E_i^(l) 1_λ] = 0`, `n = 1 - a i j`, and the same for the `F`s.
There are `ℤ[T, T⁻¹]`-linear maps `γ` from the weight spaces `1_μ (AU̇) 1_λ` of the integral
form of the idempotented quantum group to the morphisms from `λ` to `μ` that send `1_λ` to the
identity, products to composites and the product of divided powers `E_w 1_λ` to the class
`[E_w 1_λ]`. -/
theorem exists_linearMap_AUdot_of_free_of_serre
    (hfree : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ lam mu : X, Module.Free (LaurentPolynomial ℤ)
        ((SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c lam)) :
          SplitGrothendieck (Shifted (U k α h Q c))) ⟶
            SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c mu))))
    (hSerre : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ (e : ℤˣ) (i j : I), i ≠ j → ∀ (lam mu : X)
        (hw : ∀ l : Fin (C.serreExp i j + 1), lam + QuantumGroup.Udot.wtDiv α
          [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] = mu),
        ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) •
          U.divClass k α h Q c C hα hQ0 hQ
            [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] lam mu (hw l) = 0) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ γ : ∀ lam mu : X, QuantumGroup.AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
        ((SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c lam)) :
          SplitGrothendieck (Shifted (U k α h Q c))) ⟶
            SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c mu))),
      (∀ lam : X, γ lam lam (QuantumGroup.AUdot.one C α h lam) = 𝟙 _) ∧
      (∀ (lam mu nu : X) (x : QuantumGroup.AUdot.Hom C α h mu nu)
          (y : QuantumGroup.AUdot.Hom C α h lam mu),
        γ lam nu (QuantumGroup.AUdot.comp C α h lam mu nu x y) =
          γ lam mu y ≫ γ mu nu x) ∧
      ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu),
        γ lam mu (QuantumGroup.AUdot.divWord C α h w lam mu hw) =
          U.divClass k α h Q c C hα hQ0 hQ w lam mu hw := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  refine QuantumGroup.AUdot.exists_linearMap_of_divClass C α h hα
    (fun lam => (SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c lam)) :
      SplitGrothendieck (Shifted (U k α h Q c))))
    (fun lam mu p x hpx => ?_) (U.divClass k α h Q c C hα hQ0 hQ)
    (fun lam hw => divClass_nil k α h Q c C hα hQ0 hQ lam hw)
    (fun u v lam mu nu hv hu huv => divClass_append k α h Q c C hα hQ0 hQ u v lam mu nu hv hu huv)
    (fun e i a lam mu hw hw' => (divClass_replicate k α h Q c C hα hQ0 hQ e i a lam mu hw' hw).symm)
    (fun i lam hw hw' => ?_)
    (fun i j hij lam mu hw hw' =>
      divClass_E_F_eq_F_E_of_ne k α h Q c C hα hQ0 hQ i j hij lam mu hw hw')
    hSerre
  · have := hfree lam mu
    exact smul_eq_zero.mp hpx
  · have h0 : lam + QuantumGroup.Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam := by
      simp [QuantumGroup.Udot.wtDiv]
    rw [divClass_E_F_sub_F_E k α h Q c C hα hQ0 hQ i lam hw hw' h0,
      divClass_nil k α h Q c C hα hQ0 hQ lam h0]

end U

end KacMoody
