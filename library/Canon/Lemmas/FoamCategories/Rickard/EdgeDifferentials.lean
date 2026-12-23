/-
The differentials of the Rickard complexes next to degree zero.
-/
import Canon.FoamCategories.RickardComplex

/-!
# The differentials next to degree zero

The differential out of degree `0` of `T_i 1_λ` is the cup between the first two terms, and the
differential into degree `0` of `T_i⁻¹ 1_λ` is the cap between the last two.

* `FoamCat.rickardComplex_d_zero`, `FoamCat.rickardComplexInv_d_neg_one`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory KacMoody

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X]
  (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (i : I) (lam : X)

/-- The differential out of degree `0` of `T_i 1_λ` is the first cup. -/
theorem rickardComplex_d_zero :
    (rickardComplex k α h Q c C hα hQ0 hQ i lam).X 0 = blocksObj k α h Q c C hα hQ0 hQ
        (rickardSign (h i lam)) i lam ((h i lam).natAbs + 0) 0 (rickardSign_mul _ 0)
        (-((C.d i : ℤ) * (0 : ℕ))) ∧
      (rickardComplex k α h Q c C hα hQ0 hQ i lam).X 1 = blocksObj k α h Q c C hα hQ0 hQ
        (rickardSign (h i lam)) i lam ((h i lam).natAbs + 0 + 1) (0 + 1)
        (succ_sub_succ h (rickardSign_mul _ 0)) (-((C.d i : ℤ) * ((0 : ℕ) + 1 : ℕ))) ∧
      HEq ((rickardComplex k α h Q c C hα hQ0 hQ i lam).d 0 1)
        (cupHom k α h Q c C hα hQ0 hQ (rickardSign_mul (h i lam) 0)
          (-((C.d i : ℤ) * (0 : ℕ))) (-((C.d i : ℤ) * ((0 : ℕ) + 1 : ℕ)))
          (by push_cast; ring)) := by
  refine ⟨rfl, rfl, heq_of_eq ?_⟩
  exact CochainComplex.of_d (rickardTerm k α h Q c C hα hQ0 hQ i lam) _ 0

/-- The differential into degree `0` of `T_i⁻¹ 1_λ` is the last cap. -/
theorem rickardComplexInv_d_neg_one :
    (rickardComplexInv k α h Q c C hα hQ0 hQ i lam).X (-1) = blocksObj k α h Q c C hα hQ0 hQ
        (rickardInvSign (h i lam)) i lam (0 + 1) ((h i lam).natAbs + 0 + 1)
        (succ_sub_succ h (rickardInvSign_mul _ 0)) ((C.d i : ℤ) * ((0 : ℕ) + 1 : ℕ)) ∧
      (rickardComplexInv k α h Q c C hα hQ0 hQ i lam).X 0 = blocksObj k α h Q c C hα hQ0 hQ
        (rickardInvSign (h i lam)) i lam 0 ((h i lam).natAbs + 0) (rickardInvSign_mul _ 0) 0 ∧
      HEq ((rickardComplexInv k α h Q c C hα hQ0 hQ i lam).d (-1) 0)
        (capHom k α h Q c C hα hQ0 hQ (rickardInvSign_mul (h i lam) 0)
          ((C.d i : ℤ) * ((0 : ℕ) + 1 : ℕ)) 0 (by simp)) := by
  refine ⟨rfl, rfl, heq_of_eq ?_⟩
  exact CochainComplex.of_d (rickardInvTerm k α h Q c C hα hQ0 hQ i lam) _ (-1)

end FoamCat

end
