/-
Lusztig's canonical basis consists of the classes of simple perverse sheaves.
-/
import Canon.FurtherNotions.GeometricCanonicalBasis.Proofs

/-!
# Lusztig's canonical basis and simple perverse sheaves

For the Cartan datum of a finite graph without loops, the canonical basis of the algebra `f` is the
set of the classes of the simple perverse sheaves on the spaces of representations of the graph.

## Main results

* `ComparisonTheorems.GeometricCanonicalBasis.exists_mem_canonicalBasis_iff`.
-/

universe u

open QuantumGroup LaurentPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

open Classical in
/-- **Lusztig's canonical basis consists of the classes of simple perverse sheaves.**  Lusztig's
induction makes the Grothendieck group of his complexes on the spaces of representations of an
oriented graph a ring `K`.  An isomorphism of the integral form of `f` with `K` sends each divided
power `θ_i^(n)` to the class of the constant sheaf on a point, and the elements of the canonical
basis to the classes of the simple perverse sheaves. -/
theorem exists_mem_canonicalBasis_iff {I Ω : Type u} [Finite I] [Finite Ω] (out inn : Ω → I)
    (hloop : ∀ h, out h ≠ inn h) (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) :
    ∃ (K : AlgCat.{u + 2} ℤ[T;T⁻¹]) (e : LusztigModule out inn k ℓ ≃ₗ[ℤ[T;T⁻¹]] K)
      (Φ : LusztigAlgebraB.integralForm (graphCartanDatum out inn hloop) ≃+* K),
      (∀ (t w : I → ℕ) (A : AdicComplex ℓ (repSpace out inn k t))
        (B : AdicComplex ℓ (repSpace out inn k w)) (hA : lusztigCategory out inn k ℓ t A)
        (hB : lusztigCategory out inn k ℓ w B), ∀ C, A.IsInduced B C →
          ∃ hC : lusztigCategory out inn k ℓ (t + w) C,
            e (LusztigModule.of A hA) * e (LusztigModule.of B hB) = e (LusztigModule.of C hC)) ∧
      (∀ (i : I) (n : ℕ) (x : LusztigAlgebraB.integralForm (graphCartanDatum out inn hloop)),
        x.1 = dividedPowerB (.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (LusztigAlgebraB.theta _ i) n →
            ∃ h, Φ x = e (LusztigModule.of
              (AdicComplex.constant ℓ (repSpace out inn k (Pi.single i n))) h)) ∧
      ∀ x : LusztigAlgebraB.integralForm (graphCartanDatum out inn hloop),
        x.1 ∈ LusztigAlgebraB.canonicalBasis (graphCartanDatum out inn hloop) ↔
          ∃ (d : I → ℕ) (P : AdicComplex ℓ (repSpace out inn k d))
            (hP : lusztigCategory out inn k ℓ d P),
            lusztigSheaves out inn k ℓ d P ∧ Φ x = e (LusztigModule.of P hP) := by
  obtain ⟨K, e, hmul, ⟨Φ, hΦ, -⟩, hB⟩ :=
    geometricBasis_eq_canonicalBasis_proved.{u, 0} out inn hloop k ℓ hℓ
  refine ⟨K, e, Φ, fun t w A B hA hB' => (hmul t w A B hA hB').2, hΦ.2, fun x => ?_⟩
  rw [← (hB Φ hΦ).1, Subtype.val_injective.mem_set_image]
  rfl

end ComparisonTheorems.GeometricCanonicalBasis
