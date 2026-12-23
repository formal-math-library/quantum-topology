import Canon.Lemmas.LMO.UnknotUnit
import Canon.Lemmas.FurtherNotions.GraphCoproduct.Iota
import Canon.Lemmas.FurtherNotions.GraphCoproduct.ModifiedIntegral

/-!
# The elements `Ω_n` are group-like

Splitting the chords of a diagram sends the modified integral of a framed link to its tensor square,
and the maps `ι_n` respect the coproducts. So the classes `[ι_n(Ž(L))]` are group-like, and with
them the elements `Ω_n(L)`: this is Proposition 4.1 of Le, Murakami and Ohtsuki.

## Main results

* `FurtherNotions.GraphCoproduct.truncatedCoproduct_iotaClass`: the classes of group-like series.
* `FurtherNotions.GraphCoproduct.truncatedCoproduct_omega`: the elements `Ω_n(L)`.
-/

open scoped Manifold TensorProduct
open Jacobi ChordDiagram.Space.Completed

noncomputable section

namespace FurtherNotions.GraphCoproduct

/-- **The class of a group-like series** of chord diagrams is group-like. -/
theorem truncatedCoproduct_iotaClass {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    {z : ChordDiagram.Space.Completed R k} (hz : IsComulSquare z) (n₁ n₂ : ℕ) :
    truncatedCoproduct R n₁ n₂ (LMO.omega.iotaClass R (n₁ + n₂) z) =
      LMO.omega.iotaClass R n₁ z ⊗ₜ LMO.omega.iotaClass R n₂ z := by
  have h0 : ∀ n d, d ∉ Finset.range (n * (k + 1) + 1) →
      Space.Truncated.mk R n (LMO.iota R n k (z d)) = 0 := fun n d hd => by
    refine Space.Truncated.mk_eq_zero_of_mem R ?_ (LMO.iota_mem_trivalentPart R _ n k (z d).2)
    rw [Finset.mem_range, mul_add_one] at hd
    rw [mul_assoc]
    omega
  simp only [LMO.omega.iotaClass, map_sum]
  rw [TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum]
  refine Eq.trans ?_ (Finset.sum_product' _ _ _)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
    (t := Finset.range ((n₁ + n₂) * (k + 1) + 1)) fun p hp => ?_]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [truncatedCoproduct_iota, hz, map_sum]
    refine (Finset.sum_subset (fun p hp => ?_) fun p hp hp' => ?_).symm
    · exact Finset.HasAntidiagonal.mem_antidiagonal.2 (Finset.mem_filter.1 hp).2
    by_cases h1 : p.1 ∈ Finset.range (n₁ * (k + 1) + 1)
    · have h2 : p.2 ∉ Finset.range (n₂ * (k + 1) + 1) := fun h2 => hp' (Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨h1, h2⟩, Finset.HasAntidiagonal.mem_antidiagonal.1 hp⟩)
      exact (congrArg (_ ⊗ₜ[R] ·) (h0 n₂ _ h2)).trans (TensorProduct.tmul_zero _ _)
    · exact (congrArg (· ⊗ₜ[R] _) (h0 n₁ _ h1)).trans (TensorProduct.zero_tmul _ _)
  · simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    rw [add_mul]
    omega

/-- **Proposition 4.1 of Le, Murakami and Ohtsuki.** The elements `Ω_n(L)` are group-like. -/
theorem truncatedCoproduct_omega {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (n₁ n₂ : ℕ) :
    truncatedCoproduct ℂ n₁ n₂ (LMO.omega (n₁ + n₂) L) = LMO.omega n₁ L ⊗ₜ LMO.omega n₂ L := by
  have h {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :=
    truncatedCoproduct_iotaClass (isComulSquare_modifiedIntegral L) n₁ n₂
  have hinv : ∀ ε : ℤ, ε ≠ 0 → truncatedCoproduct ℂ n₁ n₂ (Ring.inverse
      (LMO.omega.iotaClass ℂ (n₁ + n₂) (LMO.modifiedIntegral (LMO.omega.unknot ε)))) =
        Ring.inverse (LMO.omega.iotaClass ℂ n₁ (LMO.modifiedIntegral (LMO.omega.unknot ε))) ⊗ₜ
          Ring.inverse (LMO.omega.iotaClass ℂ n₂ (LMO.modifiedIntegral (LMO.omega.unknot ε))) := by
    intro ε hε
    have hu := LMO.isUnit_iotaClass_unknot (n₁ + n₂) hε
    refine (hu.map (truncatedCoproduct ℂ n₁ n₂)).mul_left_cancel ?_
    rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one, h, Algebra.TensorProduct.tmul_mul_tmul,
      Ring.mul_inverse_cancel _ (LMO.isUnit_iotaClass_unknot n₁ hε),
      Ring.mul_inverse_cancel _ (LMO.isUnit_iotaClass_unknot n₂ hε)]
    rfl
  simp only [LMO.omega, map_mul, map_pow, hinv 1 one_ne_zero, hinv (-1) (by decide), h,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]

end FurtherNotions.GraphCoproduct

end
