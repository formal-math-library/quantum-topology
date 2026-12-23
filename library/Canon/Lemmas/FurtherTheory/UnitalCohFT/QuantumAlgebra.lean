/-
The Frobenius algebra of the three-point numbers of a cohomological field theory.
-/
import Canon.Lemmas.FurtherTheory.UnitalCohFT.FrobeniusAlgebra

/-!
# The quantum product by its three-point numbers

The quantum product of a cohomological field theory with flat unit is the only product with
`Ω_{0,3}(u, w, x) = η(u · w, x)`.  With it, with the flat unit and with the pairing `η` the vectors
are a commutative Frobenius algebra.

## Main results

* `UnitalCohFT.exists_frobeniusAlgebra`: both facts.
-/

open FurtherTheory.CohFT StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace UnitalCohFT

/-- **The quantum product** `UnitalCohFT.mul` is the only product for which `η(u · w, x)` is the
three-point number `Ω_{0,3}(u, w, x)`.  With it the vectors are a commutative Frobenius algebra: an
associative and commutative algebra with the flat unit of the theory, for which the non-degenerate
pairing `η` is invariant. -/
theorem exists_frobeniusAlgebra {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) :
    (∀ m : V → V → V, m = F.mul ↔
      ∀ u w x, F.omega 0 3 ![u, w, x] = F.pairing (m u w) x • 1) ∧
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (e : A ≃ₗ[ℂ] V), e 1 = F.unit ∧
      (∀ a b, e (a * b) = F.mul (e a) (e b)) ∧
      ∀ a b c, F.pairing (e (a * b)) (e c) = F.pairing (e a) (e (b * c)) := by
  have hM := F.isDeligneMumford
  refine ⟨fun m => ⟨fun h => h ▸ omega_three_eq hM F, fun h => funext₂ fun u w => ?_⟩, ?_⟩
  · have := (intersectionFacts_of_isDeligneMumford hM).pathConnectedSpace_zero_three.nonempty
    refine (F.pairing.toDual F.pairing_nondegenerate).injective (LinearMap.ext fun x => ?_)
    exact smul_one_injective ((h u w x).symm.trans (omega_three_eq hM F u w x))
  · have h1 := mul_assoc hM F
    have h2 := mul_comm' hM F
    have h3 := mul_unit hM F
    have h4 := add_mul' F
    have h5 (c : ℂ) (u v : V) : F.mul (c • u) v = c • F.mul u v := by
      rw [← mulRight_apply, map_smul, mulRight_apply]
    have h6 := zero_mul' F
    have h7 := pairing_mul_left hM F
    generalize F.mul = m at h1 h2 h3 h4 h5 h6 h7 ⊢
    generalize F.unit = e at h3 ⊢
    let R : CommRing V :=
      { ‹AddCommGroup V› with
        mul := m
        one := e
        mul_assoc := h1
        mul_comm := h2
        one_mul := fun u => (h2 _ _).trans (h3 u)
        mul_one := h3
        right_distrib := h4
        left_distrib := fun u v w => by
          show m u (v + w) = m u v + m u w
          rw [h2, h4, h2 v, h2 w]
        zero_mul := h6
        mul_zero := fun u => (h2 _ _).trans (h6 u) }
    let S : Algebra ℂ V := Algebra.ofModule h5 fun c u v => by
      show m u (c • v) = c • m u v
      rw [h2, h5, h2 v]
    exact ⟨V, R, S, LinearEquiv.refl ℂ V, rfl, fun _ _ => rfl, h7⟩

end UnitalCohFT

end
