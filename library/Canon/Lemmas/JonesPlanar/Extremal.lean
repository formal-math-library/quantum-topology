/-
Extremality of a subfactor from the values of its Jones projection in a planar algebra.
-/
import Canon.Lemmas.Subfactor.TowerMatching
import Canon.Lemmas.PlanarAlgebra.PresentationBasics
import Canon.PlanarAlgebra.Operations

/-!
# A subfactor identified with a planar algebra is extremal

Let the relative commutant `(T 0)' ∩ T 2` of a Jones tower be identified with the level `2` of a
planar algebra so that the first Jones projection goes to `δ⁻¹` times the tangle `E 1` and the
conditional expectation onto `(T 1)' ∩ T 2` to `δ⁻¹` times the closing of the first string.
Since closing the first string of `E 1` straightens it, the expectation of the Jones projection
is the scalar `δ⁻²`, so that the projection is independent of `(T 1)' ∩ T 2` for the trace and
the inclusion is extremal.

## Main results

* `Subfactor.Tower.isExtremal_of_capLeft_eq`: the inclusion is extremal.
-/

open scoped ENNReal
open PlanarAlgebraB

universe u v w

namespace Subfactor.Tower

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {L : ℕ → Type u} {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)}

/-- **Extremality from the planar algebra.** If, under an isomorphism `Ω` of `(T 0)' ∩ T 2` onto
the level `2`, the first Jones projection is `δ⁻¹` times the tangle `E 1` and the conditional
expectation onto `(T 1)' ∩ T 2` is `δ⁻¹` times the closing of the first string, and the index is
`δ ^ 2`, then the inclusion is extremal. -/
theorem isExtremal_of_capLeft_eq (hJ : IsJonesTower N M T e tr) {δ : ℝ} (hδ : 0 < δ)
    (hindex : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2))
    (Φ : Presentation ℂ L P incl) (Ω : relativeCommutant (T 0) (T 2) ≃ₐ[ℂ] P 2)
    (hjones : ∃ x : relativeCommutant (T 0) (T 2), (x : B) = e 1 ∧
      Ω x = (δ : ℂ)⁻¹ • Φ.toFun 2 (MonoidAlgebra.of ℂ _ (TangleB.jonesE 2 1)))
    {E : B → B} (hE : IsTraceExpectation tr (relativeCommutant (T 1) (T 2))
      (relativeCommutant (T 0) (T 2)) E)
    (hcap : ∀ (x : relativeCommutant (T 0) (T 2))
      (y : MonoidAlgebra ℂ (TangleB L false 2 2)), Φ.toFun 2 y = Ω x →
      ∃ x' : relativeCommutant (T 0) (T 2), (x' : B) = E x ∧
        Ω x' = (δ : ℂ)⁻¹ • Φ.toFun 2 (MonoidAlgebra.mapDomain TangleB.capLeft y)) :
    IsExtremal N M := by
  obtain ⟨x, hx, hΩx⟩ := hjones
  set y : MonoidAlgebra ℂ (TangleB L false 2 2) :=
    (δ : ℂ)⁻¹ • MonoidAlgebra.of ℂ _ (TangleB.jonesE 2 1) with hy
  have hmap : MonoidAlgebra.mapDomain TangleB.capLeft y =
      (δ : ℂ)⁻¹ • (1 : MonoidAlgebra ℂ (TangleB L false 2 2)) := by
    rw [hy, MonoidAlgebra.mapDomain_smul, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single,
      TangleB.capLeft_jonesE (k := 0)]
    rfl
  obtain ⟨x', hx', hΩx'⟩ := hcap x y (by rw [hy, map_smul, hΩx])
  have hx'' : x' = ((δ : ℂ) ^ 2)⁻¹ • (1 : relativeCommutant (T 0) (T 2)) := by
    apply Ω.injective
    rw [hΩx', hmap, map_smul, map_one, map_smul, map_one, smul_smul, ← sq, ← inv_pow]
  have hEe : E (e 1) = ((δ : ℂ) ^ 2)⁻¹ • (1 : B) := by
    rw [← hx, ← hx', hx'']
    rfl
  refine isExtremal_of_tr_e_one_mul_eq hJ fun z hz => ?_
  have he : e 1 ∈ relativeCommutant (T 0) (T 2) := hx ▸ x.2
  rw [hE.tr_mul_comm _ he _ (hE.le hz), ← (hE.apply_mem _ he).2 z hz, hEe, mul_smul_comm,
    mul_one, map_smul, smul_eq_mul, tr_e_one_eq_of_jonesIndex_eq hJ hδ hindex]

end Subfactor.Tower
