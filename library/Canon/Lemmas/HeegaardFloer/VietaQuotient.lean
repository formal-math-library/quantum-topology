/-
The sum and the product of a pair of complex numbers, as the quotient map of the symmetric square
of the plane: continuity, properness, surjectivity and fibres.
-/
import Canon.Lemmas.HeegaardFloer.VietaModel
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The quotient map of the symmetric square of the plane

The map `HeegaardFloer.VietaModel.vieta`, which sends a pair of complex numbers to its sum and its
product, is continuous, proper and onto, and two pairs have the same image exactly when they
differ by a permutation.  So it is a quotient map whose fibres are the orbits of the symmetric
group on two letters.

## Main results

* `HeegaardFloer.VietaModel.isProperMap_vieta`: the roots of a quadratic polynomial are bounded
  by its coefficients.
* `HeegaardFloer.VietaModel.vieta_eq_vieta_iff`: the fibres are the orbits.
* `HeegaardFloer.VietaModel.isQuotientMap_vieta`: the map is a quotient map.
-/

namespace HeegaardFloer
namespace VietaModel

/-- The sum and the product of a pair depend continuously on the pair. -/
theorem continuous_vieta : Continuous vieta :=
  continuous_pi fun i => by
    fin_cases i
    · exact (continuous_apply 0).add (continuous_apply 1)
    · exact (continuous_apply 0).mul (continuous_apply 1)

/-- A root `z` of `z² - s z + p` has norm at most `1 + ‖s‖ + ‖p‖`. -/
theorem norm_le_of_mul_self_eq {z s p : ℂ} (h : z * z = s * z - p) : ‖z‖ ≤ 1 + ‖s‖ + ‖p‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · linarith [norm_nonneg s, norm_nonneg p]
  · replace hz := not_le.1 hz
    have h1 : ‖z‖ * ‖z‖ ≤ ‖s‖ * ‖z‖ + ‖p‖ := by
      rw [← norm_mul, h, ← norm_mul]
      exact norm_sub_le _ _
    nlinarith [norm_nonneg s, norm_nonneg p, mul_le_mul_of_nonneg_left hz.le (norm_nonneg p)]

/-- The map to the sum and the product is proper: the entries of a pair are bounded by its sum
and its product. -/
theorem isProperMap_vieta : IsProperMap vieta := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_vieta, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hK.isBounded
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage continuous_vieta)
    ((Metric.isBounded_closedBall (x := (0 : Fin 2 → ℂ)) (r := 1 + R + R)).subset ?_)
  intro v hv
  have hc := hR hv
  rw [Metric.mem_closedBall, dist_zero_right] at hc ⊢
  have h0 : ‖v 0 + v 1‖ ≤ R := (norm_le_pi_norm (vieta v) 0).trans hc
  have h1 : ‖v 0 * v 1‖ ≤ R := (norm_le_pi_norm (vieta v) 1).trans hc
  have hR0 : 0 ≤ R := (norm_nonneg _).trans h0
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
  fin_cases i
  · have := norm_le_of_mul_self_eq (z := v 0) (s := v 0 + v 1) (p := v 0 * v 1) (by ring)
    simp only [Fin.zero_eta, Fin.isValue]
    linarith
  · have := norm_le_of_mul_self_eq (z := v 1) (s := v 0 + v 1) (p := v 0 * v 1) (by ring)
    simp only [Fin.mk_one, Fin.isValue]
    linarith

/-- Every pair of complex numbers is the sum and the product of a pair: of the roots of a
quadratic polynomial. -/
theorem vieta_surjective : Function.Surjective vieta := by
  intro c
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -c 0) (c := c 1) one_ne_zero
    (IsAlgClosed.exists_eq_mul_self _)
  refine ⟨![x, c 0 - x], ?_⟩
  funext i
  fin_cases i
  · simp [vieta]
  · simp only [vieta, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination -hx

/-- Two pairs have the same sum and the same product exactly when they differ by a permutation
of their entries. -/
theorem vieta_eq_vieta_iff (p p' : Fin 2 → ℂ) :
    vieta p = vieta p' ↔ ∃ σ : Equiv.Perm (Fin 2), p' = p ∘ σ := by
  constructor
  · intro h
    rcases eq_or_eq_of_vieta_eq h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨1, funext fun i => by fin_cases i <;> simp [h0, h1]⟩
    · exact ⟨Equiv.swap 0 1, funext fun i => by fin_cases i <;> simp [h0, h1]⟩
  · rintro ⟨σ, rfl⟩
    have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with e | e
      · left
        ext i
        fin_cases i
        · simp [e]
        · have h1 : σ 1 ≠ σ 0 := fun h => by simpa using σ.injective h
          rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with e' | e'
          · exact absurd (e'.trans e.symm) h1
          · simp [e']
      · right
        ext i
        fin_cases i
        · simp [e]
        · have h1 : σ 1 ≠ σ 0 := fun h => by simpa using σ.injective h
          rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with e' | e'
          · simp [e']
          · exact absurd (e'.trans e.symm) h1
    rcases hσ with rfl | rfl
    · rfl
    · funext i
      fin_cases i
      · simp [vieta, add_comm]
      · simp [vieta, mul_comm]

/-- The map to the sum and the product is a quotient map. -/
theorem isQuotientMap_vieta : Topology.IsQuotientMap vieta :=
  isProperMap_vieta.isClosedMap.isQuotientMap continuous_vieta vieta_surjective

end VietaModel
end HeegaardFloer
