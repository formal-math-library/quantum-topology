import Canon.GarsideBaxter.CategoryO
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Multiplying by classes of ℓ-weights

An ℓ-weight has nonzero constant terms, so it is invertible, and the product by a function
supported on ℓ-weights is a sum of translations: `[Ψ] d` is `Φ ↦ d (Ψ⁻¹ Φ)`.

## Main statements

* `GarsideBaxter.Baxter.lCharacterMul_eq_finsum`
* `GarsideBaxter.Baxter.lCharacterMul_lClass`
-/

open PowerSeries QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Baxter

open GarsideBaxter.Borel (lCharacterMul lClass)

variable {I : Type}

/-- The inverse of an ℓ-weight, node by node. -/
theorem inv_mul_self_of_constantCoeff_ne_zero {Ψ : I → PowerSeries ℂ}
    (h : ∀ i, constantCoeff (Ψ i) ≠ 0) : Ψ⁻¹ * Ψ = 1 :=
  funext fun i => PowerSeries.inv_mul_cancel _ (h i)

variable [Fintype I]

/-- The product by a function supported on ℓ-weights is a sum of translations. -/
theorem lCharacterMul_eq_finsum {c : (I → PowerSeries ℂ) → ℤ}
    (hc : ∀ Ψ, c Ψ ≠ 0 → ∀ i, constantCoeff (Ψ i) ≠ 0) (d : (I → PowerSeries ℂ) → ℤ)
    (Φ : I → PowerSeries ℂ) :
    lCharacterMul c d Φ = ∑ᶠ Ψ, c Ψ * d (Ψ⁻¹ * Φ) := by
  classical
  set g : (I → PowerSeries ℂ) → (I → PowerSeries ℂ) × (I → PowerSeries ℂ) :=
    fun Ψ => (Ψ, Ψ⁻¹ * Φ)
  have hg : Function.Injective g := fun Ψ Ψ' h => congrArg Prod.fst h
  set f : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) → ℤ :=
    fun p => if p.1 * p.2 = Φ then c p.1 * d p.2 else 0
  have hsupp : Function.support f ⊆ Set.range g := by
    intro p hp
    obtain ⟨he, hne⟩ : p.1 * p.2 = Φ ∧ c p.1 * d p.2 ≠ 0 := by simpa [f] using hp
    refine ⟨p.1, Prod.ext rfl ?_⟩
    change p.1⁻¹ * Φ = p.2
    rw [← he, ← mul_assoc,
      inv_mul_self_of_constantCoeff_ne_zero (hc _ (left_ne_zero_of_mul hne)), one_mul]
  rw [show lCharacterMul c d Φ = ∑ᶠ p, f p by
      unfold Borel.lCharacterMul
      exact finsum_congr fun p => by congr 1,
    ← finsum_mem_univ f, finsum_mem_inter_support_eq f Set.univ (Set.range g) (by
      rw [Set.univ_inter, Set.inter_eq_right.2 hsupp]), finsum_mem_range hg]
  refine finsum_congr fun Ψ => ?_
  rcases eq_or_ne (c Ψ) 0 with h | h
  · simp [f, g, h]
  · simp only [f, g]
    rw [if_pos (by rw [← mul_assoc, mul_comm Ψ,
      inv_mul_self_of_constantCoeff_ne_zero (hc _ h), one_mul])]

/-- The class of an ℓ-weight multiplies by translating. -/
theorem lCharacterMul_lClass {Ψ : I → PowerSeries ℂ} (h : ∀ i, constantCoeff (Ψ i) ≠ 0)
    (d : (I → PowerSeries ℂ) → ℤ) :
    lCharacterMul (lClass Ψ) d = fun Φ => d (Ψ⁻¹ * Φ) := by
  classical
  funext Φ
  rw [lCharacterMul_eq_finsum (fun Θ hΘ => ?_), finsum_eq_single _ Ψ fun Θ hΘ => ?_]
  · simp [Borel.lClass]
  · simp [Borel.lClass, hΘ]
  · obtain rfl : Θ = Ψ := by simpa [Borel.lClass] using hΘ
    exact h

/-- Classes of two ℓ-weights multiply to the class of the product, acting on a function. -/
theorem lCharacterMul_lClass_mul {Ψ Ψ' : I → PowerSeries ℂ}
    (h : ∀ i, constantCoeff (Ψ i) ≠ 0) (h' : ∀ i, constantCoeff (Ψ' i) ≠ 0)
    (d : (I → PowerSeries ℂ) → ℤ) :
    lCharacterMul (lClass Ψ) (lCharacterMul (lClass Ψ') d) =
      lCharacterMul (lClass (Ψ * Ψ')) d := by
  have h'' : ∀ i, constantCoeff ((Ψ * Ψ') i) ≠ 0 := fun i => by
    simpa using mul_ne_zero (h i) (h' i)
  rw [lCharacterMul_lClass h, lCharacterMul_lClass h', lCharacterMul_lClass h'']
  funext Φ
  simp only
  refine congrArg d ?_
  funext i
  simp only [Pi.mul_apply, Pi.inv_apply, PowerSeries.mul_inv_rev, mul_assoc]

/-- The product is additive in a first factor that is a combination of two classes. -/
theorem lCharacterMul_lClass_add {Ψ Ψ' : I → PowerSeries ℂ}
    (h : ∀ i, constantCoeff (Ψ i) ≠ 0) (h' : ∀ i, constantCoeff (Ψ' i) ≠ 0)
    (d : (I → PowerSeries ℂ) → ℤ) :
    lCharacterMul (lClass Ψ + lClass Ψ') d =
      lCharacterMul (lClass Ψ) d + lCharacterMul (lClass Ψ') d := by
  classical
  have hΨ : ∀ Θ, lClass Ψ Θ ≠ 0 → Θ = Ψ := fun Θ hΘ => by simpa [Borel.lClass] using hΘ
  have hΨ' : ∀ Θ, lClass Ψ' Θ ≠ 0 → Θ = Ψ' := fun Θ hΘ => by simpa [Borel.lClass] using hΘ
  funext Φ
  rw [Pi.add_apply, lCharacterMul_eq_finsum (fun Θ hΘ => ?_),
    lCharacterMul_eq_finsum (fun Θ hΘ => hΨ Θ hΘ ▸ h),
    lCharacterMul_eq_finsum (fun Θ hΘ => hΨ' Θ hΘ ▸ h')]
  · simp only [Pi.add_apply, add_mul]
    exact finsum_add_distrib
      ((Set.finite_singleton Ψ).subset fun Θ hΘ => hΨ Θ (left_ne_zero_of_mul hΘ))
      ((Set.finite_singleton Ψ').subset fun Θ hΘ => hΨ' Θ (left_ne_zero_of_mul hΘ))
  · by_cases h0 : lClass Ψ Θ = 0
    · exact hΨ' Θ (by simpa [h0] using hΘ) ▸ h'
    · exact hΨ Θ h0 ▸ h

end GarsideBaxter.Baxter
