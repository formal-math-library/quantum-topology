/-
Normalised solutions and orientation-reversing transformations.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileSphere
import Canon.Lemmas.Kleinian.Deformation.Conjugate
import Canon.Lemmas.Kleinian.Deformation.Invariance
import Canon.Lemmas.Kleinian.Teichmueller.Conjugation

/-!
# Deformation under orientation-reversing transformations

On the sphere at infinity the conjugation is the action of a reflection of hyperbolic space, and the
isometries act there faithfully.  So a solution conjugated by the complex conjugation is conjugated
by an isometry.

## Main results

* `Kleinian.Deformation.sphereMap_injective`: the action of isometries at infinity is faithful.
-/

open Complex Hyperbolic
open scoped MatrixGroups ComplexConjugate OnePoint

namespace Kleinian.Deformation

/-- The negative of the identity acts trivially. -/
theorem moebius_neg_one : moebius (-1 : SL(2, ℂ)) = 1 :=
  (moebius_eq_one_iff _).2 (Or.inr rfl)

/-- The extension of the reflection is complex conjugation. -/
theorem sphereMap_reflection (x : OnePoint ℂ) : sphereMap reflection x = x.map conj :=
  sphereMap_eq_of_tendsto (tendsto_reflection_idealNhds x)

/-- The reflection moves `I`. -/
theorem sphereMap_reflection_I :
    sphereMap reflection ((I : ℂ) : OnePoint ℂ) ≠ ((I : ℂ) : OnePoint ℂ) := by
  rw [sphereMap_reflection, OnePoint.map_some, conj_I, Ne, OnePoint.coe_eq_coe]
  simp [Complex.ext_iff]; norm_num

/-- **Isometries act faithfully at infinity.** -/
theorem sphereMap_injective : Function.Injective sphereMap := fun g h hgh => by
  suffices ∀ e, (∀ x, sphereMap e x = x) → e = 1 from
    (inv_mul_eq_one.1
      (this (h⁻¹ * g) fun x => by rw [sphereMap_mul, hgh, sphereMap_inv_apply])).symm
  intro e he
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection e
  · rcases eq_or_eq_neg_one_of_fixed (g := A) (by simpa [sphereMap_moebius] using he _)
      (by simpa [sphereMap_moebius] using he _) (by simpa [sphereMap_moebius] using he _) with
      rfl | rfl
    · exact map_one _
    · exact moebius_neg_one
  · have hA : ∀ x : OnePoint ℂ, moebiusAtInfinity A (x.map conj) = x := fun x => by
      simpa [sphereMap_mul, sphereMap_moebius, sphereMap_reflection] using he x
    have h0 := hA ((0 : ℂ) : OnePoint ℂ)
    have h1 := hA ((1 : ℂ) : OnePoint ℂ)
    rw [OnePoint.map_some, map_zero] at h0
    rw [OnePoint.map_some, map_one] at h1
    have hi := hA ∞
    rw [OnePoint.map_infty] at hi
    refine (sphereMap_reflection_I ?_).elim
    rcases eq_or_eq_neg_one_of_fixed h0 h1 hi with rfl | rfl <;>
      simpa [moebius_neg_one, one_mul, map_one] using he ((I : ℂ) : OnePoint ℂ)

end Kleinian.Deformation
