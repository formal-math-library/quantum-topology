/-
The hat matrix at a path regular in both readings squares to zero.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.HatRegularComplex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle

/-!
# The square of the hat matrix

The hat differential at a regular path squares to zero, and the hat matrix is its matrix.

## Main results

* `FloerTheory.BorderedUniqueness.hatMatrix_mul_self`: the square.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function HeegaardFloer FloerAnalysis FarFloer.Based

namespace FloerTheory.BorderedUniqueness

/-- **The square.**  At a path regular in both readings the hat matrix squares to zero. -/
theorem hatMatrix_mul_self {D : BasedDiagram} (A : AnalyticData D) (hD : D.IsAdmissible)
    [Fintype D.Generator]
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hreg : IsRegularBothWays D J) : hatMatrix D J * hatMatrix D J = 0 := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hhat : D.IsHatRegular 4 J := by
    intro x y φ _ u hu hne
    obtain ⟨-, hW, -, hhol⟩ := hu
    obtain ⟨z, hz⟩ := hne
    refine hreg.1 x.1 y.1 u hW hhol ⟨z, ⟨-Complex.I, by simp⟩, fun h => hz (h.trans ?_)⟩
    exact hW.1 ⟨-Complex.I, by simp⟩ rfl
  have hsq := (A.hatComplex_of_isHatRegular (p := 4) (by norm_num) ENNReal.ofNat_ne_top hD hJ
    hhat).2.1
  ext x z
  have h := congrArg (fun c => c z) (LinearMap.congr_fun hsq (Finsupp.single x 1))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply] at h
  have key : ∀ v : D.Generator →₀ ZMod 2,
      D.hatDifferential J v = ∑ y, v y • D.hatDifferential J (Finsupp.single y 1) := fun v => by
    conv_lhs => rw [← Finsupp.univ_sum_single v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [← map_smul, Finsupp.smul_single_one]
  rw [key, Finsupp.coe_finset_sum, Finset.sum_apply] at h
  rw [Matrix.zero_apply, Matrix.mul_apply, ← h]
  rfl

end FloerTheory.BorderedUniqueness
