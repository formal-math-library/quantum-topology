/-
The Chern form of the prequantum line bundle is primitive.
-/
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.Integrality
import Canon.QuantumRep.SUn.Prequantum

/-!
# The Chern form of the prequantum line bundle

## Main result

* `FurtherNotions.PrequantumIntegrality.exists_int_of_symplecticForm`: the symplectic form of
  `QuantumRep.SUn.PrequantumModuli` is primitive.
-/

open FurtherTheory.Faithful QuantumRep.SUn
open scoped ContDiff Manifold

namespace FurtherNotions.PrequantumIntegrality

/-- **The Chern form of the prequantum line bundle is primitive**: a circle bundle with connection
over the irreducible locus whose Chern form is `r` times the symplectic form has an integer `r`. -/
theorem exists_int_of_symplecticForm {g n : ℕ} {d : ZMod n} (Q : PrequantumModuli g n d)
    (hn : 2 ≤ n) (hd : 3 ≤ g ∨ n.Coprime d.val) {P : Type*} [TopologicalSpace P] [T2Space P]
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) P]
    [IsManifold (𝓡 (moduliDim g n + 1)) ∞ P] [MulAction Circle P] {π : P → irreducibleModuli g n d}
    {θ : Π p : P, TangentSpace (𝓡 (moduliDim g n + 1)) p →L[ℝ] ℝ} {r : ℝ}
    (h : letI := Q.charted; IsCircleConnection (E := EuclideanSpace ℝ (Fin (moduliDim g n)))
      (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ) (hπ : Function.Surjective π)
    (hc : letI := Q.charted; HasCurvatureForm (𝓡 (moduliDim g n + 1)) θ fun p v w =>
      r * Q.symplecticForm (π p)
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) π p v)
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) π p w)) :
    ∃ m : ℤ, r = m := by
  let := Q.charted
  have := Q.isManifold
  have : NeZero n := ⟨by omega⟩
  have hΩ : IsAtiyahBottForm (r * (2 * ampleMultiple n d)) fun m => r • Q.symplecticForm m :=
    fun γ γ' hγ hγ' h => (congrArg (r * ·) (Q.symplecticForm_eq γ γ' hγ hγ' h)).trans
      (mul_assoc _ _ _).symm
  obtain ⟨m, hm⟩ := exists_eq_mul_ampleMultiple Q.smooth_iff hΩ Q.two_le_genus hn h hπ hc hd
  have h0 : (2 * ampleMultiple n d : ℝ) ≠ 0 := by
    have h1 : 0 < ampleMultiple n d := Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos n))
      (Nat.gcd_pos_of_pos_left _ (NeZero.pos n))
    positivity
  exact ⟨m, mul_right_cancel₀ h0 (hm.trans (mul_comm _ _))⟩

end FurtherNotions.PrequantumIntegrality
