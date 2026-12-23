/-
The common growth of flat sections on the moduli space of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameLinear
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Constant
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.Operator.VariationPairing

/-!
# The common growth of flat sections in genus two

On the moduli space of rank two and genus two the velocity of the homogeneous coordinates is given
by the tensor of the variation of the complex structure up to multiples of the coordinates, and the
factors are determined by the connection up to one number.

## Main result

* `FurtherTheory.Faithful.IsHitchinFrame.exists_const_genusTwo`
-/

open FlatConnection Matrix QuantumRep.SUn

namespace FurtherTheory.Faithful

/-- **The factors in the equation at a maximum** are determined by the connection up to one
number. -/
theorem IsHitchinFrame.exists_const_genusTwo {N : ℕ} {Q : QuantumModuli 2 2 0}
    {C : TeichmullerCoordinates 2 N} {W : Set (EuclideanSpace ℝ (Fin N))}
    {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
    {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}
    (hF : IsHitchinFrame Q C W Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W) (i : Fin N) :
    ∃ c : ℂ, ∀ p : IrrTotal Q, ∃ μ : ℂ, frameVelocity Z y i p =
        evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p + μ • Z y p.1 ∧
      μ + frameCovector Z y p ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p / 2 = c := by
  have := nonempty_irrTotal Q
  have hΨ : ∀ χ, Nonempty (Q.BundleLift (QuantumModuli.IsTwist χ)) :=
    nonempty_bundleLift_isTwist_genusTwo
  have hD := differentiable_complexStructure_lift Q C
  obtain ⟨F, hFZ⟩ := hF.toIsMovingFrame.exists_projectiveFrame rfl hy
    ((hasProjectiveFrames_genusTwo Q).nonempty _ _).some
  choose A hA using fun χ => F.exists_twistMatrix rfl (hΨ χ).some
  have hμ := hF.exists_frameVelocity_eq hΨ hD hy hFZ i
  obtain ⟨c, hc⟩ := hF.exists_const hy rfl hD hFZ (fun _ _ _ => F.proj_eq_of_smul hA) i hμ
  exact ⟨c, fun p => (hμ p).imp fun μ h => ⟨h, hc p μ h⟩⟩

end FurtherTheory.Faithful
