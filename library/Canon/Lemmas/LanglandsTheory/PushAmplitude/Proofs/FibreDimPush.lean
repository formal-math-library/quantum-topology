import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FibreDimensionBound
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineBound

/-!
# Proper pushes raise bounds by twice the dimension of the fibres

The bound on pushes from the projective line over a field is the step of the induction on the
dimension of the fibres, so a proper push of crystals with support of fibre dimension at most `r`
raises the bound at field points by at most `2 r`.

## Main result

* `LanglandsTheory.pushBound_of_fibreDim`: the bound.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

/-- **Pushing along a proper map with fibres of dimension at most `r`** raises the bound at field
points by at most `2 r`. -/
theorem pushBound_of_fibreDim {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) [IsProper f.left]
    (hY : IsSeparatedFiniteType Y) {Z : Set X.left} (hZ : IsLocallyClosed Z) {r : ℕ}
    (hdim : ∀ y, topologicalKrullDim ↥(Z ∩ f.left ⁻¹' {y}) ≤ r) (m : ℤ) :
    pushBound f Z m (m + 2 * (r : ℤ)) :=
  pushBound_of_fibreDim_of_steps
    (fun Y _ m => pushBound_productProjection_of_lineBound (lineBound_add_two m) Y) f hY hZ hdim m

end LanglandsTheory

end
