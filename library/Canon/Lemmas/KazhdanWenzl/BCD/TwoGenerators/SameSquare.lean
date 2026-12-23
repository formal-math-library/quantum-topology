/-
Two one-box labellings of one braided category whose generators have isomorphic squares.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.InvertibleFactor
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.SquareNeighbours

/-!
# The eigenvalues of generators with isomorphic squares

* `TubaWenzl.exists_sign_of_same_square`: they agree up to a common sign.
-/

namespace TubaWenzl

open TensorCat CategoryTheory MonoidalCategory

universe w v u

variable {A : Type w} [Ring A] {B : Set A} {S S' : Set YoungDiagram} {l n n' : ℕ}
  {q r γ q' r' γ' : ℂ}

/-- If two labellings have the same objects of two boxes, the eigenvalues agree up to a common
sign. -/
theorem exists_sign_of_same_square (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
    {X Y : YoungDiagram → 𝒞.C} (R : IsRegularLabelling S X l n q r γ)
    (R' : IsRegularLabelling S' Y l n' q' r' γ') (i : X twoRow ≅ Y twoRow)
    (j : X twoCol ≅ Y twoCol) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ γ' * q' = s * (γ * q) ∧ -γ' * q'⁻¹ = s * (-γ * q⁻¹) ∧
      γ' * r'⁻¹ = s * (γ * r⁻¹) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := 𝒞.C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := 𝒞.C)
  obtain ⟨μ, hμ, ⟨e⟩⟩ := R.exists_tensor_iso R' i j
  exact exists_sign_of_tensor_iso 𝒞 R.labelling R.lower (R.mem _ (by decide))
    (R.mem _ (by decide)) (R.mem _ (by decide)) R'.labelling R'.lower (R'.mem _ (by decide))
    (R'.mem _ (by decide)) i j hμ e R.eigenvalues R'.eigenvalues

end TubaWenzl
