/-
End links are shown by framed links close to Legendrian ones.
-/
import Canon.Lemmas.Lasagna.SphereSquare.EndLinkModel.EndPosition
import Canon.Lemmas.Lasagna.SphereSquare.EndLinkModel.ModelBound

/-!
# The model of an end link for the support bound

An end link is shown by the standard framed link with its signs, which is isotopic to a
Legendrian link whose Thurston–Bennequin number falls short of the framing number by at most a
bound in the number of meridians.

## Main results

* `Lasagna.SphereSquare.exists_endLink_legendrianModel`: the model.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.SphereSquare

open EndLinkModel

/-- **The model of an end link.**  With the bound `C` depending on the number of meridians
alone, every end link is shown by a framed link that is isotopic to a Legendrian link with
`w - z ≤ C k₂`, where `w` is the framing number and `z` the Thurston–Bennequin number. -/
theorem exists_endLink_legendrianModel :
    ∃ C : ℕ → ℤ, ∀ (k₁ k₂ : ℕ) (D : EndData k₁ k₂) (K : SphereLink), 1 ≤ k₁ →
      D.IsEndLink K → ∃ (n : ℕ) (Lf : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
        (Λ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (w z : ℤ),
        1 ≤ n ∧ IsShownBy K Lf ∧ HasFramingNumber Lf w ∧ Lf.toLink.IsotopicB Λ ∧
          Λ.IsThurstonBennequinNumber z ∧ w - z ≤ C k₂ := by
  obtain ⟨C, hC⟩ := exists_standardFramed_bound
  refine ⟨C, fun k₁ k₂ D K hk hK => ?_⟩
  obtain ⟨σ, -, hσ⟩ := D.exists_isShownBy_standardFramed hK
  obtain ⟨Λ, w, z, hw, hiso, hz, hle⟩ := hC k₁ k₂ σ hk
  exact ⟨k₁ + k₂, standardFramed k₁ k₂ σ, Λ, w, z, by omega, hσ, hw, hiso, hz, hle⟩

end Lasagna.SphereSquare
