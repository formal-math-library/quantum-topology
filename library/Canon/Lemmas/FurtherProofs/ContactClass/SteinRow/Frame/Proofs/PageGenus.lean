/-
The genus of the fibre of a surgery on a binding and the number of arcs of a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Proofs.FibreGenus
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.KnotPage

/-!
# The genus of the fibre and the arcs of a page

The strips of an open book whose binding is a knot cut a page into a disc.  The fibre of a surgery
on the binding is a page with a disc, so there are two strips for each handle of the fibre.

## Main result

* `FurtherProofs.ContactClass.IsStripBook.exists_isOfType_fibration`
-/

open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : FloerAnalysis.BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
  {ρ : X.carrier → ℂ}

/-- **The genus of the fibre** of a surgery on the binding is half the number of strips. -/
theorem IsStripBook.exists_isOfType_fibration {T : Knot.Tube K} {d : ℕ} {δ : ℝ}
    {F : Fin d → ℝ × ℝ → X.carrier} (hF : IsStripBook X.orientation T ρ δ F)
    (S : BindingSurgery X K ρ) :
    ∃ g, d = 2 * g ∧ Surface.IsOfType ↥{y | S.fibration y = 1} g 0 0 := by
  have := X.t2Space
  obtain ⟨g, hd, hg⟩ := hF.exists_isOfType_page
  exact ⟨g, hd, isOfType_fibration hF.isOpenBook hg S⟩

end FurtherProofs.ContactClass

end
