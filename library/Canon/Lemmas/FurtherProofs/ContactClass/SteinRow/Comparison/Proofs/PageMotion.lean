/-
Maps that move the surface of a surgery on a binding to a page of the open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.BookFrame

/-!
# Motions of the surface to a page

A map moves the surface of a surgery on a binding to the page of the tunnels if it takes the part
below the page to the page, along the turn of the pages or, in the tube, along its rays.

## Main definition

* `FurtherProofs.ContactClass.BookFrame.MovesToPage`: such maps.
-/

open Set FloerAnalysis HeegaardFloer
open scoped Manifold Real Topology

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ}

/-- A map **moves the surface to the page**, off the support of `c`: the part which lies below the
page, by `η` at least, goes along the turn of the pages or, near the binding, to the ray of the page
in the tube, where lengths change by the factor `exp η` at most. -/
def MovesToPage (B : BookFrame S) (c : X.carrier → ℝ) (ψ : X.carrier → X.carrier) (η : ℝ) : Prop :=
  ∀ p : B.Surface, (ρ (B.inclusion p)).im ≤ -η →
    ρ (ψ (B.inclusion p)) = -1 ∧ ψ (B.inclusion p) ∉ (⋃ i, range (K i)) ∧
    c =ᶠ[𝓝 (ψ (B.inclusion p))] 0 ∧
    ((∃ s ∈ Ioo (-π) 0, ψ (B.inclusion p) = B.turn s (B.inclusion p)) ∨
      ∃ (t : ℝ) (w : ℂ) (l : ℝ), 0 < l ∧ |Real.log l| ≤ η ∧ w ≠ 0 ∧ ‖w‖ ≤ 3 / 2 ∧
        l * ‖w‖ ≤ 3 / 2 ∧ B.inclusion p = B.tube 0 (t, w) ∧
        ψ (B.inclusion p) = B.tube 0 (t, -(l * ‖w‖ : ℝ)))

/-- A motion to the page is one for each larger depth. -/
theorem MovesToPage.mono {B : BookFrame S} {c : X.carrier → ℝ} {ψ : X.carrier → X.carrier}
    {η η' : ℝ} (h : B.MovesToPage c ψ η) (hη : η ≤ η') : B.MovesToPage c ψ η' := fun p hp => by
  obtain ⟨h1, h2, h3, h4⟩ := h p (by linarith)
  refine ⟨h1, h2, h3, h4.imp_right ?_⟩
  rintro ⟨t, w, l, hl, hlη, h5⟩
  exact ⟨t, w, l, hl, hlη.trans hη, h5⟩

end FurtherProofs.ContactClass.BookFrame
