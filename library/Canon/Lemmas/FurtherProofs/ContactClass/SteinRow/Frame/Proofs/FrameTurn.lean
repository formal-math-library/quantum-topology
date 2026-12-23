/-
The turn of the pages of the surface of a surgery as a group of diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.SmoothTurn
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.BookFrame

/-!
# The turn of a surgery on a binding is smooth

The turn that sweeps the tunnels of the surface of a surgery on a binding is a smooth one-parameter
group of diffeomorphisms.

## Main result

* `FurtherProofs.ContactClass.BookFrame.exists_isSmoothTurn`
-/

open Set Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : FloerAnalysis.BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
  {ρ : X.carrier → ℂ} {S : BindingSurgery X K ρ}

/-- **The turn is smooth**: it is a group of diffeomorphisms that turns the pages and rotates the
tube. -/
theorem exists_isSmoothTurn (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ)
    (B : BookFrame S) :
    ∃ H : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier, (∀ t, ⇑(H t) = B.turn t) ∧
      IsSmoothTurn ρ B.tube H := by
  have h := B.isPageTunnels
  have hs : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (B.turn t) := fun t =>
    B.contMDiff_turn.comp (contMDiff_const.prodMk contMDiff_id)
  have hinv : ∀ t x, B.turn (-t) (B.turn t x) = x := h.turn_neg
  refine ⟨fun t => ⟨⟨B.turn t, B.turn (-t), hinv t, fun x => by
    simpa only [neg_neg] using hinv (-t) x⟩, hs t, hs (-t)⟩, fun t => rfl, hB.1, fun i t w hw => ?_,
    B.contMDiff_turn, h.turn_add, ?_, fun i p hp u => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact h.angle_tube t w hw
  · exact h.isPageTurn
  · rw [Subsingleton.elim i 0]
    exact h.turn_tube u p.1 p.2 hp

end FurtherProofs.ContactClass.BookFrame

end
