/-
The double of a page of an open book exists.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.DoubleType
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.PageSurface

/-!
# The double of a page exists

The pages of angle `0` and `π` of an open book and its binding are a closed surface with a collar.
Its genus is the number of arcs in a basis of the page.

## Main results

* `FurtherProofs.ContactClass.IsTurnedBook.exists_isPageSurface`
-/

open Set FarFloer.Contact FloerAnalysis
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ}
  {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- **The double of a page exists.** -/
theorem IsTurnedBook.exists_isPageSurface (h : IsTurnedBook o T ρ H) (hn : 0 < n) {d g : ℕ}
    (hd : d + 1 = 2 * g + n) (hg : Surface.IsOfType ↥(L.carrier ∪ {q | ρ q = -1}) g n 0) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M),
      Surface.IsOfType X d 0 0 ∧ IsPageSurface o L ρ oX C := by
  have hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0 := fun x hx =>
    ⟨h.contMDiffAt_angle x hx, h.norm_angle x hx, h.mfderiv_angle_ne_zero hx⟩
  obtain ⟨X, _, _, _, _, _, ι, C, ⟨oX₀⟩, hι, -, -, hιr, hC, hCi, hC0, hClo, hCup, -⟩ :=
    exists_doubleSurface o hsm h.angle_tube
  obtain ⟨hconn, hX⟩ := isOfType_double o hn hsm h.angle_tube h.isPageTurn hg hd oX₀ hι hιr
  obtain ⟨oX, hoX⟩ := Diag.exists_orientation_preserves_collar oX₀ (-o) hC
  refine ⟨X, _, _, ‹_›, ‹_›, ‹_›, hconn, oX, C, hX, hC, hCi, hoX, hClo, hCup, ?_⟩
  rw [← hιr]
  exact congrArg range (funext hC0)

end FurtherProofs.ContactClass
