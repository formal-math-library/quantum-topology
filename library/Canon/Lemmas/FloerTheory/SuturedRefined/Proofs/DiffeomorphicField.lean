/-
Diffeomorphisms carry outer groups and keep the classes of no crossings.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Diffeo.Proofs.Carried
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.Transfer
import Canon.Lemmas.FloerTheory.SuturedRefined.Stabilisation.Proofs.BoundaryFixed

/-!
# The fields of diffeomorphisms

When classes of crossings depend on the curves only, diffeomorphic diagrams give the images of
crossings one class.  So diffeomorphisms carry the outer groups, and a move relation for the
outer generators has the two properties of diffeomorphisms for free.

## Main results

* `FarFloer.Sutured.hasOuterMoves_of_move_bend`: the moves from isotopies, slides and bends.
-/

open scoped Manifold ContDiff
open Set Sutured Sutured.Moves Sutured.EndFlow

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ}

/-- **The properties of the moves** from those of isotopies, handleslides and bends, when classes
of crossings depend on the curves only. -/
theorem hasOuterMoves_of_move_bend
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s)
    (hmove : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopy D' ∨ D.IsHandleslide D' → 0 < D.size →
        CarriesOuterGroups S D D' ∧ CarriesOuterGroups S D' D)
    (hbend : ∀ {P : Type} [TopologicalSpace P] [T2Space P]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M},
      IsInteriorModel (n := 3) ι → ∀ (X : BalancedDiagram γ), X.IsAdmissible → ∀ {V : Set P},
        Bridge.Stable.IsBend (lowerSide ι X.height) V →
          ∃ (E D₁ D₂ D₂' : BalancedDiagram γ) (e : OpenPartialHomeomorph D₁.Surface D₂'.Surface)
            (W : Set D₂'.Surface) (σ τ : Option (Fin D₁.size) ≃ Fin D₂'.size) (c : D₂'.Surface),
            E.IsAdmissible ∧ X.IsIsotopy E ∧ E.AreDiffeomorphic D₁ ∧ D₁.IsAdmissible ∧
            D₂.IsAdmissible ∧ lowerSide ι D₂.height = V ∧ D₂.AreDiffeomorphic D₂' ∧
            D₂'.IsAdmissible ∧ IsSplitStabilisation D₁ D₂' e W σ τ c ∧ IsCompact (closure W) ∧
            ∀ (p : Fin D₁.size → D₁.Surface) (s : γ.Spinc),
              D₁.HasClassAt (range (D₁.inclusion ∘ p)) s →
                D₂'.HasClassAt (insert (D₂'.inclusion c) (range (D₂'.inclusion ∘ e ∘ p))) s) :
    HasOuterMoves S where
  field := hfield
  move := hmove
  diffeomorphic := fun _ _ hD hD' h _ =>
    carriesOuterGroups_of_areDiffeomorphic hfield S hD hD' h
  diffeomorphic_zero := fun D D' hd _ s hs => by
    obtain ⟨H, hH, h0, hkeep, hS, h, σ, τ, hc⟩ := hd
    simpa using hasClassAt_image (fun E E' he P s hs => hfield he hs) H hH h0
      (fun t => (hkeep t).2.2) hS h σ τ hc hs
  bend := hbend

end FarFloer.Sutured

end
