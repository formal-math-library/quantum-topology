import Canon.Lemmas.InfinityCat.GenerationDetects.InitialRetract
import Canon.Lemmas.InfinityCat.GenerationDetects.Slices

/-!
# Sections over an edge and colimits

The slice under the vertex of a colimit cocone is a retract up to homotopy over the base of the
slice under the diagram, so it inherits the extension of sections over an edge from the slices
under the values of the diagram.

## Main results

* `InfinityCat.solvesBoxes_of_isColimitCocone`: closure under colimits.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- The objects whose slices have extensions of sections over an edge are closed under
colimits. -/
theorem solvesBoxes_of_isColimitCocone {K D : SSet.{u}} [Quasicategory D] {e : Δ[1] ⟶ D}
    {h : K ⊗ Δ[1] ⟶ D} {x : D _⦋0⦌} (hh : IsColimitCocone h x)
    (hk : ∀ k, SolvesBoxes
      (altSlice.forget (SSet.const ((ι₀ ≫ h).app _ k) : (Δ[0] : SSet.{u}) ⟶ D)) e) :
    SolvesBoxes (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)) e := by
  obtain ⟨hx, hm⟩ := hh
  obtain ⟨Φ, Ψ, H, hΦ, hΨ, H₀, H₁, hH⟩ := exists_retract_of_isStronglyInitial
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _)
    (HomInitial.isStronglyInitial_identity x) hm rfl
  exact SolvesBoxes.of_retract (altSlice.leftFibrations_forget _) Φ Ψ H hΦ hΨ H₀ H₁ hH
    (solvesBoxes_of_values hk)

end InfinityCat
