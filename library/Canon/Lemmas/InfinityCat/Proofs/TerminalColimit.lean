import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.SiftedColimits
import Canon.Lemmas.InfinityCat.TerminalColimit

/-!
# Restriction of colimits along cofinal maps

A cocone is a colimit cocone exactly when its restriction along a cofinal map is one.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.8.

## Main results

* `InfinityCat.IsCofinal.isColimitCocone_precomp_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A cocone on a diagram is a colimit cocone exactly when its restriction along a cofinal map
is one. -/
theorem IsCofinal.isColimitCocone_precomp_iff {A B X : SSet.{u}} [SSet.Quasicategory X]
    {p : A ⟶ B} (hp : IsCofinal p) {k : B ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : ι₁ ≫ k = SSet.const z) :
    IsColimitCocone (p ▷ Δ[1] ≫ k) z ↔ IsColimitCocone k z := by
  rw [isColimitCocone_iff_isColimitCylinder, isColimitCocone_iff_isColimitCylinder]
  exact ((Export.isCofinal_iff_o p).1 hp).isColimitCylinder_precomp_iff hk

end InfinityCat
