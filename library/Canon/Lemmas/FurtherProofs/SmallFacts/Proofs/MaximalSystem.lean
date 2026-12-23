/-
Cut systems of closed surfaces with as many curves as the genus cannot be extended.
-/
import Canon.Bridge.Proofs.Surface.StandardMeridians

/-!
# Maximal cut systems of a closed surface

On a closed surface of genus `g` no further curve extends a cut system of `g` curves.

## Main results

* `FurtherProofs.SmallFacts.maximal_of_isSurfaceOfType`: `g` curves cannot be extended.
-/

open Canon Set
open scoped Manifold

namespace FurtherProofs.SmallFacts

/-- No curve extends a cut system of `g` curves of a surface of genus `g`. -/
theorem maximal_of_isSurfaceOfType {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {g : ℕ}
    {x : Fin g → SimpleClosedCurve (𝓡 2) S.carrier} (hx : IsCutSystem x)
    (hT : IsSurfaceOfType g 0 S.carrier) (γ : SimpleClosedCurve (𝓡 2) S.carrier)
    (hγ : ∀ i, Disjoint (x i).range γ.range) :
    ¬IsPreconnected ((⋃ i, (x i).range)ᶜ \ γ.range) := by
  obtain ⟨a, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  obtain ⟨rfl, -⟩ :=
    ((StandardSurface.isSurfaceOfType a).of_homeomorph e.toHomeomorph.symm).unique hT
  exact hx.not_isPreconnected_compl_sdiff
    ((StandardSurface.hasEulerChar_surface a).of_homeomorph e.toHomeomorph.symm) γ hγ

end FurtherProofs.SmallFacts
