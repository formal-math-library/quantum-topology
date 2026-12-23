/-
The product of a surface of genus two and the circle, with a torus of orbits.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.RotationProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusSection
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SewnTori
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Surface.Torus

/-!
# The product of a surface of genus two and the circle

The product of the circle and a closed surface of genus two has the rotation of the circle.  A map
of the surface to the circle, with a section, gives a torus of orbits and a circle which crosses it.

## Main result

* `InstantonKnot.exists_isTwistedRotation`: the rotation, on a manifold with Euclidean charts.
-/

open scoped Manifold ContDiff
open Set Function
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The product of a surface of genus two and the circle**, with a torus of orbits. -/
theorem exists_isTwistedRotation : ∃ (Y : Type) (_ : TopologicalSpace Y)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y) (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y)
    (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : Manifold.Orientation (𝓡 3) Y) (σ : Y → Circle)
    (τ : C(Y, Circle)) (act : Circle → Y → Y) (c : Circle → Y) (y₀ : Y),
    IsTwistedRotation 2 σ τ act c y₀ ∧ τ y₀ = -1 := by
  obtain ⟨oS⟩ := StableMappingClass.Moduli.exists_orientation_real SewnTori
  obtain ⟨R, _, _, _, oR, Φ, -⟩ := oS.exists_overEuclidean Complex.finrank_real_complex
  have hR : Surface.IsOfType R 2 0 0 := isOfType_sewnTori.of_homeomorph Φ.toHomeomorph
  have : T2Space R := Φ.toHomeomorph.t2Space
  have : CompactSpace R := Φ.toHomeomorph.compactSpace
  have := hR.connectedSpace
  obtain ⟨f, c, hf, hc, h, ⟨x, hx, hfx⟩, hcon, hreg, -⟩ :=
    exists_map_with_section (isDoubleTorus_sewnTori.isHoledTorus_low.comp_diffeomorph Φ)
  obtain ⟨Y, _, _, _, oY, Ψ, -⟩ := (Surface.circleOrientation.prod oR).exists_overEuclidean (m := 3)
    (by simp)
  have h1 := isTwistedRotation_of_diffeomorph hR Ψ hf hc h hx (hfx.trans_ne neg_one_ne_one_circle)
    hcon hreg
  exact ⟨Y, _, _, inferInstance, Ψ.toHomeomorph.t2Space, Ψ.toHomeomorph.compactSpace,
    Ψ.toHomeomorph.surjective.connectedSpace Ψ.toHomeomorph.continuous, oY, _,
    ⟨_, h1.contMDiff_turn.continuous⟩, _, _, _, h1, by simpa using hfx⟩

end FurtherProofs.InstantonKnot
