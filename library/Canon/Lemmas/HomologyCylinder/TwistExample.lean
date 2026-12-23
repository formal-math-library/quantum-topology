/-
A Dehn twist of the holed torus as a mapping class of a surface with one boundary circle.
-/
import Canon.Lemmas.HomologyCylinder.HoledTorusTwist
import Canon.Lemmas.HomologyCylinder.SurfaceTop

/-!
# A twist of the holed torus

The twist of the holed torus fixes the circle and the fundamental class, and moves a homomorphism
of the fundamental group to `ℤ`.

## Main results

* `Surface.OneBoundary.exists_twist_hom`.
-/

open AlgebraicTopology TopManifold

noncomputable section

namespace Surface.OneBoundary

/-- A surface of genus one, a mapping class representative `φ`, a loop and a homomorphism to `ℤ`
whose value at the image of the loop is one more than at the loop. -/
theorem exists_twist_hom : ∃ (S : OneBoundary 1) (φ : S.homeoGroup)
    (x : FundamentalGroup S.carrier S.basepoint)
    (h : FundamentalGroup S.carrier S.basepoint →* Multiplicative ℤ),
    h (S.loopMap φ x) = h x * Multiplicative.ofAdd 1 := by
  obtain ⟨z, μ, hμ⟩ := HomologyCylinder.HoledTorus.exists_rOrientation
  obtain ⟨x, h, hxh⟩ := HomologyCylinder.HoledTorus.exists_twist_loop
  let S : OneBoundary 1 :=
    { carrier := ↥HomologyCylinder.HoledTorus.holed
      isOfType := HomologyCylinder.HoledTorus.isOfType_holed
      fundamentalClass := z
      exists_orientation := ⟨μ, hμ⟩
      basepoint := HomologyCylinder.HoledTorus.base
      basepoint_mem := HomologyCylinder.HoledTorus.base_mem }
  have hfix : HomologyCylinder.HoledTorus.twist ∈ Homeomorph.fixing S.boundary :=
    fun y hy => HomologyCylinder.HoledTorus.twist_mem_fixing y hy
  exact ⟨S, ⟨HomologyCylinder.HoledTorus.twist, hfix,
    HomologyCylinder.HoledTorus.map_twist z (S.mapsTo_boundary hfix)⟩, x, h, hxh⟩

end Surface.OneBoundary

end
