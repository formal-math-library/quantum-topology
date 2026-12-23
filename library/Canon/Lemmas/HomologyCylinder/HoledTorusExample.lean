/-
The holed torus as a surface with one boundary circle.
-/
import Canon.HomologyCylinder.Surface
import Canon.Lemmas.HomologyCylinder.HoledTorusModel

/-!
# The holed torus as a surface `Σ_{1,1}`

## Main results

* `HomologyCylinder.HoledTorus.exists_oneBoundary`: a surface `Σ_{1,1}` whose fundamental group
  maps onto `ℤ`.
-/

open CategoryTheory Set Metric Topology AlgebraicTopology TopManifold

noncomputable section

namespace HomologyCylinder.HoledTorus

/-- The holed torus as a surface `Σ_{1,1}`. -/
theorem exists_oneBoundary :
    ∃ (S : Surface.OneBoundary 1) (f : FundamentalGroup S.carrier S.basepoint →* Multiplicative ℤ),
      Function.Surjective f := by
  obtain ⟨z, μ, hμ⟩ := exists_rOrientation
  obtain ⟨f, hf⟩ := exists_surjective_hom
  exact ⟨{
    carrier := ↥holed
    isOfType := isOfType_holed
    fundamentalClass := z
    exists_orientation := ⟨μ, hμ⟩
    basepoint := base
    basepoint_mem := base_mem }, f, hf⟩

end HomologyCylinder.HoledTorus
