/-
The peripheral pair of a tube of the trefoil knot in a presentation of its group.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TubeLoops

/-!
# The peripheral pair of the trefoil knot in the braid presentation

For the trefoil knot `T(2, 3)` the tube twisted `-6` times with respect to the Clifford torus is
zero-framed and preserves orientation, so its meridian class and its parallel class form a
peripheral pair.  The group of the knot, at the base point of this tube, has the presentation
`⟨x, y | x y x = y x y⟩` in which the meridian class is `x` and the parallel class is
`x⁻³ y x y⁻¹ x y`.

* `Knot.TorusKnotTube.isPeripheralPair_tube_two_three`: the peripheral pair.
* `Knot.TorusKnotTube.exists_braid_presentation_tube_two_three`: the presentation.
-/

open scoped Manifold
open unitInterval Metric

namespace Knot

namespace TorusKnotTube

/-- For the trefoil knot `T(2, 3)` the meridian class and the parallel class of the tube twisted
`-6` times with respect to the Clifford torus form a peripheral pair. -/
theorem isPeripheralPair_tube_two_three (h : Int.gcd 2 3 = 1) :
    IsPeripheralPair (torusKnot 2 3 h) ((tube 2 3 h (-6)).meridianClass 0)
      ((tube 2 3 h (-6)).parallelClass 0) :=
  ⟨tube 2 3 h (-6), (isZeroFramed_tube_iff 2 3 h (-6)).2 (by norm_num),
    preservesOrientation_tube 2 3 h (-6), Path.refl _,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩

/-- The group of the trefoil knot `T(2, 3)`, at the base point of the tube twisted `-6` times,
has the presentation `⟨x, y | x y x = y x y⟩`, stated by its universal property, in which the
meridian class of the tube is `x` and its parallel class is `x⁻³ y x y⁻¹ x y`. -/
theorem exists_braid_presentation_tube_two_three (h : Int.gcd 2 3 = 1) :
    ∃ x y : FundamentalGroup (torusKnot 2 3 h).complement
        ((tube 2 3 h (-6)).basePoint 0),
      x * y * x = y * x * y ∧
      (∀ (H : Type) [Group H] (X Y : H), X * Y * X = Y * X * Y →
        ∃! f : FundamentalGroup (torusKnot 2 3 h).complement
          ((tube 2 3 h (-6)).basePoint 0) →* H, f x = X ∧ f y = Y) ∧
      (tube 2 3 h (-6)).meridianClass 0 = x ∧
      (tube 2 3 h (-6)).parallelClass 0 = x ^ (-3 : ℤ) * y * x * y⁻¹ * x * y := by
  let hh : (torusKnot 2 3 h).complement ≃ₜ
      ↥(Set.range (torusKnot 2 3 h 0))ᶜ :=
    Homeomorph.setCongr (Tube.coe_complement_knot _)
  let e : FundamentalGroup (torusKnot 2 3 h).complement
      ((tube 2 3 h (-6)).basePoint 0) ≃*
      FundamentalGroup ↥(Set.range (torusKnot 2 3 h 0))ᶜ (hh ((tube 2 3 h (-6)).basePoint 0)) :=
    MulEquiv.ofBijective (FundamentalGroup.map (hh : C((torusKnot 2 3 h).complement,
      ↥(Set.range (torusKnot 2 3 h 0))ᶜ)) _)
      (FundamentalGroup.map_homeomorph_bijective hh _)
  have h0 := exists_braid_generators_two_three h
    (((tube 2 3 h (-6)).torusLoop 0 1 0).map hh.continuous)
    (((tube 2 3 h (-6)).torusLoop 0 0 1).map hh.continuous)
    (fun s => by
      show (((tube 2 3 h (-6)) 0 (_, _) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = _
      rw [coe_tube]
      congr 2
      · simp
      · simp)
    (fun s => by
      show (((tube 2 3 h (-6)) 0 (_, _) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = _
      rw [coe_tube]
      congr 2
      · simp
      · simp)
  exact TrefoilMeridian.exists_braid_generators_map e.symm
    (e.symm_apply_apply ((tube 2 3 h (-6)).meridianClass 0))
    (e.symm_apply_apply ((tube 2 3 h (-6)).parallelClass 0)) h0

end TorusKnotTube

end Knot
