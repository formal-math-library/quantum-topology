/-
The surgery on a knot along its meridian.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TrivialFilling
import Canon.Lemmas.Links2.Proofs.Manifold3.OrientedFilling

/-!
# Surgery along the meridian

Surgery on a knot along its meridian gives the manifold back.  The proofs use the gluing data
`FloerAnalysis.Surgery.Filling.meridian` that show this: the complement of the knot stays in place
and the new solid torus is the tube.

## Main results

* `Published2.Links.OrientedFilling.isDehnSurgeryAlong_meridian`: the manifold is the result of the
  official surgery on itself along the meridian.
* `Published2.Links.OrientedFilling.eq_meridian_iff`: the gluing data of the proofs are the only
  ones for this surgery that leave the complement of the knot in place.
-/

open Topology FloerAnalysis.Surgery
open scoped Manifold ContDiff

namespace Published2.Links.OrientedFilling

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K}

/-- **A manifold is the result of the official surgery on itself along the meridian** of a tube that
preserves the orientation, by the gluing data of the proofs. -/
theorem isDehnSurgeryAlong_meridian [SecondCountableTopology Y] (hT : T.PreservesOrientation oY) :
    Manifold3.IsDehnSurgeryAlong (Manifold3.tubeSolidTorus T) 1 0 Y :=
  (isDehnSurgeryAlong_iff hT (Filling.meridian hT).det).2
    ⟨Y, _, inferInstance, _, inferInstance, oY, ⟨Filling.meridian hT⟩, ⟨.refl Y⟩⟩

/-- **The gluing data of the proofs** are the only ones that exhibit a manifold as the result of the
surgery on itself along the meridian and leave the complement of the knot in place. -/
theorem eq_meridian_iff (hT : T.PreservesOrientation oY) (F : Filling oY T 1 0 0 1 Y oY) :
    F = Filling.meridian hT ↔ ∀ y : K.complement, F.e y = y := by
  refine ⟨fun h => h ▸ fun _ => rfl, fun h => ?_⟩
  have hh : F.h = T 0 := by
    have hd : Dense {x : ℝ × ℂ | x.2 ≠ 0} := (dense_compl_singleton (0 : ℂ)).preimage isOpenMap_snd
    refine Continuous.ext_on hd F.contMDiff_h.continuous (T.contMDiff 0).continuous ?_
    rintro ⟨t, w⟩ (hw : w ≠ 0)
    have he : Complex.exp ((Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I) = w :=
      Complex.exp_log hw
    have hg := F.glue ⟨T 0 (t, w), apply_mem_complement T hw⟩ t (Real.log ‖w‖) (Complex.arg w)
      (by simp [he])
    rw [he, h] at hg
    exact hg.symm
  obtain ⟨e, _⟩ := F
  obtain rfl : e = Subtype.val := funext h
  subst hh
  rfl

end Published2.Links.OrientedFilling
