/-
The unknot is a Berge knot.
-/
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.FurtherTheorems.BergeKnots.CircleFraming
import Canon.Lemmas.FurtherTheorems.BergeKnots.CoreClass
import Canon.Lemmas.FurtherTheorems.BergeKnots.DualKnot
import Canon.Lemmas.FurtherTheorems.BergeKnots.TorusKnotSlope
import Canon.FurtherTheorems.BergeKnots

/-!
# The unknot is a Berge knot

A great circle lies on a Heegaard surface of genus two with framing `1`, and the surgery with this
framing is the 3-sphere.

## Main results

* `isBergeKnot_unknot`: the unknot is a Berge knot.
-/

open Metric Set Manifold3 Manifold3.TunnelOne FloerLinks.Greene
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheorems.BergeKnots

/-- The circle on the surface of genus two is isotopic to a great circle. -/
theorem greatCircle_isotopic_circleKnot : Knot.SphereTube.greatCircle.IsotopicB circleKnot := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  have e : (Knot.torusKnot 1 1 (by decide)).rotate
      (InnerProductGeometry.coordRotation 0 1 (by decide) (-(π / 2))) = circleKnot :=
    Knot.Link.ext fun i t => Subtype.ext <| by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have hs : 1 / √2 = side := by rw [side, one_div, ← Real.sqrt_div_self]
      rw [Knot.Link.coe_rotate_apply, Knot.SphereTube.coe_torusKnot_apply, circleKnot_apply, hs]
      ext j
      rw [InnerProductGeometry.coordRotation_apply]
      fin_cases j <;> simp [circleFnVec, Knot.torusPoint]
  rw [← e]
  exact (Knot.SphereTube.greatCircle_isotopic_torusKnot_one 1 (by decide)).trans
    (Knot.Link.isotopic_rotate_coordRotation _ _ _)

/-- **The unknot is a Berge knot.** -/
theorem isBergeKnot_unknot : IsBergeKnot Knot.unknot.toSphere := by
  obtain ⟨U, hUs, hU, -⟩ := exists_isSurfaceTube
    (M := ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩)
    isSmoothHeegaardSplitting_sides circleKnot (fun t => (circleKnot_mem t).1)
    (fun t => (circleKnot_mem t).2) isOpen_univ fun t => mem_univ _
  obtain ⟨M, i₁, -, -, i₂, i₃, oM, hM⟩ := FloerAnalysis.Surgery.exists_isOrientedDehnSurgery_int
    (T := U) hU 0
  -- the surgery is the sphere
  obtain ⟨h⟩ := nonempty_homeomorph_lensSpace_of_isotopic
    (greatCircle_isotopic_circleKnot.symm.trans
      (Knot.SphereTube.greatCircle_isotopic_torusKnot_one 2 (by decide)))
    (hasLinking_circleKnot hU hUs) (by norm_num) one_ne_zero hM
  have e : ∀ x : ℤ, (fun _ : Fin 1 => x) = ![x] := fun x => funext fun k => by fin_cases k; rfl
  rw [e, e] at hM
  obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hM
  obtain ⟨K', hK', hexp⟩ := exists_dual_knot_hasExponent hg
  obtain ⟨a, -, hexp⟩ := hexp one_pos isCoprime_one_left h
  rw [← Knot.SphereTube.greatCircle_eq_unknot_toSphere]
  exact ⟨sideOne, sideTwo, circleKnot, U, isSmoothHeegaardSplitting_sides,
    greatCircle_isotopic_circleKnot.equivalent.unorientedEquivalent,
    ⟨fun t => (circleKnot_mem t).1, isPrimitiveElement_circleLoop_one⟩,
    ⟨fun t => (circleKnot_mem t).2, isPrimitiveElement_circleLoop_two⟩,
    fun t s => ⟨(hUs t s).1.2 (by simp), (hUs t s).2.2 (by simp)⟩, M, i₁, i₂, i₃, K', 1, 1, 1, h,
    ⟨oM, g, hg, hK'⟩, hasCoreClass_of_hasExponent one_pos (fun t => congrArg h (K'.periodic 0 t))
      hexp (Int.modEq_iff_dvd.2 (by simp)),
    .typeVII one_pos (Int.modEq_iff_dvd.2 (by simp)), by simp⟩

end FurtherTheorems.BergeKnots

end
