/-
The lens space of order four as surgery on the unknot, and the sign of the framing.
-/
import Canon.Lemmas.Kirby.SurgeryOriented
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.Kirby.TraceFilling
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold.LinkingFormHomeomorph
import Canon.Lemmas.Manifold.LinkingFormSign
import Canon.Lemmas.Manifold3.LensLinking
import Canon.Lemmas.Manifold3.LensSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Manifold3.UnknotSurgeryMirror

/-!
# The sign of framing four on the great circle

Surgery on the great circle with framing `-4` gives the orbit space `L(4, 1)` of the unit
quaternions under `{1, i, -1, -i}` with the orientation of the sphere, framing `4` gives it with
the reversed one, and by the linking form no manifold is both.

## Main results

* `Kirby.not_preservesAt_quarter_of_isSurgery_four`
* `Kirby.not_isSurgery_four_of_isSurgery_neg_four`
-/

open scoped Manifold ContDiff
open Metric Set CategoryTheory AlgebraicTopology Manifold3

noncomputable section

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

namespace Manifold

/-- `L(4, 1)` has a class of order four, and its linking value with itself is `1/4` for either
such class. -/
theorem exists_isLinkingValue_quarter :
    ∃ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.quarterSubgroup)),
      2 • g ≠ 0 ∧ IsLinkingValue (SphereQuotient.orientation Quaternion.quarterSubgroup) g g
        ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) ∧
      ∀ g' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of (SphereQuotient Quaternion.quarterSubgroup)),
        2 • g' ≠ 0 → g' = g ∨ g' = -g := by
  have hfin := SphereQuotient.finite_homology_one Quaternion.quarterSubgroup
  have : BoundarylessManifold (𝓡 3) (SphereQuotient Quaternion.quarterSubgroup) :=
    SphereQuotient.boundarylessManifold _
  obtain ⟨c, hc, hord⟩ := exists_cycles_capChain_quarterCarry
  exact ⟨_, hord 2 (by norm_num) (by norm_num),
    ⟨inferInstance, inferInstance, inferInstance, isOfFinAddOrder_of_finite _,
      isOfFinAddOrder_of_finite _, lensChain stdVec, quarterCarry, quarterCarry, quarterCochain,
      quarterCochain, c, c, isFundamentalCycle_lensChain, singularCoboundary_quarterCochain,
      singularCoboundary_quarterCochain, hc, rfl, hc, rfl,
      linearCombination_cochainCup_quarterCochain_quarterCarry.symm⟩,
    fun g' hg' => eq_or_eq_neg_of_natCard_le_four card_homology_one_lens_le hord hg'⟩

end Manifold

namespace Kirby

/-- Framing `-4` gives `L(4, 1)` with the orientation of the sphere. -/
theorem isSurgery_neg_four_quarter :
    IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩
      (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  have hs := LensSurgery.isOrientedDehnSurgery_lens
  obtain ⟨h, g, h1, h2, h3⟩ := Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hs
  refine ⟨inferInstance, _, fun i => ?_, h, g, h1, h2, h3⟩
  refine (Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hs.2.1 _ i).trans ?_
  rw [Fin.fin_one_eq_zero i, Knot.SphereTube.sphereLinkingNumber_corePair_tube, add_zero]

/-- Framing `4` gives `L(4, 1)` with the reversed orientation. -/
theorem isSurgery_four_quarter_neg :
    IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => 4⟩
      (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  have hs := UnknotSurgery.isOrientedDehnSurgery_tube_neg LensSurgery.isOrientedDehnSurgery_lens
  obtain ⟨h, g, h1, h2, h3⟩ := Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hs
  refine ⟨inferInstance, _, fun i => ?_, h, g, h1, h2, h3⟩
  refine (Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hs.2.1 _ i).trans ?_
  rw [Fin.fin_one_eq_zero i, Knot.SphereTube.sphereLinkingNumber_corePair_tube]
  norm_num

/-- No homeomorphism of a result of surgery on the great circle with framing `4` onto `L(4, 1)`
is, at a point where it is differentiable, orientation preserving for the orientation of the
sphere: the linking form would be `1/4` and `-1/4`. -/
theorem not_preservesAt_quarter_of_isSurgery_four {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M}
    (h : IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => 4⟩ M o)
    (f : M ≃ₜ SphereQuotient Quaternion.quarterSubgroup) (y : M)
    (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f y) :
    ¬ o.PreservesAt (SphereQuotient.orientation Quaternion.quarterSubgroup) f y := by
  intro hfor
  obtain ⟨e, U, hU, ⟨x, hx⟩, hsm, hor⟩ :=
    isSurgery_four_quarter_neg.exists_homeomorph_contMDiffOn_preservesAt h
  have : PreconnectedSpace M := ⟨e.range_coe ▸ isPreconnected_range e.continuous⟩
  have : BoundarylessManifold (𝓡 3) (SphereQuotient Quaternion.quarterSubgroup) :=
    SphereQuotient.boundarylessManifold _
  obtain ⟨g, hg, hval, huniq⟩ := Manifold.exists_isLinkingValue_quarter
  have h2 := (hval.neg_orientation.map_homeomorph e
    ((hsm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hor x hx)).map_homeomorph f
      hf hfor
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  have hinj : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (a : X ≃ₜ Y)
      (v : F.obj (TopCat.of X)), (F.map (TopCat.ofHom ⟨a.symm, a.symm.continuous⟩)).hom
        ((F.map (TopCat.ofHom ⟨a, a.continuous⟩)).hom v) = v := by
    intro X Y _ _ a v
    have h3 : CategoryStruct.comp (TopCat.ofHom (⟨a, a.continuous⟩ : C(X, Y)))
        (TopCat.ofHom (⟨a.symm, a.symm.continuous⟩ : C(Y, X))) =
          CategoryStruct.id (TopCat.of X) := by
      ext z
      exact a.symm_apply_apply z
    simpa using congrArg (fun m => (F.map m).hom v) h3
  set g' := (F.map (TopCat.ofHom ⟨f, f.continuous⟩)).hom
    ((F.map (TopCat.ofHom ⟨e, e.continuous⟩)).hom g)
  have hg' : 2 • g' ≠ 0 := by
    intro h0
    apply hg
    rw [← hinj e g, ← map_nsmul, ← hinj f ((F.map (TopCat.ofHom ⟨e, e.continuous⟩)).hom g),
      ← map_nsmul, h0, map_zero, map_zero]
  have key : Manifold.IsLinkingValue (SphereQuotient.orientation Quaternion.quarterSubgroup) g' g'
      ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
    rcases huniq g' hg' with h4 | h4 <;> rw [h4]
    exacts [hval, hval.neg_neg]
  refine AddCircle.nsmul_coe_inv_four_ne_zero (k := 2) (by norm_num) (by norm_num) ?_
  rw [two_nsmul]
  nth_rewrite 1 [← h2.unique key]
  exact neg_add_cancel _

/-- **The sign of the framing counts**: no oriented closed manifold is surgery on the great circle
both with framing `-4` and with framing `4`. -/
theorem not_isSurgery_four_of_isSurgery_neg_four {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M}
    (h : IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ M o) :
    ¬ IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => 4⟩ M o := by
  intro h'
  obtain ⟨f, V, hV, ⟨y, hy⟩, fsm, hfor⟩ :=
    h.exists_homeomorph_contMDiffOn_preservesAt isSurgery_neg_four_quarter
  exact not_preservesAt_quarter_of_isSurgery_four h' f y
    ((fsm.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)) (hfor y hy)

end Kirby
