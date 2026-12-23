/-
The sphere without a ball is the cube.
-/
import Canon.Lemmas.FiniteTypeFoundations.Capping.CubeGluing
import Canon.Lemmas.FiniteTypeFoundations.Examples.CappedCube
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.Puncture

/-!
# The punctured sphere

Outside an open cube the three-sphere is a cube again, with the same parametrisation of the
boundary.  So the punctured sphere is the cube as a cobordism, for every ball.

## Main results

* `FurtherTheorems.HomologySphereFiltration.equivalent_cube_puncture_sphere`.
-/

open Set Topology TopManifold Module Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

open FiniteTypeFoundations

/-- The reflection which changes the sign of the first coordinate. -/
theorem exists_sideMirror : ∃ T : Space ≃ₜ Space, ContDiff ℝ ∞ T ∧
    (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3) T ∧
    ∀ q, T q 0 = - q 0 ∧ T q 1 = q 1 ∧ T q 2 = q 2 := by
  let u : Space := EuclideanSpace.single (0 : Fin 3) 1
  have hu : u ≠ 0 := fun h => by simpa [u] using congrArg (fun v : Space => v 0) h
  let R := (ℝ ∙ u)ᗮ.reflection
  refine ⟨R.toHomeomorph, R.toContinuousLinearEquiv.contDiff, fun q => ?_, fun q => ?_⟩
  · have hD : HasFDerivAt R.toHomeomorph (R.toContinuousLinearEquiv : Space →L[ℝ] Space) q :=
      R.toContinuousLinearEquiv.hasFDerivAt
    exact Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
      (by rw [mfderiv_eq_fderiv, hD.fderiv])
      (lt_of_eq_of_lt (SphereDegree.det_reflection_orthogonal_singleton hu) (by norm_num))
  · have h : R q = q - 2 • (q 0 • u) := by
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
      simp [u, EuclideanSpace.inner_single_left]
    have h' : R.toHomeomorph q = R q := rfl
    simp [h', h, u, two_smul]

/-- The three-sphere is connected. -/
instance connectedSpace_threeSphere :
    ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)

/-- **The punctured sphere is the cube.** -/
theorem equivalent_cube_puncture_sphere
    {i : Space → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsReversedBall (Manifold.sphereOrientation 3) i) :
    cubeCobordism.Equivalent h.puncture := by
  obtain ⟨T, hT, hTo, hTc⟩ := exists_sideMirror
  have hcube : ∀ x, x ∈ standardCube ↔ T x ∈ standardCube := fun x => by
    obtain ⟨h0, h1, h2⟩ := hTc x
    simp only [standardCube, mem_ofPred_eq, h0, h1, h2, abs_neg]
  have hopen : ∀ x, x ∈ openCube ↔ T x ∈ openCube := fun x => by
    obtain ⟨h0, h1, h2⟩ := hTc x
    simp only [openCube, mem_ofPred_eq, h0, h1, h2, abs_neg]
  have hs : IsReversedBall (Manifold.sphereOrientation 3) (Knot.stereoInv ∘ T) :=
    { contMDiff := Knot.contMDiff_stereoInv.comp hT.contMDiff
      injective := Knot.isEmbedding_stereoInv.injective.comp T.injective
      reverses := fun x => (Knot.preserves_stereoInv (T x)).neg.comp (hTo x)
        (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
        (hT.contMDiff.mdifferentiableAt (by simp)) }
  refine .trans ?_ (hs.equivalent_puncture h)
  obtain ⟨j, hi, hj, hu, hsplit, hsphere⟩ := exists_ball_compl_cube
  obtain ⟨J, hJ⟩ := cubeCobordism.exists_isSeamGluing_of_capping (i := cubeInclusion) hi hj hu
    hsplit hsphere
  let r : standardCube ≃ₜ standardCube := T.subtype hcube
  have hr : range (J ∘ r) = range (Subtype.val :
      ↥((Knot.stereoInv ∘ T) '' openCube)ᶜ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    rw [r.surjective.range_comp, Subtype.range_coe]
    ext y
    constructor
    · rintro ⟨v, rfl⟩ ⟨q, hq, e⟩
      have hq' := mem_openCube_iff.1 ((hopen q).1 hq)
      obtain ⟨x, hx, -⟩ := hJ.meet ⟨T q, hq'.1⟩ v e
      have hx' : T q = x := congrArg Subtype.val hx
      exact hq'.2 (hx' ▸ x.2)
    · intro hy
      rcases hJ.range_union.symm.subset (mem_univ y) with ⟨(q : standardCube), rfl⟩ | hy'
      · have hq : (q : Space) ∈ modelSurface 0 0 := by
          refine mem_modelSurface_zero.2 ⟨q.2, fun hq => hy ⟨T.symm q, ?_, ?_⟩⟩
          · rwa [hopen, T.apply_symm_apply]
          · rw [Function.comp_apply, T.apply_symm_apply]
            rfl
        exact ⟨_, (hJ.glue ⟨q, hq⟩).symm⟩
      · exact hy'
  obtain ⟨e, he⟩ := exists_homeomorph_of_isEmbedding_range_eq
    (hJ.isClosedEmbedding_right.isEmbedding.comp r.isEmbedding) IsEmbedding.subtypeVal hr
  refine Cobordism.equivalent_of_homeomorph (M := cubeCobordism) (N := hs.puncture) e fun p =>
    Subtype.ext ((he _).trans ?_)
  have hp : T p ∈ modelSurface 0 0 := by
    obtain ⟨h1, h2⟩ := mem_modelSurface_zero.1 p.2
    exact mem_modelSurface_zero.2 ⟨(hcube p).1 h1, fun h' => h2 ((hopen p).2 h')⟩
  exact (hJ.glue ⟨T p, hp⟩).symm

end FurtherTheorems.HomologySphereFiltration

end
