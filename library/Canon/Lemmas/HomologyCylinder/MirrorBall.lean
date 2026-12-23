/-
The 3-ball and its mirror image as two homology cylinders over the disc.
-/
import Canon.HomologyCylinder.Basic
import Canon.Lemmas.HomologyCylinder.DiscClasses
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.TopManifold.Basic

/-!
# The mirrored ball

The ball with the two hemispheres and the ball with the hemispheres exchanged are different
homology cylinders over the disc, carried onto each other by the reflection.

## Main results

* `HomologyCylinder.exists_mirrorPair`: the pair.
-/

noncomputable section

namespace HomologyCylinder

open CategoryTheory AlgebraicTopology TopManifold Set Metric Disc

/-- Two different cylinders over the disc with a homeomorphism that matches both ends. -/
theorem exists_mirrorPair : ∃ (S : Surface.OneBoundary 0) (M N : HomologyCylinder S),
    M ≠ N ∧ ∃ h : M.carrier ≃ₜ N.carrier,
      (∀ x, h (M.plus x) = N.plus x) ∧ ∀ x, h (M.minus x) = N.minus x := by
  obtain ⟨d, z, hd, hz, h⟩ := exists_classes
  let S : Surface.OneBoundary 0 :=
    { carrier := D2
      isOfType := Surface.isOfType_closedBall_euclidean
      fundamentalClass := (manifoldBoundary_D2.symm ▸ d :)
      exists_orientation := exists_rOrientation_disc _ (span_eq_top_of_eq manifoldBoundary_D2.symm hd)
      basepoint := east
      basepoint_mem := east_mem }
  have hz' : Submodule.span ℤ {(manifoldBoundary_D3.symm ▸ z :
      relativeHomology ℤ (univ : Set D3) (manifoldBoundary 3 D3) (subset_univ _) 3)} = ⊤ :=
    span_eq_top_of_eq manifoldBoundary_D3.symm hz
  have hp := orientation_plus_of_eq (h 1) manifoldBoundary_D2.symm manifoldBoundary_D3.symm
  have hm := orientation_minus_of_eq (h (-1)) manifoldBoundary_D2.symm manifoldBoundary_D3.symm
  have he : ∀ ε : ℤˣ, ∀ x ∈ S.boundary, hemisphere ε x = hemisphere (-ε) x := fun ε x hx =>
    hemisphere_eq_of_mem ε (-ε) ((Set.ext_iff.1 manifoldBoundary_D2 x).1 hx)
  let M : HomologyCylinder S :=
    { carrier := D3
      isTopologicalManifold := isTopologicalManifold_closedBall
      compactSpace := inferInstance
      fundamentalClass := (manifoldBoundary_D3.symm ▸ z :)
      exists_orientation := exists_rOrientation_ball_of_span_eq_top (by norm_num) _ hz'
      plus := hemisphere 1
      minus := hemisphere (-1)
      isEmbedding_plus := isEmbedding_hemisphere 1
      isEmbedding_minus := isEmbedding_hemisphere (-1)
      range_union_range := range_hemisphere_union.trans manifoldBoundary_D3.symm
      range_inter_range :=
        range_hemisphere_inter.trans (congrArg (hemisphere 1 '' ·) manifoldBoundary_D2.symm)
      eq_on_boundary := he 1
      orientation_plus := hp _ _
      orientation_minus := hm _ _
      isIso_plus := isIso_singularHomology_hemisphere 1
      isIso_minus := isIso_singularHomology_hemisphere (-1) }
  let N : HomologyCylinder S :=
    { carrier := D3
      isTopologicalManifold := isTopologicalManifold_closedBall
      compactSpace := inferInstance
      fundamentalClass := -(manifoldBoundary_D3.symm ▸ z :)
      exists_orientation := exists_rOrientation_ball_of_span_eq_top (by norm_num) _ (by
        rw [← Submodule.span_neg, Set.neg_singleton, neg_neg]
        exact hz')
      plus := hemisphere (-1)
      minus := hemisphere 1
      isEmbedding_plus := isEmbedding_hemisphere (-1)
      isEmbedding_minus := isEmbedding_hemisphere 1
      range_union_range :=
        (union_comm _ _).trans (range_hemisphere_union.trans manifoldBoundary_D3.symm)
      range_inter_range := by
        rw [inter_comm, range_hemisphere_inter, ← manifoldBoundary_D2]
        exact image_congr fun x hx => he 1 x hx
      eq_on_boundary := fun x hx => (he 1 x hx).symm
      orientation_plus := by
        refine Eq.trans ?_ (neg_neg _)
        show _ = -(-_)
        simp only [boundaryPartClass, map_neg]
        exact congrArg Neg.neg (hm _ _)
      orientation_minus := by
        simp only [boundaryPartClass, map_neg]
        exact congrArg Neg.neg (hp _ _)
      isIso_plus := isIso_singularHomology_hemisphere (-1)
      isIso_minus := isIso_singularHomology_hemisphere 1 }
  have hr : ∀ p, reflection (reflection p) = p := fun p =>
    Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [reflection])
  let r : D3 ≃ₜ D3 :=
    { toEquiv := ⟨reflection, reflection, hr, hr⟩
      continuous_toFun := reflection.continuous
      continuous_invFun := reflection.continuous }
  refine ⟨S, M, N, fun e => ?_, r, fun x => DFunLike.congr_fun (reflection_hemisphere 1) x,
    fun x => (DFunLike.congr_fun (reflection_hemisphere (-1)) x).trans (by rw [neg_neg])⟩
  have key : ∀ X : HomologyCylinder S, X = M → ∀ hX : X.carrier = D3,
      cast hX (X.plus centre) = hemisphere 1 centre := by
    rintro X rfl hX
    rfl
  have eq0 : hemisphere (-1) centre = hemisphere 1 centre := key N e.symm rfl
  have hmem : centre ∈ ballSphere 2 := by
    obtain ⟨y, hy, hyx⟩ := range_hemisphere_inter.subset
      (⟨mem_range_self centre, centre, eq0⟩ :
        hemisphere 1 centre ∈ range (hemisphere 1) ∩ range (hemisphere (-1)))
    exact hemisphere_injective 1 hyx ▸ hy
  have h0 := (height_eq_zero_iff centre).2 hmem
  simp [height] at h0

end HomologyCylinder

end
