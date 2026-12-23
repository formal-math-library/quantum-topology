/-
The faces of a bordism with corners and the relation between their cohomologies.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Lemmas.Links2.Proofs.CornerBordism.Horizontal
import Canon.Other.Proofs.TQFT.CornerBordism.InteriorRelation
import Canon.Published2.TwoBordism.InteriorRelation

/-!
# The faces of a bordism with corners

A bordism with corners between two surfaces with boundary is bounded by the two surfaces and by two
sides.  The inclusions of these faces in the proofs are the official ones, and so is the relation
which the bordism gives between the first real cohomologies of the two surfaces.

## Main results

* `Published2.Links.CornerBordism.horizontalInclusion_official`: the two surfaces.
* `Published2.Links.CornerBordism.verticalInclusion_official`: the two sides.
* `Published2.Links.CornerBordism.map_interiorRelation`: the relation.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology

noncomputable section

namespace Published2.Links.CornerBordism

open BordismB.ClosedOrientedManifold (ofOther)
open Canon (RealFirstCohomology)
open Published2.Links.Bordism (officialPoint)
open Published2.TwoBordism (horizontalInclusion verticalInclusion interiorRelation)

variable {X Y : Canon.ClosedOrientedManifold 1} {W W' : Canon.Bordism X Y}
  (M : Canon.CornerBordism W W')

/-- **The horizontal faces.**  The inclusions of the bottom and of the top of a bordism with corners
of the proofs are the official inclusion of its horizontal boundary on the two summands. -/
theorem horizontalInclusion_official (z : W.carrier ⊕ W'.carrier) :
    horizontalInclusion (official M) (Sum.map (officialPoint W) (officialPoint W') z) =
      officialDiffeomorph M (Sum.elim M.botInclusion M.topInclusion z) := by
  have h : Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) := BordismB.halfLineMk_zero
  rcases z with w | w
  · exact congrArg (fun t => officialDiffeomorph M (M.botCollar (w, t))) h
  · exact congrArg (fun t => officialDiffeomorph M (M.topCollar (w, t))) h

/-- **The vertical faces.**  The inclusions of the two sides of a bordism with corners of the proofs
are the official inclusion of its vertical boundary on the two summands, up to the parameter of the
segment. -/
theorem verticalInclusion_official
    (z : (BordismB.cylinder (ofOther X)).carrier ⊕ (BordismB.cylinder (ofOther Y)).carrier) :
    verticalInclusion (official M) z =
      officialDiffeomorph M (Sum.elim M.inSideInclusion M.outSideInclusion
        (Sum.map (sideParameter X) (sideParameter Y) z)) := by
  have h : Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) := BordismB.halfLineMk_zero
  rcases z with p | p
  · exact congrArg (fun t => officialDiffeomorph M (M.inSide (sideDiffeomorph X (t, p)))) h
  · exact congrArg (fun t => officialDiffeomorph M (M.outSide (sideDiffeomorph Y (t, p)))) h

/-- A class vanishes on the official vertical boundary exactly when it vanishes on the two sides. -/
theorem map_verticalInclusion_eq_zero_iff (z : RealFirstCohomology M.carrier) :
    RealFirstCohomology.map (verticalInclusion (official M)) z = 0 ↔
      z ∈ M.sideNullCohomology := by
  let s (Z : Canon.ClosedOrientedManifold 1) :
      C((BordismB.cylinder (ofOther Z)).carrier, Z.carrier × Icc (0 : ℝ) 1) :=
    ⟨sideParameter Z, (sideParameter Z).continuous⟩
  have key : ∀ (Z : Canon.ClosedOrientedManifold 1)
      (f : C(Z.carrier × Icc (0 : ℝ) 1, M.carrier)),
      RealFirstCohomology.map (f.comp (s Z)) z = 0 ↔ RealFirstCohomology.map f z = 0 :=
    fun Z f => by
    rw [← RealFirstCohomology.map_map]
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    rw [← RealFirstCohomology.map_map_of_leftInverse ⟨(sideParameter Z).symm,
      (sideParameter Z).symm.continuous⟩ (s Z) (sideParameter Z).apply_symm_apply
      (RealFirstCohomology.map f z), h, map_zero]
  have hin : (verticalInclusion (official M)).comp Canon.inlMap = M.inSideInclusion.comp (s X) :=
    ContinuousMap.ext fun p => verticalInclusion_official M (Sum.inl p)
  have hout : (verticalInclusion (official M)).comp Canon.inrMap =
      M.outSideInclusion.comp (s Y) :=
    ContinuousMap.ext fun p => verticalInclusion_official M (Sum.inr p)
  have hl := RealFirstCohomology.map_map (verticalInclusion (official M)) Canon.inlMap z
  have hr := RealFirstCohomology.map_map (verticalInclusion (official M)) Canon.inrMap z
  rw [hin] at hl
  rw [hout] at hr
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩
    (and_congr (key X M.inSideInclusion) (key Y M.outSideInclusion))
  · exact ⟨hl.symm.trans ((congrArg _ h).trans (map_zero _)),
      hr.symm.trans ((congrArg _ h).trans (map_zero _))⟩
  · exact RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap
      ((hl.trans h.1).trans (map_zero _).symm) ((hr.trans h.2).trans (map_zero _).symm)

/-- **The relation of a bordism with corners.**  The relation of the proofs between the interior
classes of the two surfaces is the official relation between all their classes. -/
theorem map_interiorRelation :
    (interiorRelation (official M)).map ((otherRealCohomologyEquiv W.carrier).prodCongr
        (otherRealCohomologyEquiv W'.carrier)).toLinearMap =
      M.interiorRelation.map (W.interiorCohomology.subtype.prodMap
        W'.interiorCohomology.subtype) := by
  have hbot : (horizontalInclusion (official M)).comp ⟨Sum.inl, continuous_inl⟩ = M.botInclusion :=
    ContinuousMap.ext fun w => horizontalInclusion_official M (Sum.inl w)
  have htop : (horizontalInclusion (official M)).comp ⟨Sum.inr, continuous_inr⟩ = M.topInclusion :=
    ContinuousMap.ext fun w => horizontalInclusion_official M (Sum.inr w)
  let e := otherRealCohomologyEquiv (official M).carrier
  have hb (c) : otherRealCohomologyEquiv W.carrier (singularCohomologyB.map ℝ ℝ 1
      ((horizontalInclusion (official M)).comp ⟨Sum.inl, continuous_inl⟩) c) =
        RealFirstCohomology.map M.botInclusion (e c) :=
    (otherRealCohomologyEquiv_map _ c).trans (congrArg (RealFirstCohomology.map · (e c)) hbot)
  have ht (c) : otherRealCohomologyEquiv W'.carrier (singularCohomologyB.map ℝ ℝ 1
      ((horizontalInclusion (official M)).comp ⟨Sum.inr, continuous_inr⟩) c) =
        RealFirstCohomology.map M.topInclusion (e c) :=
    (otherRealCohomologyEquiv_map _ c).trans (congrArg (RealFirstCohomology.map · (e c)) htop)
  have hv (c) : singularCohomologyB.map ℝ ℝ 1 (verticalInclusion (official M)) c = 0 ↔
      e c ∈ M.sideNullCohomology :=
    (EmbeddingLike.map_eq_zero_iff (f := otherRealCohomologyEquiv _)).symm.trans
      ((Iff.of_eq (congrArg (· = 0) (otherRealCohomologyEquiv_map _ c))).trans
        (map_verticalInclusion_eq_zero_iff M (e c)))
  ext p
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    have hz := (hv c).1 hc
    exact ⟨(⟨_, M.map_botInclusion_mem hz⟩, ⟨_, M.map_topInclusion_mem hz⟩),
      M.mem_interiorRelation.2 ⟨_, hz, rfl, rfl⟩, Prod.ext (hb c).symm (ht c).symm⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨z, hz, h₁, h₂⟩ := M.mem_interiorRelation.1 hq
    obtain ⟨c, rfl⟩ := e.surjective z
    exact ⟨_, ⟨c, (hv c).2 hz, rfl⟩, Prod.ext ((hb c).trans h₁) ((ht c).trans h₂)⟩

end Published2.Links.CornerBordism
