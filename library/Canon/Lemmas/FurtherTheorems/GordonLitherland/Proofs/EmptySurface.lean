/-
The double cover of the four-ball branched along the empty surface.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycleRelUnique
import Canon.Lemmas.GordonLitherland.Branched.Cover
import Canon.Lemmas.SingularHomology.Basic

/-!
# The double cover of the four-ball branched along the empty surface

A covering space of a contractible space has no homology in positive degrees: the contraction lifts
to a homotopy from the identity to a map into one fibre.  So the double cover of the ball branched
along the empty surface has no second homology, and exactly one intersection form.

## Main results

* `FurtherTheorems.GordonLitherland.subsingleton_singularHomology_of_isCoveringMap`.
* `FurtherTheorems.GordonLitherland.subsingleton_singularHomology_of_cover_empty`.
* `FurtherTheorems.GordonLitherland.existsUnique_intersectionForm_of_cover_empty`.
-/

open scoped Manifold unitInterval
open AlgebraicTopology CategoryTheory Manifold Knot.GordonLitherland Metric

noncomputable section

universe w t v

namespace FurtherTheorems.GordonLitherland

/-- **The homology of a covering space of a contractible space** vanishes in positive degrees. -/
theorem subsingleton_singularHomology_of_isCoveringMap {R : Type v} [Ring R]
    (A : ModuleCat.{max w t} R) {E : Type w} {X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [ContractibleSpace X] {p : E → X} (hp : IsCoveringMap p) {k : ℕ} (hk : k ≠ 0) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj A).obj
      (TopCat.of E)) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let F : C(I × E, X) := ⟨fun z => H (z.1, p z.2), by have := hp.continuous; fun_prop⟩
  have hF0 : ∀ e, F (0, e) = p e := fun e => H.apply_zero (p e)
  let L := hp.liftHomotopy F (.id E) hF0
  have hL0 : ∀ e, L (0, e) = e := hp.liftHomotopy_zero F (.id E) hF0
  have hL1 : ∀ e, p (L (1, e)) = x := fun e =>
    (congrFun (hp.liftHomotopy_lifts F (.id E) hF0) (1, e)).trans (H.apply_one (p e))
  have := (hp x).1
  let f : C(E, p ⁻¹' {x}) := ⟨fun e => ⟨L (1, e), hL1 e⟩, by fun_prop⟩
  let i : C(p ⁻¹' {x}, E) := ⟨Subtype.val, continuous_subtype_val⟩
  have hom : (TopCat.Hom.hom (𝟙 (TopCat.of E))).Homotopic
      (TopCat.Hom.hom (TopCat.ofHom f ≫ TopCat.ofHom i)) :=
    ⟨⟨L, hL0, fun _ => rfl⟩⟩
  have h := singularHomologyFunctor_map_eq_of_homotopic A k hom
  have := subsingleton_singularHomology_of_totallyDisconnectedSpace A hk (p ⁻¹' {x})
  refine ModuleCat.isZero_iff_subsingleton.1 ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
  rw [← CategoryTheory.Functor.map_id, h, CategoryTheory.Functor.map_comp,
    (ModuleCat.isZero_iff_subsingleton.2 this).eq_zero_of_tgt
      (((singularHomologyFunctor _ k).obj A).map (TopCat.ofHom f)), Limits.zero_comp]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M] {o : Orientation (𝓡∂ 4) M} {π : M → EuclideanSpace ℝ (Fin 4)}

/-- The double cover of the ball branched along the empty surface has no second homology. -/
theorem subsingleton_singularHomology_of_cover_empty (hπ : IsBranchedDoubleCoverOfBall o π ∅) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) := by
  have hc := hπ.isBranchedCover.isCoveringMap
  have : ContractibleSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ ∅) := by
    rw [Set.sdiff_empty]
    exact (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have h := subsingleton_singularHomology_of_isCoveringMap (ModuleCat.of ℤ (ULift.{0} ℤ)) hc
    two_ne_zero
  have huniv : π ⁻¹' (closedBall 0 1 \ ∅) = Set.univ := Set.eq_univ_of_forall fun q => by
    rw [Set.sdiff_empty, ← hπ.isBranchedCover.range_eq]
    exact ⟨q, rfl⟩
  let e := ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ M)).symm.toHomotopyEquiv
  exact (singularHomologyLinearEquivOfHomotopyEquiv _ 2 e).toEquiv.subsingleton

/-- The double cover of the ball branched along the empty surface has exactly one intersection
form. -/
theorem existsUnique_intersectionForm_of_cover_empty (hπ : IsBranchedDoubleCoverOfBall o π ∅) :
    ∃! Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)), IsHomologyIntersectionForm o Q := by
  have : T2Space M := hπ.1
  have : CompactSpace M := hπ.2.1
  have := subsingleton_singularHomology_of_cover_empty hπ
  refine existsUnique_isHomologyIntersectionForm_halfSpace o fun μ hμ x => ⟨0, ?_⟩
  obtain ⟨y, hy⟩ := IsHomologyIntersectionForm.exists_isCapClass (p := 2)
    (0 : relativeCocycles ℤ M ℤ ((𝓡∂ 4).boundary M) 2).2 hμ.2.1
  rwa [Subsingleton.elim x y]

end FurtherTheorems.GordonLitherland
