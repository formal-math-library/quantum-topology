/-
Bordisms between closed surfaces, as bordisms with corners.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.Export.TQFT.BoundaryRelation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealSpan
import Canon.Lemmas.Links2.ExtendedCorner.ClosedExtendedSurface
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.SingularCohomology.SphereFactor
import Canon.Published2.TwoBordism.InteriorRelation

/-!
# Bordisms between closed surfaces, as bordisms with corners

A closed extended surface is an extended surface whose boundary is empty.  A bordism between closed
surfaces and a bordism with corners on the same space carry the same subspaces of the cohomology
from one surface to the other, and the Maslov indices are the same.

## Main definition and statements

* `Published2.closedExtendedSurface S`: a closed extended surface, as one with empty boundary.
* `Published2.relationImage_eq_pushLagrangian`, `Published2.relationPreimage_eq_pullLagrangian`: the
  subspaces carried forward and back.
* `Published2.maslovIndexB_toBordism`: the Maslov indices.
-/

open AlgebraicTopology BordismB Set
open scoped Manifold

namespace Published2

/-- A closed extended surface, as an extended surface whose boundary is empty. -/
noncomputable def closedExtendedSurface (S : ExtendedSurface) :
    ExtendedSurfaceBordism (.empty 1) (.empty 1) where
  surface := ClosedBordism.toBordism S.surface
  lagrangian := S.lagrangian
  isLagrangian := (isLagrangian_toBordism_iff S.surface S.lagrangian).2 S.isLagrangian

section Relation

variable {X Y : ClosedOrientedManifold 2} {V : BordismB X Y}
  {W : BordismB.TwoBordism (ClosedBordism.toBordism X) (ClosedBordism.toBordism Y)}
  {e : W.carrier ≃ₜ V.carrier}

/-- The interior relation consists of the restrictions of the classes of the bordism to its two
ends. -/
theorem mem_interiorRelation_iff_exists
    (he : ∀ p, e (TwoBordism.horizontalInclusion W p) = Sum.elim V.inEnd V.outEnd p)
    (a : singularCohomologyB ℝ X.carrier ℝ 1) (b : singularCohomologyB ℝ Y.carrier ℝ 1) :
    (a, b) ∈ TwoBordism.interiorRelation W ↔ ∃ c, singularCohomologyB.map ℝ ℝ 1 V.inEnd c = a ∧
      singularCohomologyB.map ℝ ℝ 1 V.outEnd c = b := by
  let i : C(X.carrier, W.carrier) :=
    (TwoBordism.horizontalInclusion W).comp ⟨Sum.inl, continuous_inl⟩
  let j : C(Y.carrier, W.carrier) :=
    (TwoBordism.horizontalInclusion W).comp ⟨Sum.inr, continuous_inr⟩
  have hi : (e : C(W.carrier, V.carrier)).comp i = V.inEnd := ContinuousMap.ext fun p => he (.inl p)
  have hj : (e : C(W.carrier, V.carrier)).comp j = V.outEnd :=
    ContinuousMap.ext fun p => he (.inr p)
  have hs : Function.Surjective (singularCohomologyB.map ℝ ℝ 1 (e : C(W.carrier, V.carrier))) := by
    intro c
    refine ⟨singularCohomologyB.map ℝ ℝ 1 (e.symm : C(V.carrier, W.carrier)) c, ?_⟩
    rw [singularCohomologyB.map_map, show (e.symm : C(V.carrier, W.carrier)).comp
      (e : C(W.carrier, V.carrier)) = ContinuousMap.id _ from
        ContinuousMap.ext e.symm_apply_apply, singularCohomologyB.map_id]
    rfl
  have : IsEmpty ((cylinder (ClosedOrientedManifold.empty 1)).carrier ⊕
      (cylinder (ClosedOrientedManifold.empty 1)).carrier) :=
    ⟨fun p => p.elim (fun q => isEmptyElim q.2) fun q => isEmptyElim q.2⟩
  have := singularCohomologyB.subsingleton_of_isEmpty
    (X := (cylinder (ClosedOrientedManifold.empty 1)).carrier ⊕
      (cylinder (ClosedOrientedManifold.empty 1)).carrier) ℝ ℝ 1
  have key : (a, b) ∈ TwoBordism.interiorRelation W ↔ ∃ c, singularCohomologyB.map ℝ ℝ 1 i c = a ∧
      singularCohomologyB.map ℝ ℝ 1 j c = b :=
    exists_congr fun c => (and_iff_right (Subsingleton.elim _ _)).trans Prod.ext_iff
  rw [key, hs.exists]
  refine exists_congr fun c => ?_
  rw [singularCohomologyB.map_map, singularCohomologyB.map_map, hi, hj]

/-- The subspace carried forward through a bordism between closed surfaces. -/
theorem relationImage_eq_pushLagrangian
    (he : ∀ p, e (TwoBordism.horizontalInclusion W p) = Sum.elim V.inEnd V.outEnd p)
    (L : Submodule ℝ (singularCohomologyB ℝ X.carrier ℝ 1)) :
    Export.relationImage (TwoBordism.interiorRelation W) L = V.pushLagrangian L := by
  ext b
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, ha, -⟩, rfl⟩
    obtain ⟨c, rfl, rfl⟩ := (mem_interiorRelation_iff_exists he a b).1 hab
    exact ⟨c, ha, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(_, _), ⟨(mem_interiorRelation_iff_exists he _ _).2 ⟨c, rfl, rfl⟩, hc, trivial⟩, rfl⟩

/-- The subspace carried back through a bordism between closed surfaces. -/
theorem relationPreimage_eq_pullLagrangian
    (he : ∀ p, e (TwoBordism.horizontalInclusion W p) = Sum.elim V.inEnd V.outEnd p)
    (L : Submodule ℝ (singularCohomologyB ℝ Y.carrier ℝ 1)) :
    Export.relationPreimage (TwoBordism.interiorRelation W) L = V.pullLagrangian L := by
  ext a
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, -, hb⟩, rfl⟩
    obtain ⟨c, rfl, rfl⟩ := (mem_interiorRelation_iff_exists he a b).1 hab
    exact ⟨c, hb, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(_, _), ⟨(mem_interiorRelation_iff_exists he _ _).2 ⟨c, rfl, rfl⟩, trivial, hc⟩, rfl⟩

end Relation

/-- The Maslov index of three subspaces of the classes of a closed surface, seen as a surface with
empty boundary. -/
theorem maslovIndexB_toBordism (T : ExtendedSurface) :
    let S := ClosedBordism.toBordism T.surface
    let part (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :=
      (L ⊓ Bordism.supportedClasses S 1 univ).submoduleOf (Bordism.interiorCohomology S 1)
    ∀ L₁ L₂ L₃, (Bordism.interiorCupForm S).maslovIndexB (part L₁) (part L₂) (part L₃) =
      T.intersectionForm.maslovIndexB L₁ L₂ L₃ := by
  intro S part L₁ L₂ L₃
  have hI : Bordism.interiorCohomology S 1 = ⊤ := interiorCohomology_eq_top _ 1
  have hU : Bordism.supportedClasses S 1 univ = ⊤ := (inf_eq_left.2 (le_top.trans_eq
    (singularCohomologyB.ker_map_val_eq_top ℝ ℝ 1 compl_univ).symm)).trans hI
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡∂ 2) _
  let β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1) := T.intersectionForm
  have hL (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :
      (part L).map (Bordism.interiorCohomology S 1).subtype = L := by
    simp only [part]
    rw [hU, inf_top_eq, Submodule.submoduleOf, Submodule.map_comap_subtype, hI, top_inf_eq]
  refine (LinearMap.BilinForm.maslovIndexB_map (α := Bordism.interiorCupForm S) (β := β)
    (r := (Bordism.interiorCohomology S 1).subtype) (fun x y =>
      (interiorCupForm_toBordism T.surface T.isIntersectionForm_intersectionForm x y).symm)
    fun v hv => ?_).symm.trans (by rw [hL, hL, hL]; rfl)
  obtain rfl : v = 0 := Subtype.ext hv
  exact Submodule.zero_mem _

end Published2
