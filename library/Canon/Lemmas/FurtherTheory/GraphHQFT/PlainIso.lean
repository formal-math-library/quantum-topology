/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImageTrack
import Canon.Lemmas.HQFT.OrientationPreserving

/-!
# Isomorphisms of graphs without strata

A `G`-graph without strata is a manifold with pointed boundary and a homotopy class of maps to `X`.
Diffeomorphisms that keep these are its isomorphisms.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.charClass`: the class of maps to `X`.
* `FurtherTheory.GraphHQFT.ColouredXGraph.Iso.ofGraphIso`: isomorphisms of coloured graphs.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.exists_iso`: diffeomorphisms that are isomorphisms.
* `FurtherTheory.GraphHQFT.GGraph.Iso.exists_symm`, `exists_trans`: inverses and composites.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A graph without points has no strata. -/
theorem RibbonGraph.isEmpty_stratum {W : Cobordism.{0} 2} {Γ : RibbonGraph W}
    (h : Γ.support = ∅) : IsEmpty Γ.Stratum :=
  ⟨fun e => h.subset (Γ.mem_support_iff.2 ⟨e, _, Γ.centre_mem_face e, rfl⟩)⟩

namespace GGraph

variable {P Q R : GGraph X x}

/-- The homotopy class of the map to `X` of a graph without strata. -/
def charClass (P : GGraph X x) (h : P.graph.support = ∅) :
    BasedMap.HomotopyClass X x P.space.W (boundaryPoints P.space) :=
  P.mapClass.comap ⟨fun w => ⟨w, h ▸ notMem_empty w⟩, by fun_prop⟩ fun _ hp => .inl hp

theorem points_eq_empty (h : P.graph.support = ∅) : P.points = ∅ :=
  eq_empty_of_forall_notMem fun p hp =>
    let ⟨_, hw⟩ := (P.point_mem p hp).2.2
    h.subset hw.2

theorem mapsTo_val (h : P.graph.support = ∅) : MapsTo
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥P.graph.supportᶜ, P.space.W))
    (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)) (boundaryPoints P.space) :=
  fun _ hp => hp.resolve_right fun hp => (points_eq_empty h).subset hp

theorem comap_charClass (h : P.graph.support = ∅) :
    (P.charClass h).comap _ (mapsTo_val h) = P.mapClass := by
  unfold charClass
  exact Quotient.inductionOn P.mapClass fun _ => rfl

/-- A diffeomorphism of manifolds with graphs without strata is an isomorphism if it keeps the
orientation, the base points and the class of the map to `X`. -/
theorem exists_iso (hP : P.graph.support = ∅) (hQ : Q.graph.support = ∅)
    (f : P.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q.space.W)
    (hf : P.space.orientation.IsPreserving Q.space.orientation f)
    (hp : f '' boundaryPoints P.space = boundaryPoints Q.space)
    (hm : (Q.charClass hQ).comap ⟨f, f.continuous⟩ (mapsTo_iff_image_subset.2 hp.subset) =
      P.charClass hP) : ∃ e : P.Iso Q, e.toDiffeomorph = f := by
  have hP' := isEmpty_sum.1 (RibbonGraph.isEmpty_stratum hP)
  have hQ' := isEmpty_sum.1 (RibbonGraph.isEmpty_stratum hQ)
  have := hP'.1
  have := hP'.2
  have := hQ'.1
  have := hQ'.2
  refine ⟨⟨f, hf, hp, by rw [points_eq_empty hP, points_eq_empty hQ, image_empty],
    .equivOfIsEmpty _ _, .equivOfIsEmpty _ _, isEmptyElim, isEmptyElim, isEmptyElim, ?_⟩, rfl⟩
  obtain ⟨c, hc⟩ := Quotient.exists_rep (Q.charClass hQ)
  refine ⟨⟨(c.comap ⟨f, f.continuous⟩ (mapsTo_iff_image_subset.2 hp.subset)).comap _
    (mapsTo_val hP), ?_⟩, ⟨c.comap _ (mapsTo_val hQ), ?_⟩, fun w w' h => congrArg c.1 h⟩
  · rw [← comap_charClass hP, ← hm, ← hc]
    rfl
  · rw [← comap_charClass hQ, ← hc]
    rfl

theorem Iso.charClass_comap (f : P.Iso Q) (hP : P.graph.support = ∅) (hQ : Q.graph.support = ∅) :
    (Q.charClass hQ).comap ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩
      (mapsTo_iff_image_subset.2 f.image_boundaryPoints.subset) = P.charClass hP := by
  obtain ⟨g, h, e⟩ := f.mapClass_eq
  unfold charClass
  rw [← g.2, ← h.2]
  exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun w => e _ _ rfl))

/-- Isomorphisms of graphs without strata have inverses. -/
theorem Iso.exists_symm (f : P.Iso Q) (hP : P.graph.support = ∅) (hQ : Q.graph.support = ∅) :
    ∃ e : Q.Iso P, e.toDiffeomorph = f.toDiffeomorph.symm := by
  refine exists_iso hQ hP _ (f.isPreserving.symm (by simp) _) ?_ ?_
  · rw [← f.image_boundaryPoints, ← image_comp]
    simp
  · rw [← f.charClass_comap hP hQ]
    induction Q.charClass hQ using Quotient.inductionOn with | h c =>
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun w =>
      congrArg c.1 (f.toDiffeomorph.apply_symm_apply w)))

/-- Isomorphisms of graphs without strata have composites. -/
theorem Iso.exists_trans (f : P.Iso Q) (g : Q.Iso R) (hP : P.graph.support = ∅)
    (hQ : Q.graph.support = ∅) (hR : R.graph.support = ∅) :
    ∃ e : P.Iso R, e.toDiffeomorph = f.toDiffeomorph.trans g.toDiffeomorph := by
  refine exists_iso hP hR _ (g.isPreserving.comp f.isPreserving
    (g.toDiffeomorph.mdifferentiable (by simp)) (f.toDiffeomorph.mdifferentiable (by simp))) ?_ ?_
  · rw [← g.image_boundaryPoints, ← f.image_boundaryPoints, ← image_comp]
    rfl
  · rw [← f.charClass_comap hP hQ, ← g.charClass_comap hQ hR]
    exact Quotient.inductionOn (R.charClass hR) fun _ => rfl

end GGraph

/-- An isomorphism of graphs without strata is one of coloured graphs. -/
def ColouredXGraph.Iso.ofGraphIso {P Q : ColouredXGraph S φ} (f : P.toXGraph.Iso Q.toXGraph)
    (h : P.graph.support = ∅) : P.Iso Q where
  toGraphIso := f
  colourIso {_ _ r} := ((RibbonGraph.isEmpty_stratum h).false (.inl r)).elim
  colourIso_detour {_ _ _ _ r} := ((RibbonGraph.isEmpty_stratum h).false (.inl r)).elim
  hom_comp {_ _ c} := ((RibbonGraph.isEmpty_stratum h).false (.inr c)).elim

end FurtherTheory.GraphHQFT
