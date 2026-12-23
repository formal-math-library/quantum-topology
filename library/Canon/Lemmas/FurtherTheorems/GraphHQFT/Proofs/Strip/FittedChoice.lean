/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Maps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FittedBody

/-!
# Maps and paths under a fitted isomorphism

A map of the complement of a `G`-graph and paths to its base point are carried back along an
isomorphism.  Off the boundary the new paths follow the isotopy that fits the isomorphism to the
boxes, so that they agree with the tracks in front of the strata.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.Fitting.rep`: the map.
* `FurtherTheorems.GraphHQFT.Thickening.Fitting.path`: the paths.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.Fitting.path_copy`: the paths in front of the strata.
-/

open Set HQFT
open scoped Manifold

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (GGraph boundaryPoints)

/-- If the way back along two paths is the path `η` at their end, then the second path and `η` are
the way back along the first one. -/
theorem map_trans_eq_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
    (g : C(Y, X)) (η : ∀ q, Path (g q) x) {y z w w' : Y} (α : Path y z) (β : Path z w)
    (hw : w' = w) (hy : x = g y) (h : Path.Homotopic.Quotient.mk (η w') =
      (((Path.Homotopic.Quotient.cast (.mk (α.trans β)) rfl hw).map g).cast hy rfl).symm) :
    Path.Homotopic.Quotient.mk ((β.map g.continuous).trans (η w)) =
      (((Path.Homotopic.Quotient.mk α).map g).cast hy rfl).symm := by
  subst hw hy
  have key : ∀ {a b c : X} (A : Path.Homotopic.Quotient a b) (B : Path.Homotopic.Quotient b c),
      B.trans (A.trans B).symm = A.symm := fun A B => by
    have h := congrArg A.symm.trans (Path.Homotopic.Quotient.trans_symm (A.trans B))
    rwa [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc A.symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at h
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at h ⊢
  rw [Path.Homotopic.Quotient.mk_trans, h, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
    Path.Homotopic.Quotient.mk_trans]
  exact key _ _

namespace Fitting

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x} {f : P.Iso Q} (F : Fitting f)

/-- A map in the homotopy class of `Q` on the complement of `P`. -/
def rep (g : Q.mapClass.Rep) : P.mapClass.Rep :=
  have h : MapsTo (F.offGraph 0) (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))
      (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points)) := fun w hw => by
    refine (congrArg (· ∈ boundaryPoints Q.space ∪ Q.points) (F.coe_offGraph_zero w)).mpr ?_
    rw [← f.image_boundaryPoints, ← f.image_points, ← image_union]
    exact mem_image_of_mem _ hw
  ⟨g.1.comap (F.offGraph 0) h, by
    obtain ⟨g₀, h₀, H⟩ := f.mapClass_eq
    refine (congrArg (BasedMap.HomotopyClass.comap (F.offGraph 0) h) (g.2.trans h₀.2.symm)).trans
      (Eq.trans ?_ g₀.2)
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun w =>
      H w _ (F.coe_offGraph_zero w)))⟩

open scoped Classical in
/-- The paths to the base point on the complement of `P`, along the isotopy off the boundary. -/
def path (g : C(↥Q.graph.supportᶜ, X)) (η : ∀ q, Path (g q) x) (w : ↥P.graph.supportᶜ) :
    Path (g (F.offGraph 0 w)) x :=
  if (w : P.space.W) ∈ (𝓡∂ (2 + 1)).boundary P.space.W then η (F.offGraph 0 w)
  else ((F.homotopy.evalAt w).map g.continuous).trans (η (F.offGraph 1 w))

theorem path_of_mem (g : C(↥Q.graph.supportᶜ, X)) (η : ∀ q, Path (g q) x) {w : ↥P.graph.supportᶜ}
    (hw : (w : P.space.W) ∈ (𝓡∂ (2 + 1)).boundary P.space.W) :
    F.path g η w = η (F.offGraph 0 w) :=
  if_pos hw

theorem path_of_notMem (g : C(↥Q.graph.supportᶜ, X)) (η : ∀ q, Path (g q) x)
    {w : ↥P.graph.supportᶜ} (hw : (w : P.space.W) ∉ (𝓡∂ (2 + 1)).boundary P.space.W) :
    F.path g η w = ((F.homotopy.evalAt w).map g.continuous).trans (η (F.offGraph 1 w)) :=
  if_neg hw

/-- The paths in front of the strata correspond. -/
theorem path_copy {g : Q.mapClass.Rep} {η : ∀ q, Path (g.1.1 q) x} {e : P.graph.Stratum}
    {e' : Q.graph.Stratum} (he : e' = e.map f.arc f.coupon) {p : P.Point} {q : Q.Point}
    {τ : P.Track p e} {τ' : Q.Track q e'} (h : f.MapsTrack τ τ')
    (hη : Path.Homotopic.Quotient.mk (η (Q.graph.copy e')) = (GGraph.image g τ').symm) :
    Path.Homotopic.Quotient.mk (F.path g.1.1 η (P.graph.copy e)) =
      (GGraph.image (F.rep g) τ).symm := by
  have hq : q.1 = F.offGraph 0 p.1 := (f.eq_of_mapsTrack h).trans
    (Subtype.ext (F.coe_offGraph_zero _).symm)
  obtain rfl := F.eq_track he hq h
  obtain ⟨τ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective τ
  have hτ : F.track he hq (.mk τ) = Path.Homotopic.Quotient.cast (.mk
      (((τ.map (F.offGraph 0).continuous).cast hq rfl).trans (F.homotopy.evalAt _))) rfl
        (F.offGraph_copy he) :=
    congrArg (Path.Homotopic.Quotient.cast · hq (F.offGraph_copy he))
      (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F.homotopy τ)).symm
  rw [hτ] at hη
  rw [F.path_of_notMem _ _ (P.graph.copy_notMem_boundary e)]
  exact map_trans_eq_symm g.1.1 η _ _ (F.offGraph_copy he) (g.1.2 q.1 q.2).symm hη

end Fitting

end FurtherTheorems.GraphHQFT.Thickening

end
