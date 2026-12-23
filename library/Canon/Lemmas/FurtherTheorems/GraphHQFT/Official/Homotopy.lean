/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Refinement
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Moved

/-!
# The maps of a `G`-graph and of a refinement

The map off a `G`-graph is one off a refinement.  It is homotopic to all maps in the class of the
refinement, relative to the base points on the boundary.

## Main definitions

* `FurtherTheorems.GraphHQFT.Refinement.back`: the complement of a refinement in that of the graph.
* `FurtherTheorems.GraphHQFT.Refinement.homotopy`: the homotopy.
-/

open Set CategoryTheory TensorCat HQFT
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The image of a path from a point that stays fixed, followed by the path of its end, is the image
under the moved map. -/
theorem follow_map {Z : Type*} [TopologicalSpace Z] {f g : C(Z, X)} (H : f.Homotopy g) {p w : Z}
    (hp : ∀ t, H (t, p) = x) (hf : x = f p) (hg : x = g p) (γ : Path.Homotopic.Quotient p w) :
    follow H ((γ.map f).cast hf rfl) = (γ.map g).cast hg rfl := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  refine Eq.trans (Path.Homotopic.Quotient.eq.2 (homotopic_trans_of_square
    (p := (γ.map f.continuous).cast hf rfl) (p' := (γ.map g.continuous).cast hg rfl)
    (q := .refl x) (q' := H.evalAt w) ⟨fun a => H (a.1, γ a.2), by fun_prop⟩
    (fun _ => H.apply_zero _) (fun _ => H.apply_one _) (fun t => by simp [hp]) fun t => by
      simp [ContinuousMap.Homotopy.evalAt]))
        (Path.Homotopic.Quotient.refl_trans (.mk ((γ.map g.continuous).cast hg rfl)))

namespace Refinement

variable {P Q : GGraph X x} (F : FurtherTheorems.GraphHQFT.Refinement P Q)

/-- A point off the refinement as one off the graph. -/
def back : C(↥Q.graph.supportᶜ, ↥P.graph.supportᶜ) where
  toFun w := ⟨F.toDiffeomorph.symm w.1, fun h => w.2
    (F.toDiffeomorph.apply_symm_apply w.1 ▸ F.mapsTo_support h)⟩
  continuous_toFun := (F.toDiffeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem coe_back (w : ↥Q.graph.supportᶜ) : F.toDiffeomorph (F.back w).1 = w.1 :=
  F.toDiffeomorph.apply_symm_apply w.1

theorem h_eq : F.h.1.1 = F.g.1.1.comp F.back :=
  ContinuousMap.ext fun w => F.map_eq (F.back w) w (F.coe_back w).symm

variable (g : P.mapClass.Rep) (g' : Q.mapClass.Rep)

/-- The homotopy in the class of the refinement. -/
def homotopyRel : g'.1.1.HomotopyRel F.h.1.1
    (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points)) :=
  Classical.choice (Quotient.exact (g'.2.trans F.h.2.symm))

/-- The homotopy in the class of the graph. -/
def homotopyRel' : F.g.1.1.HomotopyRel g.1.1
    (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)) :=
  Classical.choice (Quotient.exact (F.g.2.trans g.2.symm))

/-- A homotopy from a map in the class of the refinement to a map off the graph. -/
def homotopy : g'.1.1.Homotopy (g.1.1.comp F.back) :=
  (F.homotopyRel g').toHomotopy.trans
    (((F.homotopyRel' g).toHomotopy.compContinuousMap F.back).cast F.h_eq.symm rfl)

theorem back_mem {w : ↥Q.graph.supportᶜ} (hw : w.1 ∈ boundaryPoints Q.space) :
    (F.back w).1 ∈ boundaryPoints P.space := by
  rcases hw with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
  · obtain ⟨m, hm', rfl⟩ := F.base₀.image_basepoints.superset hm
    exact .inl ⟨m, hm', F.toDiffeomorph.injective
      ((F.incl₀_comp m).trans (h.trans (F.coe_back w).symm))⟩
  · obtain ⟨m, hm', rfl⟩ := F.base₁.image_basepoints.superset hm
    exact .inr ⟨m, hm', F.toDiffeomorph.injective
      ((F.incl₁_comp m).trans (h.trans (F.coe_back w).symm))⟩

theorem homotopy_apply {w : ↥Q.graph.supportᶜ} (hw : w.1 ∈ boundaryPoints Q.space) (t : I) :
    F.homotopy g g' (t, w) = x := by
  rw [homotopy, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact ((F.homotopyRel g').eq_fst _ (.inl hw)).trans (g'.1.2 w (.inl hw))
  · exact ((F.homotopyRel' g).eq_fst _ (.inl (F.back_mem hw))).trans
      (F.g.1.2 _ (.inl (F.back_mem hw)))

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

theorem quot_follow {q : Q.Point} {w : ↥Q.graph.supportᶜ} (γ : Path.Homotopic.Quotient q.1 w)
    {p : P.Point} (δ : Path.Homotopic.Quotient p.1 (F.back w)) {a : G}
    (h : GGraph.DiffersBy φ F.h F.g γ δ a) :
    quot φ (follow (F.homotopy g g') (GGraph.image g' γ)) (GGraph.image g δ) = a := by
  obtain ⟨e, rfl⟩ := h
  have h₁ : follow (F.homotopyRel g').toHomotopy (GGraph.image g' γ) = GGraph.image F.h γ :=
    follow_map _ (fun t => ((F.homotopyRel g').eq_fst t q.2).trans (g'.1.2 _ q.2)) _ _ γ
  have h₂ : follow (F.homotopyRel' g).toHomotopy (GGraph.image F.g δ) = GGraph.image g δ :=
    follow_map _ (fun t => ((F.homotopyRel' g).eq_fst t p.2).trans (F.g.1.2 _ p.2)) _ _ δ
  have h₃ : (Path.Homotopic.Quotient.mk ((F.homotopy g g').evalAt w)) =
      (Path.Homotopic.Quotient.mk ((F.homotopyRel g').toHomotopy.evalAt w)).trans
        ((Path.Homotopic.Quotient.mk ((F.homotopyRel' g).toHomotopy.evalAt (F.back w))).cast
          e.symm rfl) := by
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    refine (ContinuousMap.Homotopy.trans_apply _ _ _).trans
      (Eq.trans ?_ (Path.trans_apply _ _ _).symm)
    split_ifs <;> rfl
  have key : ∀ {y y' z : X} (e : y = y') (α : Path.Homotopic.Quotient x y')
      (β : Path.Homotopic.Quotient x y) (ε : Path.Homotopic.Quotient y z),
      quot φ (α.trans (ε.cast e.symm rfl)) (β.trans ε) =
        φ (.op (FundamentalGroup.fromPath (α.trans (β.symm.cast e.symm rfl)))) := by
    rintro y _ z rfl α β ε
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl, quot_trans]
    rfl
  rw [← h₂, follow, h₃, ← Path.Homotopic.Quotient.trans_assoc]
  exact (congrArg (fun α => quot φ (Path.Homotopic.Quotient.trans α _) _) h₁).trans
    (key e (GGraph.image F.h γ) (GGraph.image F.g δ)
      (.mk ((F.homotopyRel' g).toHomotopy.evalAt (F.back w))))

end Refinement

end FurtherTheorems.GraphHQFT

end
