/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfSystem
import Canon.Lemmas.FurtherTheory.GraphHQFT.RoundLoop
import Canon.Lemmas.FundamentalGroup.PointPush

/-!
# Colourings of the round loop

## Main definitions

* `FurtherTheory.GraphHQFT.loopGraph`: the round loop in the sphere with a map that carries the loop
  around its arc to a given one.

## Main results

* `FurtherTheory.GraphHQFT.commute_elem`: the elements of the loops off the graph commute.
* `FurtherTheory.GraphHQFT.nonempty_colouring_loopGraph`: it has a colouring if some object has the
  degree of this loop.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open GGraph

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The round loop through one coupon in the 3-sphere, with the map that carries the loop around
its arc to `p`. -/
def loopGraph (p : Path x x) : MappedGraph X x where
  space := FieldTheoryResults.SurgeryHQFT.sphereBare.toCobordism
  graph := roundLoop
  points := roundLoop.points
  point_mem := roundLoop.point_mem
  existsUnique_point w _ _ := roundLoop.existsUnique_point w
  mapClass := .mk ⟨roundLoop.toTarget p, roundLoop.toTarget_eq p⟩
  map := roundLoop.toTarget p
  map_basepoint := roundLoop.toTarget_eq p
  mk_map := rfl

/-- The base point at the parallel copy of the arc. -/
def loopPoint (p : Path x x) : (loopGraph p).Point :=
  ⟨roundLoop.copy (.inl roundLoop.arc), .inr rfl⟩

/-- The constant track of the arc. -/
def loopTrack (p : Path x x) : (loopGraph p).Track (loopPoint p) (.inl roundLoop.arc) :=
  .refl _

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- Along this track the arc has the degree `φ p`. -/
theorem degree_loopTrack (p : Path x x) :
    degree φ (loopTrack p) = φ (FundamentalGroup.Concat.mk p) := by
  have h : ∀ {Y : Type} [TopologicalSpace Y] {y : Y} (m : Path.Homotopic.Quotient y y),
      ((Path.Homotopic.Quotient.refl y).trans m).trans (Path.Homotopic.Quotient.refl y).symm = m :=
    fun m => by
      rw [Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_refl,
        ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl]
  refine (congrArg (elem φ (P := (loopGraph p).toGGraph)) (h _)).trans ?_
  exact congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ))) (roundLoop.map_meridian p)

/-- The elements of the loops off the round loop commute, as they come from a circle. -/
theorem commute_elem {p : Path x x} {q : (loopGraph p).Point} (β β' : (loopGraph p).Detour q q) :
    Commute (elem φ β) (elem φ β') := by
  have hq : roundLoop.turn q.1 = 1 := roundLoop.eq_copy q.2 ▸ roundLoop.turn_copy
  have key : ∀ β : (loopGraph p).Detour q q, ∃ α : FundamentalGroup.Concat Circle 1,
      φ (.map (roundLoop.circleMap p) (roundLoop.circleMap_one p) α) = elem φ β := fun β => by
    obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
    refine ⟨.mk ((b.map roundLoop.turn.continuous).cast hq.symm hq.symm), ?_⟩
    rw [FundamentalGroup.Concat.map_mk]
    rfl
  obtain ⟨α, hα⟩ := key β
  obtain ⟨α', hα'⟩ := key β'
  rw [← hα, ← hα']
  have h : Commute α α' := MulOpposite.unop_injective ((Circle.fundamentalGroupEquiv 1).injective
    (by rw [MulOpposite.unop_mul, MulOpposite.unop_mul, map_mul, map_mul, mul_comm]))
  exact (h.map _).map φ

variable {φ} {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}

theorem nonempty_colouring_loopGraph {p : Path x x} {V : C}
    (hV : S.grading.component (φ (FundamentalGroup.Concat.mk p)) V) :
    Nonempty (Colouring S φ (loopGraph p).toGGraph) := by
  have hr : ∀ r : Fin (loopGraph p).graph.arcs, r = roundLoop.arc := fun r =>
    Subsingleton.elim (α := Fin 1) _ _
  let t : ∀ r, (loopGraph p).Track (loopPoint p) (.inl r) := fun r => hr r ▸ loopTrack p
  choose q σ using fun c => (loopGraph p).toGGraph.exists_track (.inr c)
  refine ⟨.ofSystem φ S (fun r => MappedGraph.image (t r)) (fun _ => V) (fun r => ?_)
    (fun c => MappedGraph.image (σ c).some) fun _ => 0⟩
  have h := MappedGraph.degree_eq φ (t r) (MappedGraph.image (t r))
  rw [quot_self, one_mul, inv_one, mul_one] at h
  obtain rfl := hr r
  rw [← h]
  exact degree_loopTrack φ p ▸ hV

end FurtherTheory.GraphHQFT

end
