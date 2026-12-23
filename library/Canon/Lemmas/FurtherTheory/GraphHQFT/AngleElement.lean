/-
Elements of paths off a graph that are given by an angle.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.AngleLoop
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfSystem

/-!
# Elements of paths by way of an angle

The complement of a graph is mapped to the target by way of an angle.

## Main results

* `FurtherTheory.GraphHQFT.MappedGraph.elem_of_rises`: the element of two paths whose ends differ by
  a full turn.
-/

open scoped Real

universe v' w'

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace MappedGraph

open GGraph (elem)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : MappedGraph X x} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) (p : Path x x) {α : C(↥P.graph.supportᶜ, Real.Angle)}
  {q : P.Point} {w : ↥P.graph.supportᶜ} {γ δ : Path q.1 w} {a b : ℝ}

/-- **Two paths whose angles differ by a full turn at the end** differ by the given loop. -/
theorem elem_of_rises (hα : ∀ w, P.map w = angleLoop p (α w)) (hq : α q.1 ∈ restAngles)
    (hγ : Rises α γ a (b + 2 * π)) (hδ : Rises α δ a b) :
    elem φ (p := q) (q := q) (.trans (.mk γ) (.symm (.mk δ))) = φ (.mk p) := by
  have h : P.map q.1 = x := P.map_basepoint q.1 q.2
  have hδ' : Rises α δ (a + 2 * π) (b + 2 * π) := by simpa using hδ.add 1
  refine (elem_eq φ _).trans (congrArg (fun q => φ (.op (FundamentalGroup.fromPath q))) ?_)
  exact Quotient.sound (homotopic_of_rises p (hγ.trans hδ'.symm) hq
    (q := ((γ.trans δ.symm).map P.map.continuous).cast h.symm h.symm) fun s => hα _)

/-- Two paths along which the angle rises to the same number differ by the neutral element. -/
theorem elem_eq_one_of_rises (hα : ∀ w, P.map w = angleLoop p (α w)) (hγ : Rises α γ a b)
    (hδ : Rises α δ a b) :
    elem φ (p := q) (q := q) (.trans (.mk γ) (.symm (.mk δ))) = 1 := by
  have h : P.map q.1 = x := P.map_basepoint q.1 q.2
  refine (elem_eq φ _).trans (Eq.trans
    (congrArg (fun q => φ (.op (FundamentalGroup.fromPath q))) ?_) (map_one φ))
  exact Quotient.sound (homotopic_refl_of_rises p (hγ.trans hδ.symm)
    (q := ((γ.trans δ.symm).map P.map.continuous).cast h.symm h.symm) fun s => hα _)

end MappedGraph

end FurtherTheory.GraphHQFT
