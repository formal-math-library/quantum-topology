/-
Grids of intervals and the boxes they cut out, in the proofs and officially.
-/
import Canon.Geometry.Manifold.Bordism.Interval
import Canon.Other.Proofs.HigherCategory.Bordism.Interval

/-!
# Grids of intervals and their boxes

A simplex of the space of ordered intervals is a structure of end points in the proofs, and
officially a continuous map from the topological simplex to the space of ordered intervals.  The
two are the same data, with the same changes of index and of parameter, and the open box that a
grid cuts out at a point of the simplex is the official box of its value there.

## Main results

* `Published2.Links.HigherBordism.intervalFamilyEquiv`: the bijection of the two types of families.
* `Published2.Links.HigherBordism.intervalFamilyEquiv_reindex`: changes of index and of parameter.
* `Published2.Links.HigherBordism.mem_box_iff`: the box of a grid.
-/

open Set CategoryTheory

noncomputable section

namespace Published2.Links.HigherBordism

open Canon (TopologicalSimplex)
open Canon.Bordism (IntervalFamily IntervalGrid)

variable {k l : ℕ}

/-- A family of ordered intervals of the proofs is a continuous map from the topological simplex to
the official space of ordered intervals. -/
def intervalFamilyEquiv :
    IntervalFamily k l ≃ C(TopologicalSimplex l, _root_.Bordism.OrderedIntervals k) where
  toFun I :=
    { toFun s := ⟨fun j => (I.lo j s, I.hi j s), fun j => I.lo_lt_hi j s, I.monotone_lo s,
        I.monotone_hi s⟩
      continuous_toFun := (continuous_pi fun j =>
        (I.continuous_lo j).prodMk (I.continuous_hi j)).subtype_mk _ }
  invFun f :=
    { lo j s := ((f s).1 j).1
      hi j s := ((f s).1 j).2
      continuous_lo j := continuous_fst.comp ((continuous_apply j).comp
        (continuous_subtype_val.comp f.continuous))
      continuous_hi j := continuous_snd.comp ((continuous_apply j).comp
        (continuous_subtype_val.comp f.continuous))
      lo_lt_hi j s := (f s).2.1 j
      monotone_lo s := (f s).2.2.1
      monotone_hi s := (f s).2.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection of the families respects the change of the index of the intervals by a monotone
map and of the parameter by a map of simplices. -/
theorem intervalFamilyEquiv_reindex {k' : ℕ} {a b : SimplexCategory} (I : IntervalFamily k b.len)
    (g : Fin (k' + 1) →o Fin (k + 1)) (f : a ⟶ b) :
    intervalFamilyEquiv (I.reindex g f) =
      (_root_.Bordism.OrderedIntervals.reindex g).comp
        ((intervalFamilyEquiv I).comp (TopologicalSimplex.map f)) :=
  rfl

/-- **The box of a grid.**  For every grid of intervals over a simplex, of any number of directions,
the pair of a time `t` and a parameter `s` lies in the box of the proofs exactly when `t` lies in
the official box of the value of the grid at `s`. -/
theorem mem_box_iff {n : ℕ} {k : Fin n → ℕ} (I : IntervalGrid k l)
    (t : Fin n → ℝ) (s : TopologicalSimplex l) :
    (t, s) ∈ I.box ↔ t ∈ _root_.Bordism.boxSet fun i => intervalFamilyEquiv (I i) s :=
  mem_univ_pi.symm

end Published2.Links.HigherBordism
