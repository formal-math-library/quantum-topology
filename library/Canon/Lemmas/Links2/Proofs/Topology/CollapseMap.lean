/-
The collapse of a product neighbourhood around the circle and the Pontryagin–Thom collapse.
-/
import Canon.Lemmas.Topology.CircleCollapse
import Canon.Published2.CollapseMap

/-!
# Collapse maps to the circle

`Topology.collapseCircle σ e` collapses a product neighbourhood `F × ℝ` around the circle by a
profile `σ` of the line.  It is the collapse map of the neighbourhood to the line with the point at
infinity, followed by a map to the circle that depends only on `σ`.  For the profile that is the
identity on `[-1, 1]` it is the negative of the dual map of the bicollar.

## Main results

* `Published2.Links.CollapseMap.collapseCircle_eq_comp_framed`
* `Published2.Links.CollapseMap.collapseCircle_eq_neg_dual`
-/

open Real Set

namespace Published2.Links.CollapseMap

/-- The collapse around the circle factors through the collapse map of the neighbourhood. -/
theorem collapseCircle_eq_comp_framed {F N : Type*} (σ : ℝ → ℝ) (e : F × ℝ → N) :
    Topology.collapseCircle σ e =
      (fun t => t.elim (Circle.exp π) fun t => Circle.exp (π * σ t)) ∘
        Published2.CollapseMap.framed e :=
  funext fun y => (Function.apply_extend (g := fun p : F × ℝ => (p.2 : OnePoint ℝ))
    (fun t => t.elim (Circle.exp π) fun t => Circle.exp (π * σ t)) e (fun _ => .infty) y).symm

/-- Collapsed around the circle by the profile that is the identity on `[-1, 1]`, a bicollar gives
the negative of its dual map. -/
theorem collapseCircle_eq_neg_dual {F N : Type*} [TopologicalSpace F] [TopologicalSpace N]
    {f : C(F, N)} (B : f.Bicollar) :
    Topology.collapseCircle (fun t => max (-1) (min t 1)) B.toFun =
      -Published2.CollapseMap.dual B := by
  funext y
  refine Eq.trans ?_ (Function.apply_extend (fun z : Circle => -z) _ _ y).symm
  refine congrArg₂ (fun a b => Function.extend B.toFun a b y) (funext fun p => ?_)
    (funext fun _ => ?_)
  · simp
  · exact Circle.ext (by simp)

end Published2.Links.CollapseMap
