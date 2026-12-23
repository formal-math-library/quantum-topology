/-
Gluing classes of oriented families of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Sections

/-!
# Gluing classes of oriented families

## Main results

* `FurtherNotions.OpenClosedModuli.OrientedFamily.comp_cls`, `union_cls`, `strip_eq`
-/

open CategoryTheory ChainFactorization Simplicial StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli.OrientedFamily

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L} {n : ℕ}

theorem comp_cls {x : OrientedFamily α β n} {y : OrientedFamily β γ n} {z : OrientedFamily α γ n}
    (h : x.IsComposite y z) : ((surfaceCategory L).comp α β γ).toFun n y.cls x.cls = z.cls :=
  (surfaceSystem L).comp_cls h

theorem union_cls {x : OrientedFamily α α' n} {y : OrientedFamily β β' n}
    {z : OrientedFamily (α.union β) (α'.union β') n} (h : x.IsUnion y z) :
    ((surfaceCategory L).union α α' β β').toFun n x.cls y.cls = z.cls :=
  (surfaceSystem L).union_cls h

theorem strip_eq {e : BoundaryIso α β} {x : OrientedFamily α β n} (h : IsThin e x) :
    (surfaceCategory L).strip n e = x.cls :=
  (surfaceSystem L).strip_eq h

end FurtherNotions.OpenClosedModuli.OrientedFamily
