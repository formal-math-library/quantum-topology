/-
Curves of ribbons that run through the feet of 1-handles.
-/
import Canon.RibbonGraph.Graph
import Mathlib.Data.Real.Basic

/-!
# Curves through the feet of 1-handles

In the picture of a link that runs over 1-handles, the two feet of a handle are two coupons, and a
strand that ends at one of them goes on at the other one.  So a component of the link is a curve of
several ribbons, which run from foot to foot.

## Main definitions

* `FurtherNotions.KirbyRoute.Route`: curves of ribbons that run through the feet of 1-handles.
-/

namespace FurtherNotions.KirbyRoute

/-- Ribbons of a ribbon graph that are run one after the other, through the feet of `N` 1-handles.
A ribbon that runs into a foot is followed by the ribbon that comes out of the other foot.  The
curve starts and ends at other coupons, in one or several pieces. -/
structure Route (Γ : RibbonGraphB) (N : ℕ) where
  /-- The coupons of the two feet of a handle. -/
  foot : Fin N × Bool → Fin Γ.coupons
  foot_injective : Function.Injective foot
  /-- The leg of the second foot that belongs to a leg of the first foot of a handle. -/
  through : Fin Γ.ribbons × Bool → Fin Γ.ribbons × Bool
  legs_foot (j : Fin N) (top : Bool) :
    Γ.legs (foot (j, true)) top = ((Γ.legs (foot (j, false)) top).map through).reverse
  /-- The ribbons of the curve. -/
  arcs : Set (Fin Γ.ribbons)
  exists_mem_legs (r : Fin Γ.ribbons) (hr : r ∈ arcs) (e : Bool) : ∃ c top, (r, e) ∈ Γ.legs c top
  mem_arcs_iff (j : Fin N) (top : Bool) (b : Fin Γ.ribbons × Bool)
    (hb : b ∈ Γ.legs (foot (j, false)) top) : (through b).1 ∈ arcs ↔ b.1 ∈ arcs
  /-- The order in which the ribbons are run. -/
  rank : Fin Γ.ribbons → ℝ
  rank_lt_rank (j : Fin N) (top : Bool) (b : Fin Γ.ribbons × Bool)
    (hb : b ∈ Γ.legs (foot (j, false)) top) (hr : b.1 ∈ arcs) :
    b.2 = Γ.dir b.1 ∧ (through b).2 = !Γ.dir (through b).1 ∧ rank b.1 < rank (through b).1 ∨
      b.2 = !Γ.dir b.1 ∧ (through b).2 = Γ.dir (through b).1 ∧ rank (through b).1 < rank b.1

end FurtherNotions.KirbyRoute
