/-
The link of closed curves with nowhere tangent fields is the underlying link of a framed link.
-/
import Canon.Lemmas.Homfly.Writhe.Lift
import Canon.Lemmas.Links2.Proofs.Knot.FramedWrithe

/-!
# The link of framed closed curves

The proofs about the writhe use disjoint closed curves of period `1` with nowhere tangent fields,
which are the official framed links run with `2π` times the speed, and make a link of the curves.
It is the underlying link of the framed link.

## Main results

* `Published2.Links.FramedWrithe.link_eq_toLink`: for the framed link of given curves and fields.
* `Published2.Links.FramedWrithe.link_isFramed`: for an arbitrary framed link.
-/

noncomputable section

namespace Published2.Links.FramedWrithe

open Homfly.Writhe
open scoped Real

variable {n : ℕ}

/-- **The link of framed curves.**  Let `c` be disjoint closed curves of period `1` with nowhere
tangent fields, and let `L` be the official framed link whose components are these curves, run with
`2π` times the speed.  The link that the proofs make of the curves is the underlying link of `L`. -/
theorem link_eq_toLink {c v : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsFramed c v)
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hL : quick L.toFun = c) :
    h.link = L.toLink := by
  subst hL
  refine Knot.Link.ext fun i t => congrArg (L.toFun i) ?_
  field_simp

/-- The link that the proofs make of the components of an official framed link, run with `2π` times
the speed, is the underlying link. -/
theorem link_isFramed (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    (isFramed L).link = L.toLink :=
  link_eq_toLink _ rfl

end Published2.Links.FramedWrithe
