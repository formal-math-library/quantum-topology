/-
The knots of one bridge braids on the surface of genus two.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.Setting
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.BraidSeam
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Framing
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.SideOneSurjective
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.SideTwo

/-!
# The family of one bridge braids

The knot of a braid with braid data lies on the surface of the great circle with one tunnel and
has the facts from which its surface slope surgery is recognised.

## Main results

* `FloerLinks.Greene.SolidTorusBraid.isSurfaceKnot_braidKnot`: the surface knot of a braid.
* `FloerLinks.Greene.SolidTorusBraid.exists_isSurfaceKnot_of_isBraidData`: its existence.
-/

open Set Manifold3 Manifold3.TunnelOne
open scoped Manifold

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

variable {w : ℕ} {a : ℤ} {n : ℕ}

/-- **The knot of a braid is a surface knot** with slope the surface slope and class the winding. -/
theorem isSurfaceKnot_braidKnot (h : IsBraidData w a n) :
    IsSurfaceKnot sideOne sideTwo (braidKnot h.pos h.period_pos a) (surfaceSlope w a n).natAbs
      w where
  splitting := isSmoothHeegaardSplitting_sides
  mem_frontier := braidKnot_mem_frontier h.pos h.period_pos
  primitive_fst := isPrimitiveCurve_braidKnot_fst h.pos h.period_pos
  primitive_snd := isPrimitiveCurve_sideTwo h
  surjective_fst := surjective_sideOne h
  surjective_snd := surjective_sideTwo h
  framing := framing_braidKnot h.pos h.period_pos
  core := core_braidKnot h.pos h.period_pos

/-- Every braid gives a surface knot with slope `p` and class the winding. -/
theorem exists_isSurfaceKnot_of_isBraidData {p : ℕ} (h : IsBraidData w a n)
    (hp : (surfaceSlope w a n).natAbs = p) :
    ∃ k : Knot.Link (𝓡 3) S3 1, IsSurfaceKnot sideOne sideTwo k p w :=
  ⟨_, hp ▸ isSurfaceKnot_braidKnot h⟩

end FloerLinks.Greene.SolidTorusBraid

end
