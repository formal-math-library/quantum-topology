/-
The values of relative 2-handlebodies.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.FrontStraight
import Canon.Lemmas.FurtherNotions.KirbyValue.LinkPositions
import Canon.Lemmas.FurtherNotions.KirbyValue.Value

/-!
# The values of relative 2-handlebodies

The value of a family of bands in the front boundary of 1-handles is computed after an isotopy of
the attaching maps which makes the 1-handles upright and the bands straight.  The values of a
relative 2-handlebody are those of the families of bands that sweep out its framed link.  By
definition they do not change under isotopies of the attaching maps.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Position.HasVal`: the value of band germs in the front boundary.
* `FurtherNotions.RelativeHandlebody.Handlebody.HasVal`: the value of a relative 2-handlebody.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.HasVal.of_eqvGen`: isotopic relative 2-handlebodies have
  the same values.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t n : ℕ}

namespace Position

/-- The band germs of `x` are straight at the radius `c`, and the 1-handles are upright. -/
structure IsStraightAt (x : Position s t n) (c : ℝ) : Prop where
  mem_Ioo : c ∈ Ioo (1 / 2 : ℝ) 2
  isUpright : ∀ φ ∈ x.base.handles, IsUpright φ
  isStraightUp : x.base.IsStraightUp x.germ c

/-- **The value of band germs** in the front boundary of 1-handles is computed after an isotopy of
the attaching maps which makes the 1-handles upright and the band germs straight. -/
def HasVal (x : Position s t n) (a : Combination s t) : Prop :=
  ∃ (y : Position s t n) (c : ℝ), Relation.EqvGen Move x y ∧ y.IsStraightAt c ∧
    y.base.HasValue (cutRadius fun _ => c) y.germ a

/-- Band germs that are related by isotopies of the attaching maps have the same values. -/
theorem HasVal.of_eqvGen {x y : Position s t n} {a : Combination s t} (hx : x.HasVal a)
    (h : Relation.EqvGen Move x y) : y.HasVal a := by
  obtain ⟨z, c, hxz, hz⟩ := hx
  exact ⟨z, c, h.symm.trans _ _ _ hxz, hz⟩

end Position

namespace Handlebody

variable {W W' : Handlebody s t} {a : Combination s t}

/-- **The value of a relative 2-handlebody** is the value of a family of bands that sweeps out its
framed link. -/
def HasVal (W : Handlebody s t) (a : Combination s t) : Prop :=
  ∃ (n : ℕ) (g : Fin n → ℝ × ℝ → W.region.Front) (hg : W.IsSweptBy g), hg.position.HasVal a

/-- **Isotopic relative 2-handlebodies have the same values.** -/
theorem HasVal.of_eqvGen (hW : W.HasVal a) (h : Relation.EqvGen IsIsotopic W W') : W'.HasVal a := by
  obtain ⟨n, g, hg, ha⟩ := hW
  obtain ⟨g', hg', h'⟩ := exists_position_of_eqvGen h hg
  exact ⟨n, g', hg', ha.of_eqvGen h'⟩

end Handlebody

end FurtherNotions.RelativeHandlebody

end
