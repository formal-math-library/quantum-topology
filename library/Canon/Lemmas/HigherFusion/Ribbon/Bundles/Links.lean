import Canon.Lemmas.HigherFusion.Ribbon.Bundles.PullBack

/-!
# Constructible bundles whose link maps are constructible bundles

The link of a stratum in a constructible bundle over the simplex leads to the product of this
stratum with the link in the simplex.  In the unzips this is a link map together with the
parameters.  Its target has as strata the walls and their complement over every open face of the
simplex, and over each of them the link map is a fibre bundle.  The links of the walls in the source
consist of the ends of the fibres over them, and ask for nothing more.

The condition concerns the single members of a family.  The total space does not see the lengths of
the arcs that rest over a wall, so they may shrink to points in a family.

## Main definitions

* `HigherFusion.FramedFamily.fibres`: the family of the fibres of a map.
* `HigherFusion.ConstructibleBundle.HasConstructibleLinks`: this condition on the link maps of all
  members of a family of constructible bundles.
-/

open Set

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

variable {P Q Q' : ParameterSpace} {n : ℕ}

namespace FramedFamily

/-- The fibres of a map from the family `W` to `ℝ^N`, as a family over the points of `ℝ^N` with a
parameter. -/
abbrev fibres (W : FramedFamily Q) {N : ℕ} (f : Q.Points W.dim → Fin N → ℝ) :
    FramedFamily ((cube N).prod Q) where
  dim := W.dim
  space := {x | (x.1, x.2.2) ∈ W.space ∧ f (x.1, x.2.2) = x.2.1}
  wall := {x | (x.1, x.2.2) ∈ W.wall ∧ f (x.1, x.2.2) = x.2.1}
  frame x := W.frame (x.1, x.2.2)

/-- Over the parameters in the set `C` the map `f` from the family `W` to the family `W'`, over the
map `ρ` of the parameters, is a fibre bundle over the walls and over their complement. -/
def IsConstructibleMap (W : FramedFamily Q) (W' : FramedFamily Q') (ρ : Q.Point → Q'.Point)
    (C : Set Q.Point) (f : Q.Points W.dim → Fin W'.dim → ℝ) : Prop :=
  (W.fibres f).IsFibreBundle {z | (z.1, ρ z.2) ∈ W'.wall ∧ z.2 ∈ C} ∧
    (W.fibres f).IsFibreBundle {z | (z.1, ρ z.2) ∈ W'.space \ W'.wall ∧ z.2 ∈ C}

end FramedFamily

/-- The link maps of every member `p` of a family of constructible bundles are constructible
bundles: they are fibre bundles over the walls and over their complement, over every open face of
the cube.  Such a face consists of the points whose coordinates vanish exactly in the set `Z`.

To ask this of the whole family at once (`HigherFusion.Cell.not_isConstructibleMap_thinSlide`) would
exclude families whose total space is constant (`HigherFusion.Cell.exists_homeomorph_thinSlide`). -/
def ConstructibleBundle.HasConstructibleLinks (X : ConstructibleBundle P n) : Prop :=
  ∀ (i j : Fin (n + 1)) (h : i ≤ j) (p : P.Point) (Z : Set (Fin j)),
    (X.unzip j).IsConstructibleMap (X.unzip i) (Prod.map id (lower h))
      {b | b.1 = p ∧ b.2 ∈ face i j ∧ ∀ k, b.2 k = 0 ↔ k ∈ Z} (X.link i j h)

end HigherFusion

end
