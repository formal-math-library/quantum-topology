/-
The differential of a cube with switched crossings.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveCubeMaps
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveCubeTerms
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SplitCube

/-!
# Switched cubes

At a switched crossing of a cube the differential takes the step up.  The signs are those of the
thick edges before the crossing, as in the cube.  Among five crossings of a placed diagram this
gives a family over the outer choices, with the degrees and powers of `q` of a diagram switched at
those crossings.

* `KhovanovStudies.LasagnaBraid.TwoWayCube.edge`: the part of the differential at one crossing.
* `KhovanovStudies.LasagnaBraid.TwoWayCube.switchedDiff`: the differential.
* `KhovanovStudies.LasagnaBraid.switchedFamily`: the family of a placed cube switched at crossings.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidCorner GlFoam.BraidModel
open FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The sign of a step at a crossing: the parity of the thick edges at the crossings before it. -/
def cornerSign (i : Fin 3) (x : BraidCorner) : ℤ :=
  ∏ j, if j < i ∧ x.mask j = 1 then -1 else 1

namespace TwoWayCube

variable {R : Type} [CommRing R] {S : BraidCorner → Type} [∀ x, AddCommGroup (S x)]
  [∀ x, Module R (S x)] (K : TwoWayCube R S)

/-- The components of the differential at one crossing, which is switched if `up`. -/
def edgeEntry (i : Fin 3) (up : Bool) (x y : BraidCorner) : S x →ₗ[R] S y :=
  if up then (if h : IsDrop i y x then cornerSign i x • K.up h else 0)
  else (if h : IsDrop i x y then cornerSign i x • K.down h else 0)

/-- The part of the differential at one crossing. -/
def edge (i : Fin 3) (up : Bool) : (∀ x, S x) →ₗ[R] ∀ x, S x :=
  crossMap (K.edgeEntry i up)

/-- The differential of the cube switched at some crossings. -/
def switchedDiff (w : Fin 3 → Bool) : (∀ x, S x) →ₗ[R] ∀ x, S x :=
  ∑ i, K.edge i (w i)

end TwoWayCube

variable (P : Placed) (N : ℕ) (l : Bool) (o : Fin P.m → Fin 2)

/-- The corner spaces of a cube of a placed diagram. -/
abbrev PlacedSpace (x : BraidCorner) : Type :=
  CornerSpace P.uncoloured P.split (braidThree l) N ℤ o x

/-- The step up along an edge of a placed cube. -/
def placedUp {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y) :
    PlacedSpace P N l o y →ₗ[SymPoly N ℤ] PlacedSpace P N l o x :=
  riseMap N (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h).1
    (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h).2

/-- The homological degree of a corner of a switched cube. -/
def switchedHeight (w : Fin 3 → Bool) (x : BraidCorner) : ℤ :=
  -∑ i, (if w i then -1 else 1) * ((x.mask i : Fin 2) : ℤ)

/-- By how much the powers of `q` drop at a corner on switching. -/
def switchedShift (w : Fin 3 → Bool) (x : BraidCorner) : ℤ :=
  2 * ∑ i, if w i then (N : ℤ) - 1 + ((x.mask i : Fin 2) : ℤ) else 0

/-- **The family of a switched cube** of a placed diagram, whose two-way cubes are `K`. -/
def switchedFamily
    (K : ∀ o : Fin P.m → Fin 2, TwoWayCube (SymPoly N ℤ) (PlacedSpace P N l o))
    (w : Fin 3 → Bool) :
    StateFamily ℤ (SymPoly N ℤ)
      (CornerSpace P.uncoloured P.split (braidThree l) N ℤ) where
  deg := switchedHeight w
  part o x j :=
    (cubeFamily P.uncoloured P.split (braidThree l) N ℤ).part o x (j + switchedShift N w x)
  step := (cubeFamily P.uncoloured P.split (braidThree l) N ℤ).step
  diff o := (K o).switchedDiff w

end KhovanovStudies.LasagnaBraid

end
