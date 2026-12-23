/-
The 2-category of all enhanced sl2 webs and foams.
-/
import Canon.Bicategory.Presented.Graded
import Canon.Lemmas.FoamCategories.InducedLinear
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Existence
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepRing

/-!
# All enhanced `sl_2` webs and foams

The webs of the source are oriented plane graphs with edges labelled `1` and `2`, drawn between two
sequences of labels; cups, caps and circles in both directions are among them. Here such a web is
drawn on the bricks of the plane (`GlFoam.Brick`) and given by heights: an edge runs where two
neighbouring bricks have different heights, and its label and direction are their difference. The
heights in one row of bricks are a *level*. A web is read level by level, and a letter is a finite
change of heights from one level to the next, so webs are composed by writing them one after the
other.

A foam between two webs is drawn as a sequence of elementary foams:

* a membrane, at which the height of one brick changes by `1` or `2`: so edges move, saddles, cups
  and caps are made, circles appear and vanish, and edges labelled `2` open and close;
* a dot on an edge labelled `1`;
* a level that is repeated, and one that no longer is, which only stretches the web;
* the closed sphere with three dots.

Two combinations of foams are equal if they evaluate equally however they are closed off, which is
the relation of Blanchet's universal construction. This is read on the colourings of the webs, as
for ladders (`FoamCat.Sl2.LocalRelation`): a colouring is a pair of heights, one for each of the two
pigments, and elementary foams act by the weights of Robert and Wagner's formula at the variables
`X` and `-X`.

The signs are those of webs that run from right to left, drawn with the left side of a brick behind
its right side: as for ladders, the uprights are numbered from the back, the mirror image of the
source. A dot has degree `2`, so degrees are minus those of Lauda, Queffelec and Rose.

* `FoamCat.Sl2.AllWebs.Row`, `FoamCat.Sl2.AllWebs.Piece`, `FoamCat.Sl2.AllWebs.Gen`: letters and
  elementary foams.
* `FoamCat.Sl2.AllWebs.evaluation`: the evaluation on colourings.
* `FoamCat.Sl2.AllWebs.relations`: the relations.
* `FoamCat.Sl2.AllWebs.Levels`: the 2-category between all levels.
* `FoamCat.Sl2.AllWebs`: the full sub-2-category on the sequences of labels and a zero object.
-/

open CategoryTheory PresentedBicategory GlFoam.Brick
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2.AllWebs

/-! ### Webs -/

/-- The heights on a row of bricks. -/
abbrev Level : Type := ℤ → ℤ

/-- The changes of the heights from one level to the next: the labels of the edges in between. -/
abbrev Row : Type := ℤ →₀ ℤ

/-- The level `h` can be followed by the one whose heights differ by `r`: all edges at the new level
and between the two levels are labelled at most `2`. The brick `i` of a level has the bricks `i` and
`i + 1` of the next one as neighbours. -/
def IsRow (r : Row) (h : Level) : Prop := ∀ i,
  (h i + r i - (h (i - 1) + r (i - 1))).natAbs ≤ 2 ∧ (r i).natAbs ≤ 2 ∧
    (h (i + 1) + r (i + 1) - h i).natAbs ≤ 2

open Classical in
/-- The level after a row, or the zero object `none` if there would be other labels. -/
def Row.act (r : Row) : Option Level → Option Level
  | none => none
  | some h => if IsRow r h then some fun i => h i + r i else none

/-! ### Elementary foams -/

/-- The elementary foams from one web to another one; the indices are the rows below and above the
foam, the last one being the lowest row. -/
inductive Piece : List Row → List Row → Type
  /-- The sphere with three dots. -/
  | sphere : Piece [] []
  /-- A dot on the edge between the bricks `i - 1` and `i` of a level. -/
  | dot (i : ℤ) : Piece [] []
  /-- A dot on an edge between the brick `i` of a level and the next level: the edge at the brick
  `i` there, or at the brick `i + 1` if `t` is `true`. -/
  | rowDot (r : Row) (i : ℤ) (t : Bool) : Piece [r] [r]
  /-- A level is repeated. -/
  | stretch : Piece [] [0]
  /-- A level is no longer repeated. -/
  | shrink : Piece [0] []
  /-- A membrane at the brick `i` of the level between two rows, whose height changes by `c`. -/
  | membrane (r' r : Row) (i c : ℤ) : Piece [r', r] [r' - single i c, r + single i c]

/-- Whether an elementary foam exists over the level `h`: the webs below and above it have labels at
most `2`, dots are on edges labelled `1`, and membranes are labelled `1` or `2`. -/
def Piece.IsFoam {s t : List Row} (p : Piece s t) (h : Level) : Prop :=
  (wordAct Row.act s (some h)).isSome ∧
    wordAct Row.act s (some h) = wordAct Row.act t (some h) ∧
    match p with
    | .sphere => True
    | .dot i => (h i - h (i - 1)).natAbs = 1
    | .rowDot r i false => (r i).natAbs = 1
    | .rowDot r i true => (h (i + 1) + r (i + 1) - h i).natAbs = 1
    | .stretch => True
    | .shrink => True
    | .membrane _ _ _ c => c.natAbs = 1 ∨ c.natAbs = 2

/-- The elementary foams over all levels. -/
def Gen : Type := {g : Level × Σ s t, Piece s t // g.2.2.2.IsFoam g.1}

/-- The level below an elementary foam. -/
def Gen.reg (g : Gen) : Option Level := some g.1.1

/-- The web from which an elementary foam goes. -/
def Gen.dom (g : Gen) : List Row := g.1.2.1

/-- The web to which an elementary foam goes. -/
def Gen.cod (g : Gen) : List Row := g.1.2.2.1

/-- The heights at the six neighbours of the brick `i` of the level `b`, where `a` is the next level
and `c` the one before. -/
def ring (a b c : Level) (i : ℤ) : Fin 6 → ℤ :=
  ![a i, a (i + 1), b (i + 1), c i, c (i - 1), b (i - 1)]

/-- The degree of an elementary foam over the level `h`: `4` for the sphere with three dots, `2` for
a dot, and for a membrane labelled `1` half the number of edges labelled `1` that reach its brick,
less one. -/
def Piece.degree {s t : List Row} : Piece s t → Level → ℤ
  | .sphere, _ => 4
  | .dot _, _ => 2
  | .rowDot _ _ _, _ => 2
  | .stretch, _ => 0
  | .shrink, _ => 0
  | .membrane r' r i c, h =>
    let R := ring (fun j => h j + r j + r' j) (fun j => h j + r j) h i
    if c.natAbs = 1 then
      ((Finset.univ.filter fun k => Odd (R k - R (k - 1))).card / 2 : ℕ) - 1
    else 0

/-- The degree of an elementary foam. -/
def Gen.degree (g : Gen) : ℤ := g.1.2.2.2.degree g.1.1

/-- The combinations of diagrams of elementary foams with coefficients in `k`. -/
abbrev Cell (k : Type := ℤ) [CommRing k] : Type := PreCell k Row Gen

/-- The elementary foam `p` with the rows `u` above and `v` below, seen from `x`; it is zero if
there is no such foam. -/
def foamCell (x : Option Level) (u : List Row) {s t : List Row} (p : Piece s t) (v : List Row)
    (k : Type := ℤ) [CommRing k] : Cell k :=
  open Classical in
  match wordAct Row.act v x with
  | none => 0
  | some h => if hp : p.IsFoam h then FreeAlgebra.ι k (u, ⟨(h, ⟨s, t, p⟩), hp⟩, v) else 0

/-! ### Evaluation -/

/-- The heights of the two pigments on a row of bricks. -/
abbrev Pair : Type := Fin 2 → Level

/-- Across an edge where the height changes by `c` the height of a pigment changes by `x`: it does
not change, or it changes by one in the direction of the edge. -/
def Follows (x c : ℤ) : Prop := x = 0 ∨ x = c.sign

/-- The pair `b` colours its sum: an edge has as many pigments as its label says. -/
def IsColouring (b : Pair) : Prop :=
  ∀ p i, Follows (b p i - b p (i - 1)) (∑ q, b q i - ∑ q, b q (i - 1))

/-- The pair `a` can be on the level after that of the pair `b`. -/
def IsNext (a b : Pair) : Prop := IsColouring a ∧ ∀ p i,
  Follows (a p i - b p i) (∑ q, a q i - ∑ q, b q i) ∧
    Follows (a p (i + 1) - b p i) (∑ q, a q (i + 1) - ∑ q, b q i)

/-- The pair `b` is a colouring of a level. Far on the left its heights are zero. -/
def fits (x : Option Level) (b : Pair) : Prop :=
  x = some (fun i => ∑ p, b p i) ∧ IsColouring b ∧ ∃ n, ∀ i < n, ∀ p, b p i = 0

/-- The pairs `a` above and `b` below a row. -/
def rowStep (r : Row) (a b : Pair) : Prop :=
  (∀ i, ∑ p, a p i = ∑ p, b p i + r i) ∧ IsNext a b

/-- The pair `b` after the heights of the pigments in `S` have changed by `ε` at the brick `i`. -/
def raise (b : Pair) (i ε : ℤ) (S : Finset (Fin 2)) : Pair :=
  fun p j => b p j + if p ∈ S ∧ j = i then ε else 0

variable {K : Type*} [Field K] (x : Fin 2 → K)

/-- The weight of a membrane at the brick `i` of a level, where the pair changes from `b` to `b'`
between `a` on the next level and `c` on the one before: the value of
`GlFoam.Brick.stepWeight`. -/
def weight (a b b' c : Pair) (i : ℤ) : K :=
  let R := fun p => ring (a p) (b p) (c p) i
  (-1) ^ (ringTurn (R 0) (b 0 i) (b' 0 i) +
      ringEuler (R 0) (R 1) (b 0 i) (b 1 i) (b' 0 i) (b' 1 i)) *
    (x 0 - x 1) ^ (-ringTurn (fun k => R 0 k - R 1 k) (b 0 i - b 1 i) (b' 0 i - b' 1 i))

open Classical in
/-- The value of an elementary foam on the pairs of the levels of its lower web, listed from the top
down: the combination of the pairs of its upper web, each with its factor. A dot is the variable of
its pigment with the sign changed, as for ladders. -/
def value {s t : List Row} : Piece s t → List Pair → (List Pair →₀ K)
  | .sphere, s => single s (x 0 ^ 2)
  | .dot i, [b] => single [b] (-∑ p, if b p i = b p (i - 1) then 0 else x p)
  | .rowDot _ i t, [a, b] =>
      single [a, b] (-∑ p, if a p (if t then i + 1 else i) = b p i then 0 else x p)
  | .stretch, [b] => single [b, b] 1
  | .shrink, [_, b] => single [b] 1
  | .membrane _ _ i c, [a, b, d] => ∑ S : Finset (Fin 2),
      if S.card = c.natAbs ∧ IsNext a (raise b i c.sign S) ∧ IsNext (raise b i c.sign S) d then
        single [a, raise b i c.sign S, d] (weight x a b (raise b i c.sign S) d i) else 0
  | _, _ => 0

/-- The evaluation of a combination of foams on the combinations of colourings of a web. -/
def evaluation (c : Cell) : Module.End K (List Pair →₀ K) :=
  pathOp ℤ (fun g : Gen => value x g.1.2.2.2) c

/-- The variables of the two pigments, one the negative of the other. -/
def oppositeVars : Fin 2 → RatFunc ℚ := ![RatFunc.X, -RatFunc.X]

/-! ### The 2-category -/

/-- The relations of foams from the web `u` to the web `v` over the level `x`: the combinations of
one degree with integral coefficients, read over `k`, that evaluate to zero on every colouring of
`u`, and the sphere with three dots if `Z` holds. Each member `ρ` stands for `ρ = 0`. -/
def relations (Z : Prop) {k : Type} [CommRing k] (x : Option Level) (u v : List Row) :
    Set (Cell k) :=
  {ρ | (∃ σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod x u v,
      (∃ d, σ ∈ PreCell.homogeneousPart ℤ Gen.degree d) ∧
      (∀ s, IsPath fits rowStep x u s → evaluation oppositeVars σ (single s 1) = 0) ∧
      FurtherTheory.PresentedBaseChange.toRing k σ = ρ) ∨
    (Z ∧ u = [] ∧ v = [] ∧ ρ = foamCell x [] .sphere [] k)}

/-- The 2-category of webs and foams between all levels. -/
abbrev Levels (Z : Prop) (k : Type) [CommRing k] : Type :=
  PresentedBicategory k Row.act Gen.reg Gen.dom Gen.cod (relations Z)

/-- The level of a sequence of labels: the upright `s` has the brick `s` on its left. -/
def labelLevel {m : ℕ} (ℓ : Labels m) : Level := fun i => labelSum ℓ i.toNat

end AllWebs

/-- **The 2-category of all enhanced `sl_2` webs and foams** with `k`-linear combinations of foams.
The objects are the sequences of labels `0`, `1`, `2` of `m` uprights, and a zero object; the
1-morphisms are the webs between them, read level by level; the 2-morphisms are the combinations of
foams in space up to the relation of Blanchet's universal construction. If `Z` holds the sphere with
three dots is zero, and with it exactly its multiples (`FoamCat.Sl2.AllWebs.exists_sphere_mul`).

* The web of every 1-morphism is drawn with straight segments between two sequences of labels
  (`FoamCat.Sl2.isWebBetween_brickSegments`), and every web drawn so is the web of a 1-morphism, up
  to a homeomorphism of the plane that fixes all points far above and below
  (`FoamCat.Sl2.ThickSegments.IsWebBetween.exists_isCarried_hom`). This 1-morphism is unique up to
  isomorphism (`FoamCat.Sl2.AllWebs.exists_iso_of_isCarried`).
* Over `ℤ` the combinations of foams in space are sent onto the 2-morphisms, and a combination is
  sent to zero exactly when it evaluates to zero however it is closed off:
  `FoamCat.Sl2.AllWebs.exists_surjective_isClassOf`. Isotopic foams are the same 2-morphism
  (`FoamCat.Sl2.AllWebs.isClassOf_iff_of_ambientlyHomeomorphic`). One foam on top of another is the
  composite of their 2-morphisms (`FoamCat.Sl2.AllWebs.exists_isClassOf_comp`), and a foam beside
  further webs is the whiskered 2-morphism (`FoamCat.Sl2.AllWebs.exists_isClassOf_whisker`). Over
  another ring the scalars are extended: `FoamCat.Sl2.AllWebs.exists_isBaseChange_hom`.
* The 2-morphism of a foam has the degree of the foam
  (`FoamCat.Sl2.AllWebs.existsUnique_isClassOf`). When the foam is closed off by identities, this is
  minus the Euler characteristic of the surface that is left when the facets labelled `2` are
  deleted, plus `2` for every dot (`GlFoam.DecoratedFoam.degree_two`).
* The source takes its relations from the universal construction, and draws local relations that
  describe them too. These hold (`FoamCat.Sl2.AllWebs.neckCutting_one` and those beside it). For
  ladders they give all relations (`FoamCat.Sl2.localRelation_iff_listed`), and thereby they decide
  which foams between any webs are zero
  (`FoamCat.Sl2.AllWebs.eq_zero_iff_mem_ideal_listedRelations`).

These are single webs and foams of every degree. The 2-category with formal direct sums of shifted
webs and foams of degree zero is `Bicategory.FormalSums (Bicategory.Shifted (AllWebs m Z k))`; the
ladders are enough for it, by `FoamCat.Sl2.Foam.isBiequivalence_toWebs`. -/
abbrev AllWebs (m : ℕ) (Z : Prop) (k : Type) [CommRing k] : Type :=
  Bicategory.InducedBicategory (AllWebs.Levels Z k) fun x : Option (Labels m) =>
    PresentedBicategory.mk (x.map AllWebs.labelLevel)

end FoamCat.Sl2
