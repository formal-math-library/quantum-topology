/-
The list of local relations of sl2 foams, between ladders.
-/
import Canon.FoamCategories.Sl2.Foam

/-!
# The listed local relations of foams

Lauda, Queffelec and Rose take foams up to isotopy and a list of local relations. A facet of a foam
between ladders is swept by uprights and rungs, so the relations are written here for the uprights
and rungs that bound them, with the pages that draw them. One of them is an isotopy between ladders
that `FoamCat.Sl2.IsotopyRelation` does not name: the square.

* `FoamCat.Sl2.ListedRelation`: the list.
* `FoamCat.Sl2.listedRelations`: the list, isotopies, and the vanishing of the zero object.
* `FoamCat.Sl2.sideways`: the composite that occurs in the square.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} (x : Option (Labels m))

/-- The sideways move of opposite rungs at one node, from `a` after its opposite to the opposite
after `a`: a creation on the left, closing and opening in the middle, an annihilation on the
right. -/
def sideways (a : Step m) : Cell m :=
  foamCell x [] (.create a.reverse) [.single a, .single a.reverse] *
    mergeSplit x [.single a.reverse] a [.single a.reverse] *
    foamCell x [.single a.reverse, .single a] (.annihilate a) []

/-- The list of local relations between ladders, seen from the labels `x`; each member `ρ` stands
for `ρ = 0`. -/
inductive ListedRelation : List (Rung m) → List (Rung m) → Cell m → Prop
  /-- Two dots on a facet labelled `1` are the sphere with three dots (pp. 48 and 67). -/
  | two_dots (j : Fin m) (ℓ : Labels m) (hx : x = some ℓ) (h : ℓ j = 1) :
      ListedRelation [] []
        (foamCell x [] (.dot j) [] * foamCell x [] (.dot j) [] - foamCell x [] .param [])
  /-- A dot slides with a sign across the seam where a rung joins an upright labelled `1`
  (p. 62). -/
  | dot_slide (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (h : ℓ a.target = 1) :
      ListedRelation [.single a] [.single a]
        (foamCell x [] (.rungDot a) [] + foamCell x [.single a] (.dot a.target) [])
  /-- The two saddles between two uprights labelled `1` give the difference of their dots
  (pp. 48 and 73 to 75). -/
  | saddle (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 1)
      (ht : ℓ a.target = 1) :
      ListedRelation [] []
        (foamCell x [] (.create a) [] * foamCell x [] (.annihilate a) [] -
          (foamCell x [] (.dot a.right) [] - foamCell x [] (.dot a.left) []))
  /-- A bubble of facets labelled `1` and `2` in a sheet labelled `1` is `-1` (pp. 54 and 55). -/
  | bubble (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 1)
      (ht : ℓ a.target = 2) :
      ListedRelation [] [] (foamCell x [] (.create a) [] * foamCell x [] (.annihilate a) [] + 1)
  /-- A tube of facets labelled `1` and `2` is cut with the sign `-1` (pp. 56 to 59). -/
  | tube (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 1)
      (ht : ℓ a.target = 2) :
      ListedRelation [.single a, .single a.reverse] [.single a, .single a.reverse]
        (foamCell x [] (.annihilate a) [] * foamCell x [] (.create a) [] + 1)
  /-- A bubble in a sheet labelled `2` with one dot is a sign (p. 56). -/
  | bubble_dot (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 0)
      (ht : ℓ a.target = 2) :
      ListedRelation [] []
        (foamCell x [] (.create a) [] * foamCell x [] (.rungDot a) [.single a.reverse] *
          foamCell x [] (.annihilate a) [] - (a.1 : ℤ) • 1)
  /-- The neck-cutting relation of a digon in a sheet labelled `2` (pp. 53 and 54). -/
  | neck (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 0)
      (ht : ℓ a.target = 2) :
      ListedRelation [.single a, .single a.reverse] [.single a, .single a.reverse]
        (foamCell x [] (.annihilate a) [] * foamCell x [] (.create a) [] *
            foamCell x [.single a] (.rungDot a.reverse) [] +
          foamCell x [] (.rungDot a) [.single a.reverse] * foamCell x [] (.annihilate a) [] *
            foamCell x [] (.create a) [] - (a.1 : ℤ) • 1)
  /-- A bubble in a rung labelled `2` with one dot is a sign (p. 56). -/
  | split_dot_merge (a : Step m) :
      ListedRelation [.double a] [.double a]
        (foamCell x [] (.split a) [] * foamCell x [.single a] (.rungDot a) [] *
          foamCell x [] (.merge a) [] - (a.1 : ℤ) • 1)
  /-- The neck-cutting relation of a digon in a rung labelled `2` (pp. 53 and 54). -/
  | neck_rungs (a : Step m) :
      ListedRelation [.single a, .single a] [.single a, .single a]
        (foamCell x [.single a] (.rungDot a) [] * mergeSplit x [] a [] -
          mergeSplit x [] a [] * foamCell x [] (.rungDot a) [.single a] - (a.1 : ℤ) • 1)
  /-- The two squares between two uprights labelled `1` are isotopic (p. 64). -/
  | square (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 1)
      (ht : ℓ a.target = 1) :
      ListedRelation [.single a, .single a.reverse] [.single a, .single a.reverse]
        (sideways x a * sideways x a.reverse - 1)

/-- The listed relations of foams: isotopy, the list of local relations, and the vanishing of the
zero object. -/
def listedRelations (u v : List (Rung m)) : Set (Cell m) :=
  {ρ | IsotopyRelation x u v ρ ∨ ListedRelation x u v ρ ∨ (x = none ∧ u = [] ∧ v = [] ∧ ρ = 1)}

end FoamCat.Sl2
