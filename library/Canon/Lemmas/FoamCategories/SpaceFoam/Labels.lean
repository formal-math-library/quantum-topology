/-
Webs and diagrams of foams as pictures of seams.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.LocalPieces
import Canon.Lemmas.FoamCategories.SpaceFoam.OpenCuts
import Canon.Lemmas.FoamCategories.SpaceFoam.PictureCell

/-!
# Webs and diagrams of foams as pictures of seams

A vertex of a web opens or closes one cut between the sheets, and every generating foam is a node of
a picture of seams.

* `FoamCat.SpaceFoam.cutWord`: the cuts that the vertices of a web open or close.
* `FoamCat.SpaceFoam.nodeOf`: the node that a generating foam is.
* `FoamCat.SpaceFoam.pictureOf`: the picture of a diagram of foams.
-/

namespace FoamCat.SpaceFoam

/-- The cut that a vertex opens or closes when it meets the labels `l`. -/
def cutOf (l : List ℕ) : WebStep → ℕ
  | .merge p => (l.take (p + 1)).sum
  | .split p a => (l.take p).sum + a

/-- The cuts that the vertices of the web `w` on the labels `l` open or close. -/
def cutWord (n : ℕ) (l : List ℕ) : List WebStep → List ℕ
  | [] => []
  | v :: w => cutOf (stateAfter n w l) v :: cutWord n l w

/-- The node that a generating foam is in the picture of the seams. -/
def nodeOf (g : FoamGen) : Node :=
  match g.piece with
  | .dot a j => .dot g.left.sum a j
  | .cup a _ => .cup (g.left.sum + a)
  | .cap a _ => .cap (g.left.sum + a)
  | .zip a _ => .cup (g.left.sum + a)
  | .unzip a _ => .cap (g.left.sum + a)
  | .assoc a b _ => .cross (g.left.sum + a) (g.left.sum + a + b)
  | .coassoc a b _ => .cross (g.left.sum + a + b) (g.left.sum + a)
  | .interchange u M v =>
    .cross (vertexCut g.left.sum u) (vertexCut (g.left.sum + u.input.sum + M.sum) v)
  | .interchangeInv u M v =>
    .cross (vertexCut (g.left.sum + u.input.sum + M.sum) v) (vertexCut g.left.sum u)

/-- The picture of the seams of a diagram of foams on the labels `l`. -/
def pictureOf (n : ℕ) (l : List ℕ) (d : List (PresentedBicategory.Layer WebStep FoamGen)) :
    List Layer :=
  d.map fun t => (cutWord n (stateAfter n (t.2.1.dom ++ t.2.2) l) t.1, nodeOf t.2.1,
    cutWord n l t.2.2)

end FoamCat.SpaceFoam
