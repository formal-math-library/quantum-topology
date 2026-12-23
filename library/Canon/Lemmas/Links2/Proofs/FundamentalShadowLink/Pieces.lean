/-
The pieces of the complement of a fundamental shadow link: the proofs and the official ones.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Pieces
import Canon.Published2.ShadowBlock

/-!
# The pieces of the complement of a fundamental shadow link

The proofs describe the truncated tetrahedron without its edges by its barycentric coordinates, and
the official one consists of points of the truncated tetrahedron.  They are the same space, with the
same hexagons and triangles.

## Main statements

* `Published2.Links.FundamentalShadowLink.mem_openPiece_iff`: the same points.
* `Published2.Links.FundamentalShadowLink.openPieceHomeomorph`: the same space, with
  `mem_hexagon_iff` and `mem_triangle_iff` for its faces.
* `Published2.Links.FundamentalShadowLink.complementHomeomorph`: the same complement.
-/

open Published2.ShadowBlock

namespace Published2.Links.FundamentalShadowLink

/-- A point of the truncated tetrahedron lies in the official piece if and only if its coordinates
lie in the piece of the proofs. -/
theorem mem_openPiece_iff (p : _root_.FundamentalShadowLink.Block) :
    p.1 ∈ _root_.FundamentalShadowLink.openPiece ↔ p ∈ openPiece :=
  and_iff_right p.2

/-- **The piece of the proofs is the official one**, as a space. -/
def openPieceHomeomorph : _root_.FundamentalShadowLink.OpenPiece ≃ₜ openPiece where
  toFun q := ⟨q.block, (mem_openPiece_iff _).1 q.2⟩
  invFun q := ⟨q.1.1, (mem_openPiece_iff _).2 q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (p := (· ∈ openPiece))
    _root_.FundamentalShadowLink.OpenPiece.continuous_block _
  continuous_invFun := Continuous.subtype_mk (f := fun q : openPiece => q.1.1)
    (continuous_subtype_val.comp continuous_subtype_val) _

/-- A point of the piece lies in a hexagon of the proofs if and only if it lies in the official
one. -/
theorem mem_hexagon_iff (j : Fin 4) (q : _root_.FundamentalShadowLink.OpenPiece) :
    q ∈ _root_.FundamentalShadowLink.hexagon j ↔ (openPieceHomeomorph q).1 ∈ hexagon j :=
  Iff.rfl

/-- A point of the piece lies in a triangle of the proofs if and only if it lies in the official
one. -/
theorem mem_triangle_iff (i : Fin 4) (q : _root_.FundamentalShadowLink.OpenPiece) :
    q ∈ _root_.FundamentalShadowLink.triangle i ↔ (openPieceHomeomorph q).1 ∈ triangle i :=
  Iff.rfl

/-- **The complement of the proofs is the official one**, for every fundamental shadow link. -/
def complementHomeomorph {g : ℕ} (D : _root_.FundamentalShadowLink g) :
    D.Complement ≃ₜ Complement D :=
  Homeomorph.refl _

end Published2.Links.FundamentalShadowLink
