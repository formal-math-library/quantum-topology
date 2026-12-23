import Canon.Lemmas.Links2.PolygonFlip
import Canon.Lemmas.SpineCalculus.PolygonFlips.Fronts
import Canon.Lemmas.SpineCalculus.PolygonFlips.Trees
import Canon.Published2.PolygonFlip.BinaryTree

/-!
# Layers and trees of triangles

The proofs about layered triangulations handle triangulations of a polygon as sets of triangles and
as trees of triangles.  Their flip of a set of triangles across a set of four vertices is the
official flip of a triangulation at a diagonal.  Their trees are the binary trees, with the same
triangles and the same rotations.

## Main statements

* `Published2.Links.PolygonFlip.flipAcross_triangles`: flips.
* `Published2.Links.PolygonFlip.tris_eq`: the triangles of a tree.
* `Published2.Links.PolygonFlip.rot_iff`: rotations.
-/

open SpineCalculus BinaryTree
open Published2.PolygonFlip hiding flip

namespace Published2.Links.PolygonFlip

/-- **A layer is a flip**: for a triangulation `T` of a polygon and one of its diagonals `d`, the
triangles of `T` with those among the four vertices around `d` exchanged are the triangles of the
official flip of `T` at `d`. -/
theorem flipAcross_triangles {n : ℕ} {T : PolygonTriangulation n} {d : PolygonDiagonal n}
    (hd : d ∈ T.diagonals) :
    PolygonFlips.flipAcross (triangles T) (Finset.univ.image (T.quadrilateral d)) =
      triangles (Published2.PolygonFlip.flip T d) :=
  (triangles_flip hd).symm

/-- The binary tree of a tree of triangles. -/
def toBinary : PolygonFlips.PolygonTree → BinaryTree Unit
  | .side => nil
  | .join l r => node () (toBinary l) (toBinary r)

/-- The tree of triangles of a binary tree. -/
def ofBinary : BinaryTree Unit → PolygonFlips.PolygonTree
  | nil => .side
  | node _ l r => .join (ofBinary l) (ofBinary r)

/-- The trees of triangles are the binary trees. -/
def treeEquiv : PolygonFlips.PolygonTree ≃ BinaryTree Unit where
  toFun := toBinary
  invFun := ofBinary
  left_inv t := by induction t <;> simp_all [toBinary, ofBinary]
  right_inv t := by induction t <;> simp_all [toBinary, ofBinary]

theorem leaves_eq (t : PolygonFlips.PolygonTree) : t.leaves = (treeEquiv t).numNodes + 1 := by
  induction t with
  | side => rfl
  | join l r hl hr =>
    show l.leaves + r.leaves = (treeEquiv l).numNodes + (treeEquiv r).numNodes + 1 + 1
    omega

/-- **The triangles of a tree** are those of the binary tree, with the vertices named by `e`. -/
theorem tris_eq {ι : Type*} [DecidableEq ι] (e : ℕ → ι) (t : PolygonFlips.PolygonTree) (a : ℕ) :
    t.tris e a = (treeTriangles (treeEquiv t) a).image (Finset.image e) := by
  induction t generalizing a with
  | side => rfl
  | join l r hl hr =>
    have h : a + l.leaves + r.leaves =
        a + (treeEquiv l).numNodes + (treeEquiv r).numNodes + 2 := by
      rw [leaves_eq, leaves_eq]
      omega
    show _ = (treeTriangles (node () (treeEquiv l) (treeEquiv r)) a).image (Finset.image e)
    rw [PolygonFlips.PolygonTree.tris, hl, hr, treeTriangles, h, leaves_eq, Finset.image_union,
      Finset.image_union, Finset.image_singleton, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton, Finset.insert_eq]
    rfl

/-- **Rotations** of trees of triangles are the rotations of binary trees. -/
theorem rot_iff {s t : PolygonFlips.PolygonTree} :
    PolygonFlips.Rot s t ↔ IsRotation (treeEquiv s) (treeEquiv t) := by
  constructor
  · intro h
    induction h with
    | root L M R => exact .inr (.root () () _ _ _)
    | rootRev L M R => exact .inl (.root () () _ _ _)
    | left R _ ih => exact ih.imp (.left () _) (.left () _)
    | right L _ ih => exact ih.imp (.right () _) (.right () _)
  · have key {x y : BinaryTree Unit} (h : IsRightRotation x y) :
        PolygonFlips.Rot (ofBinary x) (ofBinary y) ∧
          PolygonFlips.Rot (ofBinary y) (ofBinary x) := by
      induction h with
      | root _ _ a b c => exact ⟨.rootRev _ _ _, .root _ _ _⟩
      | left _ r _ ih => exact ih.imp (.left _) (.left _)
      | right _ l _ ih => exact ih.imp (.right _) (.right _)
    have hst : ∀ t, ofBinary (treeEquiv t) = t := treeEquiv.left_inv
    rintro (h | h)
    · simpa only [hst] using (key h).1
    · simpa only [hst] using (key h).2

end Published2.Links.PolygonFlip
