/-
Link pictures: the pictures of the components, and the link picture as their assembly.
-/
import Canon.Lemmas.Kontsevich.Link.Blocks
import Canon.Lemmas.Kontsevich.Link.Order

/-!
# The pictures of the components of a link picture

A link picture lists the edges of each component in their cyclic order.  Reading the edges of
the component `i` in that order gives a picture of a knot, `LinkPicture.block`.  When no list
repeats an edge and the list of a component consists of the edges of that component, the link
picture is made of these pictures (`LinkPicture.isAssembly_block`), the edge number `j` of the
block of `i` being the `j`-th edge of the list of `i`.  So a link picture presents a link as soon
as its blocks present the components of the link (`LinkPicture.presents_of_block`).

## Main definitions

* `Kontsevich.LinkInvariance.LinkPicture.block`: the picture of a component of a link picture.
* `Kontsevich.LinkInvariance.LinkPicture.blockEquiv`: the numbering of the edges of a link
  picture by the edges of the pictures of its components.

## Main statements

* `LinkPicture.isAssembly_block`: a link picture is made of the pictures of its components.
* `LinkPicture.presents_of_block`: a link picture whose blocks present the components of a
  link presents the link.
-/

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

namespace LinkPicture

variable (M : LinkPicture k)

/-- The picture of the component `i` of a link picture: its edges are the edges of the list of
the component, in the order of the list, with their directions, intervals of heights and
positions. -/
def block (i : Fin k) : Picture where
  c := (M.order i).length
  up j := M.up ((M.order i).get j)
  lo j := M.lo ((M.order i).get j)
  hi j := M.hi ((M.order i).get j)
  pos j := M.pos ((M.order i).get j)

variable {M}

/-- The numbering of the edges of a link picture by the edges of the pictures of its
components: the edge number `j` of the picture of the component `i` is the `j`-th edge of the
list of `i`.  It is a bijection when no list repeats an edge and the list of a component
consists of the edges of the component. -/
def blockEquiv (hnd : ∀ i, (M.order i).Nodup) (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i) :
    (Σ i, Fin (M.block i).c) ≃ Fin M.c where
  toFun x := (M.order x.1).get x.2
  invFun e := ⟨M.comp e, ⟨M.rank e, rank_lt_length hmem e⟩⟩
  left_inv := by
    rintro ⟨i, j⟩
    have hc : M.comp ((M.order i).get j) = i := (hmem _ i).1 (List.get_mem _ j)
    have hr : M.rank ((M.order i).get j) = j := by
      unfold LinkPicture.rank
      rw [hc]
      exact (hnd i).idxOf_getElem j j.isLt
    refine Sigma.ext hc ?_
    have key : ∀ (i' : Fin k) (_ : i' = i) (j' : Fin (M.block i').c), (j' : ℕ) = j → HEq j' j := by
      rintro i' rfl j' hj
      exact heq_of_eq (Fin.ext hj)
    exact key _ hc _ hr
  right_inv e := getElem_rank hmem e

/-- A link picture in which no list repeats an edge and the list of a component consists of the
edges of the component is made of the pictures of its components. -/
theorem isAssembly_block (hnd : ∀ i, (M.order i).Nodup)
    (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i) :
    M.IsAssembly M.block (blockEquiv hnd hmem) where
  comp x := (hmem _ x.1).1 (List.get_mem _ x.2)
  order i := by
    apply List.ext_get
    · simp [block]
    · intro n h₁ h₂
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
      rfl
  up _ := rfl
  lo _ := rfl
  hi _ := rfl
  pos _ := rfl

/-- A link picture whose blocks present the components of a link presents the link. -/
theorem presents_of_block (hnd : ∀ i, (M.order i).Nodup)
    (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i) {L : Link3 k}
    (h : ∀ i, (M.block i).Presents (L.component i)) : M.Presents L :=
  ⟨M.block, blockEquiv hnd hmem, isAssembly_block hnd hmem, h⟩

end LinkPicture

end LinkInvariance

end Kontsevich

end
