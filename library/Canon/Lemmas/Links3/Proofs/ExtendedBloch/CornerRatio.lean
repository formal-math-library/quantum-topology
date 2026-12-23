/-
The corner ratios of a decorated tetrahedron and the h-lengths of its sides.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.StrongFlattening
import Canon.Published2.Penner.HLength

/-!
# Corner ratios and h-lengths

A decorated ideal tetrahedron has a number on each edge, in the place of a lambda length.  In a side
of the tetrahedron, the proofs divide the product of the numbers on the two edges at a corner by the
number on the third edge.  This is the inverse of the h-length at the corner.

## Main result

* `Published3.Links.CornerRatio.cornerRatio_eq_inv_hLength`
-/

namespace Published3.Links.CornerRatio

open StrongFlattening

/-- **The corner ratio is the inverse of the h-length.** The side that omits the vertex `i` has the
vertices `i.succAbove j`.  Let `u v w` be an ideal triangle, given by three vectors, whose lambda
lengths are the numbers on the edges of this side; there is one, by
`Published2.Penner.exists_det_eq`.  The corner ratio at the vertex of `u` is the inverse of the
h-length of the corner at `u`. -/
theorem cornerRatio_eq_inv_hLength {d : Fin 4 → Fin 4 → ℂ} (hd : ∀ a b, a ≠ b → d a b ≠ 0)
    (hsymm : ∀ a b, d a b = d b a) (i : Fin 4) (k : Fin 3) {u v w : Fin 2 → ℂ}
    (h₁ : Matrix.det (.of ![u, v]) = d (i.succAbove k) (i.succAbove (k + 1)))
    (h₂ : Matrix.det (.of ![u, w]) = d (i.succAbove k) (i.succAbove (k + 2)))
    (h₃ : Matrix.det (.of ![v, w]) = d (i.succAbove (k + 1)) (i.succAbove (k + 2))) :
    cornerRatio d i (i.succAbove k) = (Published2.Penner.hLength u v w)⁻¹ := by
  rw [Published2.Penner.hLength, h₁, h₂, h₃]
  have h10 := hsymm 1 0
  have h20 := hsymm 2 0
  have h30 := hsymm 3 0
  have h21 := hsymm 2 1
  have h31 := hsymm 3 1
  have h32 := hsymm 3 2
  fin_cases i <;> fin_cases k <;>
    simp [cornerRatio, starProd, pairProd, pair, Fin.succAbove, *] <;>
    field_simp [hd 0 1 (by decide), hd 0 2 (by decide), hd 0 3 (by decide), hd 1 2 (by decide),
      hd 1 3 (by decide), hd 2 3 (by decide)]

end Published3.Links.CornerRatio
