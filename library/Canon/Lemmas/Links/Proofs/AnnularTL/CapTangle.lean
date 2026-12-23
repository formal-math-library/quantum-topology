import Canon.Lemmas.Links.Proofs.PlanarAlgebra.CapPosition
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.NextWeight

/-!
# The elementary caps of the annular Temperley–Lieb category

`Published.AnnularTL.shadedCap k i` and `AnnularTL.ShadedDiagram.cap k i` are the annular diagrams
from `2 k + 2` inner points to `2 k` outer points with a curve between the inner points `i` and
`i + 1`. In the first, `i` is one of the numbers `0, …, 2 k + 1` of the inner points; in the second
it is any integer, and adding `2 k + 2` to it turns the outer circle by two points.

## Main results

* `Published.Links.AnnularCap.cap_eq_rotation_comp_shadedCap`: the caps agree up to the powers of
  the rotation by two points.
* `Published.Links.AnnularCap.shadedCap_eq_cap`: the caps are equal for the positions `-1, …, 2 k`.
-/

namespace Published.Links.AnnularCap

open Published.AnnularTL (shadedCap)
open _root_.AnnularTL

/-- **The elementary caps agree**: the cap `AnnularTL.ShadedDiagram.cap k j` at any integer position
`j = i + q * (2 k + 2)`, where `0 ≤ i ≤ 2 k + 1`, is the cap `Published.AnnularTL.shadedCap k i`
followed by the power `q` of the rotation by two points, or `q + 1` for the last `i`. -/
theorem cap_eq_rotation_comp_shadedCap (k : ℕ+) (i : Fin (2 * k + 2)) (q : ℤ) :
    (ShadedDiagram.cap k (i + q * (2 * k + 2))).1 =
      (Diagram.rotation (2 * k) (2 * if i = Fin.last (2 * k + 1) then q + 1 else q)).comp
        (shadedCap k i).1 := by
  exact_mod_cast CapPosition.capAt_eq (2 * k) i q

/-- The caps `Published.AnnularTL.shadedCap k i` are the caps `AnnularTL.ShadedDiagram.cap k j` at
the positions `j = -1, 0, …, 2 k`. -/
theorem shadedCap_eq_cap (k : ℕ+) (i : Fin (2 * k + 2)) :
    shadedCap k i = ShadedDiagram.cap k (if i = Fin.last (2 * k + 1) then -1 else i) := by
  have h := cap_eq_rotation_comp_shadedCap k i (if i = Fin.last (2 * k + 1) then -1 else 0)
  refine Subtype.ext ?_
  split_ifs at h ⊢ with hi
  · rw [neg_add_cancel, mul_zero, Diagram.rotation_zero] at h
    refine (h.trans (Diagram.id_comp _)).symm.trans
      (congrArg (fun j => (ShadedDiagram.cap k j).1) ?_)
    rw [hi, Fin.val_last]
    push_cast
    ring
  · rw [mul_zero, Diagram.rotation_zero, zero_mul, add_zero] at h
    exact (h.trans (Diagram.id_comp _)).symm

end Published.Links.AnnularCap
