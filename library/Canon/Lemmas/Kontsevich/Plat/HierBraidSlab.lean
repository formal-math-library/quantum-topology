/-
The holonomy of the braid slab of the hierarchical plat of a word.
-/
import Canon.Lemmas.Kontsevich.Plat.BraidSlab
import Canon.Lemmas.Kontsevich.Plat.HierFamily

/-!
# The holonomy of the braid slab of the hierarchical plat of a word

Between the heights `-1` and `1` the pictures of the hierarchical plat data of a plat word are
the word path of the word with the hierarchical parameters, and all their edges live there.
Hence the holonomy between these heights is asymptotically, as the scale tends to `0⁺`, the
braid representation of the Knizhnik–Zamolodchikov associator between the regularising
factors.

## Main results

* `Kontsevich.Plat.asympEq_dilate_holBetween_hierFamily`: the holonomy of the braid slab of
  the pictures of the hierarchical family.
-/

open MeasureTheory Set Filter Topology KZAssociator
open StrandChord StrandChord.ChordAlgebra StrandChord.CompletedChordAlgebra

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance LinkInvariance Braid StrandChord.Plat

variable {n k : ℕ}

/-- **The holonomy of the braid slab of the hierarchical plat of a word.**  For a plat word `W`
on `2 * n` strands, the holonomy between the heights `-1` and `1` of the picture of the
hierarchical plat datum of `W` at the scale `ε`, dilated by `1 / (2 π i)`, is asymptotically
equal, as `ε` tends to `0⁺`, to the element on the edges got from `D(ε) * X * τ(D(ε)⁻¹)`, where
`X` is the part in the completed algebra of the braid representation of the
Knizhnik–Zamolodchikov associator on the braid of the word, `τ` is the permutation of the braid
and `D(ε)` is the regularising factor of the places at `log ε`. -/
theorem asympEq_dilate_holBetween_hierFamily (h : IsAssociator ℂ kzAssociator)
    {W : List (Fin (2 * n - 1) × Bool)} (hW : IsPlatWord W) (f : Fin k → Fin n)
    (g : Fin n → Fin k) :
    AsympEq (degreePart ℂ (Fin (2 * n)))
      (fun ε => dilate (degreePart ℂ (Fin (2 * n))) (2 * (Real.pi : ℂ) * Complex.I)⁻¹
        (((hierFamily W).picture f g).toPictureFamily.holBetween ε 1 (-1)))
      fun ε => CompletedChordAlgebra.pull ℂ
        (fun e => some (BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W)) e))
        (expS (regGen (1 : Equiv.Perm (Fin (2 * n)))) (Real.log ε : ℂ) *
          (braidRep h (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))).left.val *
          permute ℂ (BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W)))
            (expS (regGen (1 : Equiv.Perm (Fin (2 * n)))) (-(Real.log ε : ℂ)))) := by
  refine asympEq_dilate_holBetween_braidRep h _ _ _ _ W (Eventually.of_forall fun ε e => ?_)
    (Eventually.of_forall fun ε e => ?_) ?_
  · show -(2 + ((slot e : Fin n) : ℝ)) ≤ -1
    have : (0 : ℝ) ≤ ((slot e : Fin n) : ℕ) := Nat.cast_nonneg _
    linarith
  · show (1 : ℝ) ≤ 2 + ((slot ((hierFamily W).τ e) : Fin n) : ℕ)
    have : (0 : ℝ) ≤ ((slot ((hierFamily W).τ e) : Fin n) : ℕ) := Nat.cast_nonneg _
    linarith
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε e t ht
    exact (hierDatum W ε).pos_of_abs_le (isPlat_hierDatum hW hε.1 hε.2) e
      (abs_le.2 ⟨ht.1.le, ht.2.le⟩)

end Plat

end Kontsevich

end
