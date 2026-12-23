/-
Every string link has words for its zero-framed longitudes.
-/
import Canon.Lemmas.Kontsevich.MilnorFiniteType.Generation
import Canon.Lemmas.Kontsevich.MilnorFiniteType.ParallelTwist
import Canon.Lemmas.Tangle.Tube.EndSeed
import Canon.Lemmas.Tangle.Tube.ParallelExists

/-!
# Words for the longitudes of a string link

The meridians of a string link generate its group modulo commutators, since a cocycle that is
trivial on a meridian is trivial near the top end of the string, and every string has a parallel;
so every string has a word for its zero-framed longitude modulo every term of the lower central
series.

## Main results

* `TangleB.IsStringLink.range_sup_commutator_eq_top`: generation.
* `TangleB.IsStringLink.exists_isZeroFramedLongitudeWord`: the words.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace TangleB.IsStringLink

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- The meridians generate the group of a string link together with its commutators. -/
theorem range_sup_commutator_eq_top (hL : L.IsStringLink p) :
    hL.meridianHom.range ⊔ commutator (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ = ⊤ :=
  hL.range_sup_commutator_eq_top_of_seeds fun _ _ _ _ hKh _ hΦ hmer i _ hτ =>
    (((SingularStringLink.eventually_isTrivialNear_top hΦ hL hKh.symm (hmer i)).and
      (Ioo_mem_nhdsGT hτ)).exists).imp fun _ h => ⟨h.2, h.1⟩

/-- **Words for zero-framed longitudes exist.**  Every string of a string link has a word for its
zero-framed longitude modulo every term of the lower central series. -/
theorem exists_isZeroFramedLongitudeWord (hL : L.IsStringLink p) (k : ℕ) (j : Fin n) :
    ∃ w, hL.IsZeroFramedLongitudeWord k j w := by
  obtain ⟨d, c, hc⟩ := hL.exists_isParallel j
  exact hL.exists_isZeroFramedLongitudeWord_of_generates hc hL.range_sup_commutator_eq_top k

end TangleB.IsStringLink

end
