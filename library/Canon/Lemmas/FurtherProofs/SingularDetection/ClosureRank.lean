/-
The dimension of instanton homology and the values of a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Algebra
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Turn
import Canon.Lemmas.FurtherProofs.SingularDetection.Eigenvalues
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The dimension of instanton homology and the values of a point

The gradings modulo eight exchange the parts of the homology for the values `2` and `-2` of a point.
So both have half the dimension.

## Main results

* `FurtherProofs.SingularDetection.finrank_homology_eq`
-/

open scoped Manifold
open Module InstantonFloer.Admissible FurtherProofs.InstantonKnot

noncomputable section

namespace FurtherProofs.SingularDetection

/-- If the surface is odd, the operator of a point has the values `2` and `-2` only, and both with
half the dimension. -/
theorem finrank_homology_eq (L : Laws) {A : Marked} {θ : A.Y → ℂ} {g : ℕ}
    (hθ : IsOddSurface A.curve θ g) {a : FloerData A.orientation A.curve} (d : OrientationData a)
    {p : ℂ} (hp : p = 2 ∨ p = -2) :
    finrank ℂ d.homology = 2 * finrank ℂ ↥(End.maxGenEigenspace d.muPoint p) := by
  have := A.finiteDimensional_homology d
  by_contra hG
  obtain ⟨δ, hδ⟩ := d.exists_degree_eq_sub A.isTransverseCurve
  obtain ⟨T, -, hT, -⟩ := d.exists_turn hδ
  have h1 := finrank_maxGenEigenspace_le hT 2
  have h2 := finrank_maxGenEigenspace_le hT (-2)
  rw [neg_neg] at h2
  have h3 : End.maxGenEigenspace d.muPoint 2 ⊔ End.maxGenEigenspace d.muPoint (-2) = ⊤ := by
    refine top_le_iff.1 ((End.iSup_maxGenEigenspace_eq_top d.muPoint).ge.trans
      (iSup_le fun q => ?_))
    by_cases hq : q = 2
    · exact hq ▸ le_sup_left
    · by_cases h0 : End.maxGenEigenspace d.muPoint q = ⊥
      · exact h0.le.trans bot_le
      · obtain ⟨z, hz⟩ := exists_jointEigenspace_ne_bot (L.commute_muPoint d hθ.toIsCircleMap) h0
        exact (L.exists_eq_two_mul_I hθ d hq hz).1 ▸ le_sup_right
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (End.maxGenEigenspace d.muPoint 2)
    (End.maxGenEigenspace d.muPoint (-2))
  rw [h3, finrank_top, (End.disjoint_genEigenspace d.muPoint (by norm_num) ⊤ ⊤).eq_bot,
    finrank_bot] at h4
  refine hG ?_
  rcases hp with rfl | rfl <;> omega

end FurtherProofs.SingularDetection
