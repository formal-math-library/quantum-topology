/-
The sum of a knot with its reversed mirror image is concordant to the unknot.
-/
import Canon.Knot.Concordance
import Canon.Lemmas.Knot.ConcordanceRelation
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.SpunAnnulusSum

/-!
# Inverses up to concordance

Every connected sum of a knot of `ℝ³` with its reversed mirror image is concordant to the
unknot: up to concordance, the reversed mirror image is an inverse of the knot for the connected
sum.  The concordance is the spun annulus of `Knot.exists_annulus_mirror_reverse`: the sum is
placed symmetrically with respect to a plane that it crosses twice, and the half of it on one
side of the plane, turned about the plane through the fourth dimension, sweeps out a sphere, of
which the part between the sum and a small round circle is the annulus.

* `Knot.IsConnectedSum.concordant_unknot_of_mirror_reverse`: a connected sum of a knot with its
  reversed mirror image is concordant to the unknot.
-/

open scoped Manifold ContDiff

namespace Knot

/-- **The reversed mirror image is an inverse up to concordance.**  Every connected sum of a knot
of `ℝ³` with its reversed mirror image is concordant to the unknot. -/
theorem IsConnectedSum.concordant_unknot_of_mirror_reverse
    {K J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K K.mirror.reverse J) : Concordant J unknot := by
  obtain ⟨S, L', F, hS, hL', hF⟩ := exists_annulus_mirror_reverse K
  exact ((h.isotopic hS).concordant.trans ⟨F, hF⟩).trans hL'.concordant

end Knot
