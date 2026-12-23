/-
A knot complex whose hooks are lines and whose second moment vanishes belongs to the unknot.
-/
import Canon.Lemmas.KnotFloer.HatCone.HookRank
import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapNormalisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.LSpaceEndgame
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.Genus
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surgery.UnknotCharacterisation.Proofs.Endgame

/-!
# No cosmetic pair is left on an L-space knot

When every hook has one-dimensional homology the complex is a staircase, so the Alexander
polynomial alternates with top coefficient one.  With `Δ''(1) = 0` it is then one, and detection of
the genus makes the knot the unknot.

## Main results

* `DehnSurgery.isotopicB_unknot_of_finrank_hatSpace_eq_one`
-/

noncomputable section

open HeegaardFloer KnotFloer FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis
open scoped Manifold

namespace FurtherProofs.RationalSurgery.DehnSurgery

open FurtherProofs.RationalSurgery
open Metric (sphere)

/-- **Hooks that are lines and a vanishing second moment force the unknot.** -/
theorem isotopicB_unknot_of_finrank_hatSpace_eq_one
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {G : Type}
    {C : KnotComplex G} (hmodel : GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C))
    (h2 : PlusCone.eulerMoment C 2 = 0)
    (hline : ∀ s, Module.finrank (ZMod 2) (HatCone.hatSpace C s) = 1) :
    K.IsotopicB Knot.unknot.toSphere := by
  have := C.finite_generator
  have := Fintype.ofFinite G
  have h : Surgery.IsStaircaseOf K (infinityDifferential C.differential) C.alexander C.maslov :=
    { sq := C.infinityDifferential_sq
      fil := infinityDifferential_le C
      shift := infinityDifferential_translate C
      deg := infinityDifferential_grading C
      hook := fun s => (HatCone.regionRank_hook_eq_finrank s).trans (hline s)
      model := hmodel }
  have hΔ := h.isNormalizedAlexanderPolynomial_eulerSum
  obtain ⟨hmem, halt, htop⟩ := h.alexander_shape hΔ
  refine Knot.isotopicB_unknot_of_lSpace_of_gamma_eq_zero K h.finrank_gridHomology_le_one hΔ hmem
    halt htop ?_ (FloerAnalysis.Grid.nontrivial_gridHomology_genus K)
  rw [← (PlusCone.eulerMoment_of_symmetric hΔ.2.1 hΔ.2.2).2.2, h2, Int.cast_zero]

end FurtherProofs.RationalSurgery.DehnSurgery

end
