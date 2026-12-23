import Canon.Aarhus.SurgeryPairing
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Lemmas.Kontsevich.Wheels.Formula

/-!
# The series of open diagrams of the unknot

## Main result

* `Published2.WheeledKontsevich.knotOpenIntegral_unknot`: it is the wheels element.
-/

noncomputable section

namespace Published2.WheeledKontsevich

open Jacobi GradedCompletion
open scoped Manifold

/-- The Kontsevich integral of the unknot, as a series of open diagrams, is the wheels element. -/
theorem knotOpenIntegral_unknot {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsUnknot) : Aarhus.knotOpenIntegral K = FullOpenSpace.wheels ℂ := by
  have hH := hK.trans Kontsevich.Invariance.unknot_isotopic_hump
  rw [Aarhus.knotOpenIntegral, Kontsevich.framedLinkIntegral,
    Kontsevich.finalFramedIntegral_eq_of_isotopic_of_isMorse
      (Kontsevich.framedLinkIntegral.morsePosition _).2.2 Kontsevich.Invariance.isMorse_hump
      ((Kontsevich.framedLinkIntegral.morsePosition _).2.1.symm.trans hH)]
  change GradedCompletion.map _ _ ((LinearEquiv.ofBijective (completedSymmetrization ℂ)
      (completedSymmetrization_bijective ℂ)).symm
        (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral Kontsevich.hump 0))) = _
  rw [Kontsevich.ofCompletedChordSpace_finalFramedIntegral_eq_wheels Kontsevich.hump
      Kontsevich.Invariance.isMorse_hump Kontsevich.Invariance.unknot_isotopic_hump.symm]
  erw [(LinearEquiv.ofBijective (completedSymmetrization ℂ)
      (completedSymmetrization_bijective ℂ)).symm_apply_apply]
  exact FullOpenSpace.map_ofOpenAlgHom_wheelsElement ℂ

end Published2.WheeledKontsevich

end
