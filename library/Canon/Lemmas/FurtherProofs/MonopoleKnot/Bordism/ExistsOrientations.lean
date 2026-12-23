/-
Orientations of the linearised monopole equations on all bordisms exist.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.AgreeingSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.ClosureSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.CompositeSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Orientations

/-!
# Orientations on all bordisms exist

The official orientations over the trajectories extend to all bordisms and are compatible with
diffeomorphisms and with long necks.

## Main result

* `FurtherProofs.MonopoleKnot.nonempty_orientations`
-/

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **Orientations of the linearised monopole equations** on all bordisms exist. -/
theorem nonempty_orientations : Nonempty Orientations := ⟨{
  cylinder := fun N => N.normalSigns.signs
  isCoherent := fun N => N.isCoherent_normalSigns
  hasOfficialSigns := fun N => N.hasOfficialSigns_normalSigns
  hasOfficialCutSigns := fun N => N.hasOfficialCutSigns
  bordism := Bordism.signs
  isOfficial_bordism := Bordism.isOfficial_signs
  agreesAlong_refl := Bordism.agreesAlong_signs_refl
  exists_agreesAlong := Bordism.IsDiffeomorphism.exists_agreesAlong_signs
  exists_hasGluedSigns_isComposite := Bordism.IsComposite.exists_hasGluedSigns_signs
  exists_hasGluedSigns_isClosure := fun h => h.exists_hasGluedSigns_signs }⟩

end FurtherProofs.MonopoleKnot
