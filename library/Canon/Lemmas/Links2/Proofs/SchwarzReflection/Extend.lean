import Canon.Lemmas.Port.Analysis.SchwarzReflection
import Canon.Published3.Complex.SchwarzReflection

/-!
# The extension by Schwarz reflection

Two files of proofs define the extension of a function on the closed upper half-plane to the whole
plane by conjugation.  Both are the official extension by reflection; for the second one see
`Canon.Lemmas.Links3.Proofs.Analysis.PlaneMaps`.

## Main results

* `Published2.Links.SchwarzReflection.schwarzExtension_eq`: the extensions agree.
-/

namespace Published2.Links.SchwarzReflection

/-- The proofs' extension of a function to the lower half-plane by conjugation is the official
extension by reflection, for all functions. -/
theorem schwarzExtension_eq : Port.schwarzExtension = Published3.schwarzExtension :=
  rfl

end Published2.Links.SchwarzReflection
