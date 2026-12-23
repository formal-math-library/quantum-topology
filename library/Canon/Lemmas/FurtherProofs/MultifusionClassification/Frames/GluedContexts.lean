/-
Strings of Witt equivalences glue up to homotopy.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Gluing
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordModel
import Canon.Lemmas.FurtherProofs.MultifusionClassification.NonzeroNerves

/-!
# Strings of Witt equivalences glue up to homotopy

Every relation of word models is a contraction, so that algebroids of bimodules glue. Hence the
spaces of strings of Witt equivalences glue at a common object, with all higher morphisms.

## Main results

* `gluesUpToHomotopy`: strings of Witt equivalences glue up to homotopy.
-/

universe u

open CategoryTheory HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- **Strings of Witt equivalences glue up to homotopy**: a string on `n + 2` objects is a string
on `n + 1` objects with a Witt equivalence from one of them to the last object, up to homotopy. -/
theorem gluesUpToHomotopy : FiniteSets.GluesUpToHomotopy (contextNerve k) :=
  gluesUpToHomotopy_contextNerve_of <| gluesUpToHomotopy_bimoduleNerve fun _ =>
    isWeakEquivalence_toAlgebroids_of fun _ m => (wordModel m).contracts

end FurtherProofs.MultifusionClassification
