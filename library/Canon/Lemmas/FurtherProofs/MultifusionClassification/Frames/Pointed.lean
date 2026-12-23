/-
The trivial algebroid beside others.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Trivial
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.UnitValues

/-!
# Realised algebroids and the trivial one

The free left modules over some algebroids represent these beside the modules over the trivial
algebroid.

## Main definitions

* `pointed m`: the trivial algebroid and the algebroids `m`.
-/

universe u

open HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {n : ℕ} {z : BimoduleContext k 0}
  (m : Fin n → RealizedAlgebroid z)

/-- The trivial algebroid and some others. -/
def pointed : Fin (n + 1) → RealizedAlgebroid z :=
  Fin.cons ⟨PUnit, ⟨⟨⟩⟩, .trivial (gray z), Algebroid.isRealized_trivial z⟩ m

/-- The first algebroid is trivial. -/
theorem isTrivial_pointed : (pointed m 0).toAlgebroid.IsTrivial PUnit.unit :=
  ⟨fun _ => rfl, rfl, rfl, rfl⟩

end FurtherProofs.MultifusionClassification
