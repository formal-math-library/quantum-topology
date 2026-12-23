/-
Some of the families of a Heegaard multi-diagram.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepInjective
import Canon.Published2.MultiDiagram.Families

/-!
# Some of the families of a Heegaard multi-diagram
-/

open FloerAnalysis FurtherProofs.RationalSurgery.KnotFloer

namespace Published3.Links.Subdiagram

/-- The multi-diagram of some of the families of `D` is the sub-diagram of `D` with the same
numbers. -/
theorem subfamilies_eq_subdiagram {n m : ℕ} (D : MultiDiagram n) (hm : 2 ≤ m) (f : Fin m ↪ Fin n) :
    SurgeryFormula.subfamilies D hm f.injective = Published2.MultiDiagram.subdiagram D f hm :=
  rfl

end Published3.Links.Subdiagram
