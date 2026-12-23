import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.EndUnit
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SimpleUnit

/-!
# The endomorphisms of the unit of a fusion 2-category

A fusion 2-category is a multifusion 2-category with simple unit.  Over an algebraically closed
field the endomorphisms of the unit of a multifusion 2-category form a fusion category exactly
when the unit is simple.
-/

universe w u

open CategoryTheory TensorCat HigherFusion

namespace FurtherNotions.FusionTwo

variable {k : Type w} [Field k] [IsAlgClosed k] {D : LinearGrayCat.{w, u} k (Fin 1)}

/-- The endomorphisms of the unit of a fusion 2-category, a multifusion 2-category with simple
unit, form a fusion category. -/
theorem isFusion_endUnit (hD : D.IsMultifusion) [Simple (𝟙 (D.unit 0))] :
    IsFusion k (D.EndUnit 0) :=
  have hm := FurtherProofs.MultifusionClassification.isMultifusion_endUnit hD
  { hm with unit_end := IsLocallyFinite.bijective_algebraMap_end k (𝟙 (D.unit 0)) }

/-- The endomorphisms of the unit of a multifusion 2-category form a fusion category exactly when
the unit is simple. -/
theorem isFusion_endUnit_iff (hD : D.IsMultifusion) :
    IsFusion k (D.EndUnit 0) ↔ Simple (𝟙 (D.unit 0)) :=
  ⟨fun _ => IsFusion.simple_unit k (D.EndUnit 0), fun _ => isFusion_endUnit hD⟩

end FurtherNotions.FusionTwo
