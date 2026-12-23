import Canon.AGS.Monodromy

/-!
# A factor of the algebra of a gluing pattern

The inclusion of the coend algebra as a factor into the algebra of a gluing pattern respects the
product and the unit.

## Main results

* `FurtherTheory.AGS.isMonHom_factorIncl`: the inclusion of a factor is a map of algebras.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open _root_.AGS

namespace FurtherTheory.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The coend algebra as a monoid object. -/
@[instance_reducible]
def coendMonObj (F : CoendAlgebra C) : MonObj F.X where
  one := F.one
  mul := F.mul
  one_mul := F.one_mul
  mul_one := F.mul_one
  mul_assoc := F.mul_assoc

/-- The inclusion of a factor into the algebra of a gluing pattern is a map of algebras. -/
theorem isMonHom_factorIncl (F : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] {n : ℕ}
    (P : GluingPattern n) (i : Fin n) :
    @IsMonHom C _ _ F.X (GluingPattern.algebra P F).X (coendMonObj F) _
      (factorIncl F.one n i) :=
  have h := factor_algebra P F (f := factorIncl F.one) (fun _ => rfl) i
  @IsMonHom.mk C _ _ F.X (GluingPattern.algebra P F).X (coendMonObj F) _ _ h.2 h.1.symm

end FurtherTheory.AGS
