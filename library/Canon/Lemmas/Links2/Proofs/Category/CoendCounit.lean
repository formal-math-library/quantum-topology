import Canon.CategoryTheory.Monoidal.Module.CoendCounit
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MomentMap

/-!
# The coend algebra of a braided category and its counit

The two versions of the coend algebra of the pairs `V* ⊗ V` in a braided category have the same
data, and the unit laws and associativity that one of them asks for are those of the algebra
structure of the other.  Under this equivalence the counit of one version, the map of algebras
that the universal property gives for the evaluations, is the only counit of the other.

## Main results

* `Published2.Links.CoendAlgebra.equiv`: the coend algebras of the two versions correspond.
* `Published2.Links.CoendAlgebra.isCounit_iff`: the counits are the same.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.Links.CoendAlgebra

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- A coend algebra with bundled algebra structure, as one with separate laws. -/
def toOfficial (F : Canon.CoendAlgebra A) : BraidedCategory.CoendAlgebra A where
  X := F.pt
  ι V _ := F.ι V
  universal M g h := F.isUniversal ⟨M, fun V _ => g V, fun f => (h _ _ f).symm⟩
  dinatural _ _ _ _ f := (F.dinatural f).symm
  mul := F.monObj.mul
  tensor_ext h := F.tensor_hom_ext _ _ h
  mul_ι V W _ _ := F.mul_ι V W
  one := F.monObj.one
  one_eq := F.one_ι
  one_mul := F.monObj.one_mul
  mul_one := F.monObj.mul_one
  mul_assoc := F.monObj.mul_assoc

/-- A coend algebra with separate laws, as one with bundled algebra structure. -/
def ofOfficial (F : BraidedCategory.CoendAlgebra A) : Canon.CoendAlgebra A where
  pt := F.X
  ι V _ := F.ι V
  dinatural f := (F.dinatural _ _ f).symm
  isUniversal d := F.universal d.pt (fun V _ => d.ι V) fun _ _ _ _ f => (d.dinatural f).symm
  tensor_hom_ext _ _ h := F.tensor_ext h
  monObj :=
    { one := F.one
      mul := F.mul
      one_mul := F.one_mul
      mul_one := F.mul_one
      mul_assoc := F.mul_assoc }
  mul_ι V W _ _ := F.mul_ι V W
  one_ι := F.one_eq

variable (A) in
/-- **The two versions of the coend algebra agree**: the same object with the same coend maps and
the same algebra structure. -/
def equiv : Canon.CoendAlgebra A ≃ BraidedCategory.CoendAlgebra A where
  toFun := toOfficial
  invFun := ofOfficial
  left_inv _ := rfl
  right_inv _ := rfl

/-- The algebra objects are the same. -/
theorem toMon_equiv (F : Canon.CoendAlgebra A) : (equiv A F).toMon = F.toMon :=
  rfl

/-- **The two versions of the counit agree**: a map of algebras from the coend algebra to the unit
object is a counit exactly when it is the one given by the universal property. -/
theorem isCounit_iff (F : Canon.CoendAlgebra A) (ε : F.toMon ⟶ Mon.trivial A) :
    (equiv A F).IsCounit ε ↔ ε = F.counit := by
  refine ⟨fun h => Mon.Hom.ext ?_, ?_⟩
  · exact (F.isUniversal (Canon.CoendCowedge.evaluations A)).unique (fun V _ => h V)
      fun V _ => F.ι_counitHom V
  · rintro rfl V _
    exact F.ι_counitHom V

end Published2.Links.CoendAlgebra

end
