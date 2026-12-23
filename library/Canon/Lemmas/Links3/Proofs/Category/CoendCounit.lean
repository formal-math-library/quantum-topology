import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CoendDictionary
import Canon.Lemmas.Checks.CoendAlgebra.DualCoendCounit
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MomentMap

/-!
# The counit of the coend algebra: two versions that agree

A proof in the library takes the coend algebra of a braided category over the pairs `V* ⊗ V` and
maps it to the unit object by the evaluations (`Canon.CoendAlgebra.counitHom`).  Where every object
`X` has a left dual `X∨`, the maps at `V = X∨` make it the coend `∫^X X ⊗ X∨`, and the map is the
official counit of that coend (`TensorCat.IsCoendCounit`).
-/

universe v u

open CategoryTheory MonoidalCategory FactorizationHomology.Bridge

namespace Published3.Links.CoendCounit

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The proof's map is the official counit of the coend algebra. -/
theorem isCounit_counit (F : Canon.CoendAlgebra A) : (coendOfOther F).IsCounit F.counit :=
  fun V _ => F.ι_counitHom V

/-- In a braided category with left duals, a map from the coend `∫^X X ⊗ X∨` to the unit object is
the official counit exactly when it is the proof's. -/
theorem isCoendCounit_iff [LeftRigidCategory A] (F : Canon.CoendAlgebra A) (ε : F.pt ⟶ 𝟙_ A) :
    TensorCat.IsCoendCounit (𝟭 A) F.pt (Checks.DualCoendCounit.leg (coendOfOther F)) ε ↔
      ε = F.counitHom := by
  have h : TensorCat.IsCoendCounit (𝟭 A) F.pt (Checks.DualCoendCounit.leg (coendOfOther F))
      F.counitHom :=
    (Checks.DualCoendCounit.isCoendCounit_iff (coendOfOther F) F.counit).2 (isCounit_counit F)
  refine ⟨fun hε => ?_, fun hε => hε ▸ h⟩
  have hd : TensorCat.IsDinaturalDual (𝟭 A) fun X =>
      Checks.DualCoendCounit.leg (coendOfOther F) X ≫ ε := fun X Y f =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ε) (hε.1.1 f)).trans (Category.assoc _ _ _))
  exact (hε.1.2 _ hd).unique (fun _ => rfl) fun X => (h.2 X).trans (hε.2 X).symm

end Published3.Links.CoendCounit
