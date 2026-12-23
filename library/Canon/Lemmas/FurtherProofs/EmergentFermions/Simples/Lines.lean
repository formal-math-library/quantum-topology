import Canon.Lemmas.BraidedDualizability.ThreeCells.EndFunctor
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.Grouplike
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.InvertibleObject
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.TwoComponents

/-!
# The lines of a fusion 2-category with a fermion

In a fusion 2-category whose category of endomorphisms of the unit is completely anisotropic, the
endomorphisms of the unit act on every simple object by an equivalence with its endomorphisms. If
there are two simple endomorphisms of the unit, the identity and `ψ`, every simple object therefore
has two simple endomorphisms, the identity and the action of `ψ`.

## Main definitions and results

* `FurtherProofs.EmergentFermions.isEquivalence_orbit`
* `FurtherProofs.EmergentFermions.orbitNat`
* `FurtherProofs.EmergentFermions.orbitLines`
-/

universe w₀ w v u

open CategoryTheory Bicategory TensorCat HigherFusion HigherFusion.Reduction
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- The action of an endomorphism of the unit on an object. -/
abbrev orbit (X : B) : EndMonoidal M.tensorUnit.unit ⥤ EndMonoidal X :=
  orbitFunctor (ModuleTwoCategory.regular M) X

/-- The action of an endomorphism of the unit commutes with 1-morphisms. -/
def orbitNat (γ : EndMonoidal M.tensorUnit.unit) {X Y : B} (u : X ⟶ Y) :
    (orbit M X).obj γ ≫ u ≅ u ≫ (orbit M Y).obj γ :=
  α_ _ _ _ ≪≫ whiskerLeftIso (M.lInv X) (α_ _ _ _ ≪≫ whiskerLeftIso _ (M.tensorUnit.lNat u).symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (M.interchange γ u ≪≫ (M.interchange' γ u).symm) _ ≪≫
    α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (M.tensorUnit.leftUnitor.inv.naturality u).symm _ ≪≫ α_ _ _ _

/-- The endomorphisms of the unit act on an invertible object by an equivalence. -/
theorem isEquivalence_orbit {X Y : B} (h : Equivalent B M.tensorUnit.unit (M.tensorObj X Y))
    (h' : Equivalent B M.tensorUnit.unit (M.tensorObj Y X)) : (orbit M X).IsEquivalence := by
  have h1 : (tensorRightEnd (ModuleTwoCategory.regular M) X).IsEquivalence :=
    isEquivalence_tensorRightBy M h h' M.tensorUnit.unit M.tensorUnit.unit
  have h2 : (leftUnitEquivalence (ModuleTwoCategory.regular M) X).endFunctor.IsEquivalence :=
    BraidedDualizability.ThreeCells.isEquivalence_conjEndFunctor _
  exact inferInstanceAs (tensorRightEnd (ModuleTwoCategory.regular M) X ⋙
    (leftUnitEquivalence (ModuleTwoCategory.regular M) X).endFunctor).IsEquivalence

variable {M} {k : Type w₀} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] (hC : IsFusionTwoCategory k M) [IsAlgClosed k]
  [CharZero k] (θ : M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit)
  (hA : letI := UnitBraiding.endSwapBraided M.tensorUnit θ
    IsCompletelyAnisotropic k (EndMonoidal M.tensorUnit.unit))

include hC hA

/-- With completely anisotropic line operators the endomorphisms of the unit act on every simple
object by an equivalence. -/
theorem isEquivalence_orbit_of_simple (X : B) [Simple (𝟙 X)] : (orbit M X).IsEquivalence := by
  obtain ⟨Y, -, h, h'⟩ := exists_inverse_of_completelyAnisotropic hC θ hA X
  exact isEquivalence_orbit M (equivalent_symm h') (equivalent_symm h)

/-- The lines of a fusion 2-category with two simple line operators, the identity and `ψ`: the
action of `ψ` on the objects. -/
def orbitLines {ψ : EndMonoidal M.tensorUnit.unit}
    (h1 : IsEmpty (ψ ≅ MonoidalCategoryStruct.tensorUnit (EndMonoidal M.tensorUnit.unit)))
    (h2 : Nonempty (MonoidalCategoryStruct.tensorObj ψ ψ ≅
      MonoidalCategoryStruct.tensorUnit (EndMonoidal M.tensorUnit.unit)))
    (h3 : ∀ e : EndMonoidal M.tensorUnit.unit, Simple e →
      Nonempty (e ≅ MonoidalCategoryStruct.tensorUnit (EndMonoidal M.tensorUnit.unit)) ∨
        Nonempty (e ≅ ψ)) : LineFamily B where
  p X := (orbit M X).obj ψ
  natural u := ⟨orbitNat M ψ u⟩
  square X := h2.map fun i => Functor.Monoidal.μIso (orbit M X) ψ ψ ≪≫ (orbit M X).mapIso i ≪≫
    (Functor.Monoidal.εIso (orbit M X)).symm
  ne_id X hX := by
    have := isEquivalence_orbit_of_simple hC θ hA X
    exact ⟨fun i => h1.false ((orbit M X).preimageIso (i ≪≫ Functor.Monoidal.εIso (orbit M X)))⟩
  simple X hX e he := by
    have := isEquivalence_orbit_of_simple hC θ hA X
    let E := (orbit M X).asEquivalence
    have : Simple (E.inverse.obj e) := simple_obj E.inverse e
    refine (h3 (E.inverse.obj e) this).imp (fun ⟨i⟩ => ?_) fun ⟨i⟩ => ?_
    · exact ⟨(E.counitIso.app e).symm ≪≫ (orbit M X).mapIso i ≪≫
        (Functor.Monoidal.εIso (orbit M X)).symm⟩
    · exact ⟨(E.counitIso.app e).symm ≪≫ (orbit M X).mapIso i⟩

end FurtherProofs.EmergentFermions

end
