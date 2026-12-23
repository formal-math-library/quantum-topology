/-
Finitely many classes of simple marked objects.
-/
import Canon.Lemmas.Bicategory.SimpleClassCount
import Canon.Lemmas.Bicategory.SimpleObjectFiniteness.Multiplicity
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InverseObjects
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveSign
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitBraided

/-!
# Simple marked objects

Let `s` be an involution of the unit of a fusion 2-category. The marks of a simple object are one
mark and its negative, so there are finitely many classes of simple marked objects.

## Main result

* `FurtherProofs.EmergentFermions.finite_equivalenceClasses_marked`
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [IsAlgClosed k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj}
  (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)

variable {μ} in
/-- Along an equivalence below from a marked object to a simple one, the mark is carried to the mark
of the latter or to its negative. -/
theorem exists_equivalence_marked (hD : IsFusionTwoCategory k MD) {Y Z : (marked μ).Obj}
    (hZ : Simple (𝟙 Z.obj)) (e : Bicategory.Equivalence Y.obj Z.obj) :
    ∃ κ : (marked μ).Mark Z.obj, (κ.1 = Z.mark.1 ∨ κ.1 = negCell Z.mark.1) ∧
      Nonempty (Bicategory.Equivalence Y ⟨Z.obj, κ⟩) := by
  have := hD.isLinear.toLocallyLinear
  let e' := Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm
  obtain ⟨κ, hκ, h⟩ := exists_isInvolutive_of_isEquivalence
    (e := e'.hom) ⟨e'.inv, ⟨e'.unit⟩, ⟨e'.counit⟩⟩ Y.mark.2
  have := MD.tensorUnit.isEquivalence_tensorLeft (.id _) Z.obj Z.obj
  have : Simple (𝟙 (MD.tensorObj MD.tensorUnit.unit Z.obj)) :=
    @Simple.of_iso _ _ _ _ _ (simple_obj ((tensorLeftBy MD.toTensorAssociator
      MD.tensorUnit.unit).mapFunctor Z.obj Z.obj) (𝟙 _)) (MD.tensorIdIso _ _).symm
  exact ⟨⟨κ, hκ⟩, eq_or_eq_neg_of_isInvolutive hD.isLinear
    (exists_smul_id_of_simple hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple) Z.mark.2 hκ,
      ⟨(marked μ).equivalence e (CellsCommute.inv (e := e') h) h⟩⟩

/-- **The simple marked objects have finitely many classes.** -/
theorem finite_equivalenceClasses_marked (hD : IsFusionTwoCategory k MD) :
    Finite (Quot fun X Y : {X : (marked μ).Obj // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  have := hD.isLinear.toLocallyLinear
  have := hD.isFiniteSemisimpleTwoCategory.finite_equivalenceClasses
  let F : (Quot fun X Y : {X : (marked μ).Obj // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) →
        Quot fun X Y : {X : D // Simple (𝟙 X)} => Nonempty (Bicategory.Equivalence X.1 Y.1) :=
    Quot.map (fun Y => ⟨Y.1.obj, (simple_id_marked_iff hD).1 Y.2⟩) fun _ _ ⟨e⟩ =>
      ⟨.mkOfAdjointifyCounit ((Restriction.homForget _ _).mapIso e.unit)
        ((Restriction.homForget _ _).mapIso e.counit)⟩
  refine Set.finite_univ_iff.1 (Set.Finite.of_finite_fibers F (Set.toFinite _) ?_)
  rintro _ ⟨⟨Z⟩, -, rfl⟩
  have hZ := (simple_id_marked_iff hD).1 Z.2
  have hfin : {κ : (marked μ).Mark Z.1.obj | κ.1 = Z.1.mark.1 ∨ κ.1 = negCell Z.1.mark.1}.Finite :=
    ((Set.finite_singleton _).insert _).preimage Subtype.val_injective.injOn
  refine (hfin.image fun κ =>
    Quot.mk _ ⟨⟨Z.1.obj, κ⟩, (simple_id_marked_iff hD).2 hZ⟩).subset ?_
  rintro ⟨Y⟩ ⟨-, hY⟩
  obtain ⟨e⟩ := ((equivalence_nonempty_equivalence _).quot_mk_eq_iff _ _).1 hY
  obtain ⟨κ, hκ, h⟩ := exists_equivalence_marked hD hZ e
  exact ⟨κ, hκ, (Quot.sound h).symm⟩

end FurtherProofs.EmergentFermions
