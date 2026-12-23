/-
Drinfeld centres among the marked objects with all 1-morphisms.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.ChosenMarks
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.FullNatural

/-!
# The Drinfeld centre of the marked objects with all 1-morphisms

If every object of a monoidal bicategory has a mark, its Drinfeld centre is also that of the marked
objects with all 1-morphisms between them, by the restricted half-braidings.

## Main definitions and results

* `FurtherProofs.EmergentFermions.Restriction.restricted`: restricted half-braided objects.
* `FurtherProofs.EmergentFermions.Restriction.isDrinfeldCentre_full`
-/

universe x w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Restriction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}

/-- A half-braided object with a mark, among all 1-morphisms between marked objects. -/
def restricted (X : R.full.Obj) (h : TwoHalfBraiding MC X.obj) : HalfBraided R.full.monoidal :=
  ⟨X, halfBraiding h ⟨fun _ => trivial, fun _ _ _ => trivial⟩⟩

variable {X Y : R.full.Obj} {h : TwoHalfBraiding MC X.obj} {h' : TwoHalfBraiding MC Y.obj}

/-- A 1-morphism of the centre, among all 1-morphisms between marked objects. -/
def restrictedHom (f : TwoHalfBraiding.Hom h h') : restricted X h ⟶ restricted Y h' where
  hom := ⟨f.hom, trivial⟩
  cell y := iso (f.cell y.obj)
  natural g := Cell.ext (f.natural (Hom.hom g))
  monoidal y z := Cell.ext (f.monoidal y.obj z.obj)

/-- The cells of a 1-morphism between restricted half-braided objects do not depend on the mark. -/
theorem cell_eq_of_restricted (g : restricted X h ⟶ restricted Y h') {y : M}
    (s s' : R.full.Mark y) :
    isoBelow (R := R.full) (TwoHalfBraiding.Hom.cell g ⟨y, s⟩) =
      isoBelow (R := R.full) (TwoHalfBraiding.Hom.cell g ⟨y, s'⟩) := by
  have h₁ : CellsCommute h.squares h'.squares (𝟙 y)
      (isoBelow (R := R.full) (TwoHalfBraiding.Hom.cell g ⟨y, s⟩))
      (isoBelow (R := R.full) (TwoHalfBraiding.Hom.cell g ⟨y, s'⟩)) :=
    congrArg (Cell.val (R := R.full)) (TwoHalfBraiding.Hom.natural g (changeMark s s'))
  exact CellsCommute.source_unique (X := ⟨X.obj, h⟩) (X' := ⟨Y.obj, h'⟩) (.id y) h₁
    (cellsCommute_id (X := ⟨X.obj, h⟩) (X' := ⟨Y.obj, h'⟩) _)

/-- 1-morphisms between restricted half-braided objects are restricted. -/
theorem exists_restrictedHom (hm : ∀ y : M, Nonempty (R.Mark y))
    (g : restricted X h ⟶ restricted Y h') :
    ∃ f : TwoHalfBraiding.Hom h h', Nonempty (restrictedHom f ≅ g) := by
  let m (y : M) : R.full.Mark y := (hm y).some
  have hc {y : M} (s : R.full.Mark y) := cell_eq_of_restricted g s (m y)
  let f : TwoHalfBraiding.Hom h h' :=
    { hom := Hom.hom (R := R.full) (TwoHalfBraiding.Hom.hom g)
      cell y := isoBelow (R := R.full) (TwoHalfBraiding.Hom.cell g ⟨y, m y⟩)
      natural {y z} k := congrArg (Cell.val (R := R.full)) (TwoHalfBraiding.Hom.natural g
        (x := ⟨y, m y⟩) (x' := ⟨z, m z⟩) ⟨k, trivial⟩)
      monoidal y z := by
        unfold cellAtTensor
        beta_reduce
        rw [cell_eq_of_restricted g (m (MC.tensorObj y z)) (R.full.tensorMark (m y) (m z))]
        exact congrArg (Cell.val (R := R.full)) (TwoHalfBraiding.Hom.monoidal g ⟨y, m y⟩ ⟨z, m z⟩) }
  have e : (restrictedHom f).cell = TwoHalfBraiding.Hom.cell g := funext fun y =>
    Iso.ext (Cell.ext (congrArg Iso.hom (cell_eq_of_restricted g (m y.obj) y.mark)))
  exact ⟨f, ⟨HalfBraided.isoMk (f := restrictedHom f) (g := g) (Iso.refl _)
    (e ▸ CellCompatible.id (restrictedHom f).cell)⟩⟩

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} (K : CentralHomomorphism Br MC)

/-- Marks are no condition for all 1-morphisms. -/
theorem fullLifts (m : ∀ z, R.full.Mark (K.obj z)) : R.full.Lifts K m :=
  ⟨⟨fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial, trivial, trivial⟩,
    fun _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩⟩

variable {K}

/-- **A Drinfeld centre is one of the marked objects with all 1-morphisms** if every object has a
mark. -/
theorem isDrinfeldCentre_full (hK : K.IsDrinfeldCentre) (hm : ∀ y : M, Nonempty (R.Mark y))
    (m : ∀ z, R.full.Mark (K.obj z)) : (fullLifts K m).central.IsDrinfeldCentre where
  exists_equivalence X h := by
    obtain ⟨h', f, hf⟩ := exists_isEquivalence_restricted hm ⟨X, h⟩
    obtain ⟨b, g, e, he⟩ := hK.exists_equivalence X.obj h'
    have hg : Bicategory.IsEquivalence (restrictedHom (X := ⟨K.obj b, m b⟩) g) := by
      refine isEquivalence_of_below _ ?_
      let E := R.full.equivalence (X := ⟨K.obj b, m b⟩) (Y := X) e trivial trivial
      have hE : Bicategory.IsEquivalence E.hom := ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩
      exact (Hom.ext he : E.hom = TwoHalfBraiding.Hom.hom (restrictedHom g)) ▸ hE
    obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := (hg.comp hf).map' (HalfBraided.forget _)
    exact ⟨b, restrictedHom (X := ⟨K.obj b, m b⟩) g ≫ f,
      Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩
  isEquivalence_lift b b' := by
    have := hK.isEquivalence_lift b b'
    refine { faithful := ⟨fun {f g η θ} h => ?_⟩, full := ⟨fun {f g} ψ => ?_⟩,
             essSurj := ⟨fun φ => ?_⟩ }
    · exact (K.lift b b').map_injective
        (Subtype.ext (congrArg (fun η => Cell.val (R := R.full) η.1) h))
    · obtain ⟨η, hη⟩ := (K.lift b b').map_surjective (X := f) (Y := g)
        ⟨Cell.val (R := R.full) ψ.1, fun y =>
          congrArg (Cell.val (R := R.full)) (ψ.2 ⟨y, (hm y).some⟩)⟩
      exact ⟨η, Subtype.ext (Cell.ext (congrArg Subtype.val hη))⟩
    · obtain ⟨f, ⟨i⟩⟩ := exists_restrictedHom hm (X := ⟨K.obj b, m b⟩) (Y := ⟨K.obj b', m b'⟩)
        (h := K.halfBraiding b) (h' := K.halfBraiding b') φ
      let j := (K.lift b b').objObjPreimageIso f
      let j' : ((fullLifts K m).central.lift b b').obj ((K.lift b b').objPreimage f) ≅
          restrictedHom (X := ⟨K.obj b, m b⟩) (Y := ⟨K.obj b', m b'⟩) f :=
        ⟨⟨⟨j.hom.1⟩, fun y => Cell.ext (j.hom.2 y.obj)⟩,
          ⟨⟨j.inv.1⟩, fun y => Cell.ext (j.inv.2 y.obj)⟩,
          Subtype.ext (Cell.ext (congrArg Subtype.val j.hom_inv_id)),
          Subtype.ext (Cell.ext (congrArg Subtype.val j.inv_hom_id))⟩
      exact ⟨_, ⟨j' ≪≫ i⟩⟩

end FurtherProofs.EmergentFermions.Restriction

end
