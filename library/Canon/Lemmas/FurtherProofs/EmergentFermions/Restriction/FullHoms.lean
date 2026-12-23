/-
1-morphisms of the centre among all 1-morphisms between marked objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.TrivialisedCentral

/-!
# 1-morphisms between extended half-braided objects

Half-braided objects among the marked objects of a restriction extend to all 1-morphisms between
marked objects when their double half-braidings with the unit are trivialised. A 1-morphism of the
centre between extended objects that belongs to the class is one between the given objects, and it
commutes with the trivialisations at one mark of the unit if it does so with those at the other.

## Main definition and results

* `FurtherProofs.EmergentFermions.Restriction.evenHom`: the 1-morphism between the given objects.
* `FurtherProofs.EmergentFermions.Restriction.squareComm_evenHom`
* `FurtherProofs.EmergentFermions.Restriction.isEquivalence_lift_trivialisedCentral`: when the
  extended central homomorphism is an equivalence on 1-morphisms.
-/

universe x w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Restriction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}
  {U : CentreUnit MC} {X X' : HalfBraided R.monoidal}
  {q : (MarkedBraiding.ofHalfBraiding X.braiding).Extension}
  {q' : (MarkedBraiding.ofHalfBraiding X'.braiding).Extension}

set_option backward.isDefEq.lazyWhnfCore false in
/-- **1-morphisms between extended half-braided objects restrict**, if they belong to the class. -/
def evenHom (g : fullBraided q ⟶ fullBraided q')
    (hg : R.Mem X.obj.mark X'.obj.mark (Hom.hom (R := R.full) (TwoHalfBraiding.Hom.hom g))) :
    X ⟶ X' where
  hom := ⟨Hom.hom (R := R.full) (TwoHalfBraiding.Hom.hom g), hg⟩
  cell y := iso (isoBelow (R := R.full) (TwoHalfBraiding.Hom.cell g ⟨y.obj, y.mark⟩))
  natural {y z} f := by
    let f' : (⟨y.obj, y.mark⟩ : R.full.Obj) ⟶ ⟨z.obj, z.mark⟩ := ⟨Hom.hom (R := R) f, trivial⟩
    have hf : R.Mem y.mark z.mark (Hom.hom (R := R) f) := Hom.mem f
    have e := fullBraiding_squares q f' hf
    have e' := fullBraiding_squares q' f' hf
    have h : _ ◁ _ ≫ (pasteNat ((fullBraiding q).squares f') _).hom =
        (pasteNat _ ((fullBraiding q').squares f')).hom ≫ _ := TwoHalfBraiding.Hom.natural g f'
    rw [e, e'] at h
    exact Cell.ext (congrArg (Cell.val (R := R.full)) h)
  monoidal y z := Cell.ext (congrArg (Cell.val (R := R.full))
    (TwoHalfBraiding.Hom.monoidal g ⟨y.obj, y.mark⟩ ⟨z.obj, z.mark⟩))

variable (U) in
/-- The identities between two marks of the unit are inverse to each other. -/
def changeUnitMarkRetraction (u u' : R.Mark MC.tensorUnit.unit) :
    PointRetraction (fullUnit U u) (fullUnit U u') where
  point := changeUnitMark U u u'
  back := changeUnitMark U u' u
  sec := ⟨⟨(λ_ (𝟙 MC.tensorUnit.unit)).inv⟩, fun y =>
    Cell.ext ((λ_ (𝟙 (⟨_, U.braiding⟩ : HalfBraided MC))).inv.2 y.obj)⟩
  ret := ⟨⟨(λ_ (𝟙 MC.tensorUnit.unit)).hom⟩, fun y =>
    Cell.ext ((λ_ (𝟙 (⟨_, U.braiding⟩ : HalfBraided MC))).hom.2 y.obj)⟩
  sec_ret := Subtype.ext (Cell.ext (λ_ (𝟙 MC.tensorUnit.unit)).inv_hom_id)

variable {u : R.Mark MC.tensorUnit.unit} {h₀ : R.Admits R.unitObj U.braiding}
  {h₁ : R.Admits ⟨MC.tensorUnit.unit, u⟩ U.braiding}
  {t₀ : X.braiding.app (unitWith h₀).obj ≫ (unitWith h₀).braiding.app X.obj ≅ 𝟙 _}
  {t₁ : X.braiding.app (unitWith h₁).obj ≫ (unitWith h₁).braiding.app X.obj ≅ 𝟙 _}
  {t₀' : X'.braiding.app (unitWith h₀).obj ≫ (unitWith h₀).braiding.app X'.obj ≅ 𝟙 _}
  {t₁' : X'.braiding.app (unitWith h₁).obj ≫ (unitWith h₁).braiding.app X'.obj ≅ 𝟙 _}

/-- A restricted 1-morphism commutes with the trivialisations at one mark of the unit if it does so
with those at the other. -/
theorem squareComm_evenHom (hq : q.Joins t₀ t₁) (hq' : q'.Joins t₀' t₁')
    {g : fullBraided q ⟶ fullBraided q'}
    {hg : R.Mem X.obj.mark X'.obj.mark (Hom.hom (R := R.full) (TwoHalfBraiding.Hom.hom g))}
    (h : SquareComm (doubleSquare (evenHom g hg) (unitWith h₀)) (idNat _) t₀.hom t₀'.hom) :
    SquareComm (doubleSquare (evenHom g hg) (unitWith h₁)) (idNat _) t₁.hom t₁'.hom := by
  have H := squareComm_doubleSquare_of_point (changeUnitMarkRetraction U R.unitMark u) g
    (t := fullIso q t₀) (u := fullIso q' t₀') (t' := fullIso q t₁) (u' := fullIso q' t₁')
    (Cell.ext hq) (Cell.ext hq') (Cell.ext (congrArg (Cell.val (R := R)) h))
  exact Cell.ext (congrArg (Cell.val (R := R.full)) H)

variable [∀ a b : M, Preadditive (a ⟶ b)] {P : R.Parity} {k : Type*} [Field k]
  [∀ a b : M, Linear k (a ⟶ b)] (hC : MC.IsLinear k) (hu : P.Opposite R.unitMark u)
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br R.monoidal}
  {q : ∀ b, (MarkedBraiding.ofHalfBraiding (K.halfBraiding b)).Extension}
  {t₀ : Trivialisation K (unitWith h₀)} {t₁ : Trivialisation K (unitWith h₁)}
  (L : TensorLaws R.full.monoidal)
  (hq : ∀ b, (q b).Joins (X := (toHalfBraided K).obj b) (t₀.iso b) (t₁.iso b))

/-- **The extended central homomorphism is an equivalence on 1-morphisms** from `b` to `b'` if the
given one is full and faithful on 2-morphisms and reaches all restricted 1-morphisms. -/
theorem isEquivalence_lift_trivialisedCentral {b b' : Z} (hf : (K.lift b b').Full)
    (hf' : (K.lift b b').Faithful)
    (h : ∀ g : fullBraided (X := (toHalfBraided K).obj b) (q b) ⟶
        fullBraided (X := (toHalfBraided K).obj b') (q b'),
      ∃ hg, ∃ a : b ⟶ b', Nonempty ((K.lift b b').obj a ≅ evenHom g hg)) :
    ((trivialisedCentral hC hu L hq).lift b b').IsEquivalence where
  full := full_lift_fullCentral (hf := cellNatural_fullCell hC hu hq) hf
  faithful := faithful_lift_fullCentral (hf := cellNatural_fullCell hC hu hq) hf'
  essSurj := ⟨fun g => by
    obtain ⟨_, a, ⟨e⟩⟩ := h g
    refine ⟨a, ⟨⟨⟨⟨Cell.val (R := R) e.hom.1⟩, fun y => Cell.ext (congrArg (Cell.val (R := R))
      (e.hom.2 ⟨y.obj, y.mark⟩))⟩, ⟨⟨Cell.val (R := R) e.inv.1⟩, fun y =>
      Cell.ext (congrArg (Cell.val (R := R)) (e.inv.2 ⟨y.obj, y.mark⟩))⟩, ?_, ?_⟩⟩⟩
    · exact Subtype.ext (Cell.ext (congrArg (fun η => Cell.val (R := R) η.1) e.hom_inv_id))
    · exact Subtype.ext (Cell.ext (congrArg (fun η => Cell.val (R := R) η.1) e.inv_hom_id))⟩

end FurtherProofs.EmergentFermions.Restriction
