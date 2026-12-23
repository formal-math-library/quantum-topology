import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Fibre products of group objects

The underlying object of a fibre product of group objects of a cartesian monoidal category `C` is
the fibre product in `C` of the underlying objects.  For `C = Type` this counts the points of a
fibre product of groups, and the counts are worked out for the sign homomorphism `S₃ → {±1}`.

* `CategoryTheory.Grp.pullbackXIso`: the comparison isomorphism, with its projections.
* `CategoryTheory.Grp.natCard_pullback_X`: the number of points of a fibre product of groups.
* `CategoryTheory.Grp.unitHom`: the unit section of a group object, a homomorphism from the
  trivial group object, and the fibre products formed with it.
* `CategoryTheory.Grp.SignExample`: the groups `S₃` and `{±1}` as group objects of `Type`, the
  sign homomorphism between them, and the numbers of points of the fibre products it forms.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

noncomputable section

namespace CategoryTheory.Grp

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]

/-- The underlying object of a fibre product of group objects is the fibre product of the
underlying objects. -/
def pullbackXIso {A B D : Grp C} (f : A ⟶ D) (g : B ⟶ D) :
    (pullback f g).X ≅ pullback f.hom.hom g.hom.hom :=
  PreservesPullback.iso (Grp.forget C) f g

/-- The isomorphism `CategoryTheory.Grp.pullbackXIso` followed by the first projection of the fibre
product of the underlying objects is the underlying morphism of the first projection. -/
@[reassoc]
theorem pullbackXIso_hom_fst {A B D : Grp C} (f : A ⟶ D) (g : B ⟶ D) :
    (pullbackXIso f g).hom ≫ pullback.fst f.hom.hom g.hom.hom = (pullback.fst f g).hom.hom :=
  PreservesPullback.iso_hom_fst (Grp.forget C) f g

/-- The isomorphism `CategoryTheory.Grp.pullbackXIso` followed by the second projection of the fibre
product of the underlying objects is the underlying morphism of the second projection. -/
@[reassoc]
theorem pullbackXIso_hom_snd {A B D : Grp C} (f : A ⟶ D) (g : B ⟶ D) :
    (pullbackXIso f g).hom ≫ pullback.snd f.hom.hom g.hom.hom = (pullback.snd f g).hom.hom :=
  PreservesPullback.iso_hom_snd (Grp.forget C) f g

/-- The unit section `η : 𝟙 ⟶ H` of a group object, a homomorphism from the trivial group
object. -/
def unitHom (H : Grp C) : Grp.mk (𝟙_ C) ⟶ H := Grp.ofHom η[H.X]

section UnitHom

variable {G H : Grp C} (f : G ⟶ H)

/-- The first projection of the fibre product of `f` and the unit section, followed by `f`,
factors through the unit of `H`. -/
theorem fst_unitHom_comp : (pullback.fst f (unitHom H)).hom.hom ≫ f.hom.hom =
    (pullback.snd f (unitHom H)).hom.hom ≫ η[H.X] :=
  congrArg (fun φ : pullback f (unitHom H) ⟶ H => φ.hom.hom) pullback.condition

/-- The first projection of the fibre product of `f` and the unit section is a monomorphism
of `C`. -/
theorem mono_fst_unitHom : Mono (pullback.fst f (unitHom H)).hom.hom := by
  rw [← pullbackXIso_hom_fst]
  have : Mono (pullback.fst f.hom.hom (unitHom H).hom.hom) :=
    inferInstanceAs (Mono (pullback.fst f.hom.hom η[H.X]))
  infer_instance

/-- On `T`-points the first projection of the fibre product of `f` and the unit section is
injective. -/
theorem injective_fst_unitHom_points (T : C) :
    Function.Injective (IsMonHom.monoidHom (pullback.fst f (unitHom H)).hom.hom T) := by
  have := mono_fst_unitHom f
  intro a b hab
  exact (cancel_mono (pullback.fst f (unitHom H)).hom.hom).1 hab

/-- On `T`-points the image of the first projection of the fibre product of `f` and the unit
section is the kernel of the homomorphism of groups induced by `f`. -/
theorem range_fst_unitHom_points (T : C) :
    (IsMonHom.monoidHom (pullback.fst f (unitHom H)).hom.hom T).range =
      (IsMonHom.monoidHom f.hom.hom T).ker := by
  ext g
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨a, rfl⟩
    change (a ≫ (pullback.fst f (unitHom H)).hom.hom) ≫ f.hom.hom = 1
    rw [Category.assoc, fst_unitHom_comp, ← Category.assoc,
      toUnit_unique (a ≫ (pullback.snd f (unitHom H)).hom.hom) (toUnit T), Hom.one_def]
  · intro hg
    have hg' : g ≫ f.hom.hom = toUnit T ≫ (unitHom H).hom.hom := hg.trans Hom.one_def
    refine ⟨pullback.lift g (toUnit T) hg' ≫ (pullbackXIso f (unitHom H)).inv, ?_⟩
    change (pullback.lift g (toUnit T) hg' ≫ (pullbackXIso f (unitHom H)).inv) ≫
      (pullback.fst f (unitHom H)).hom.hom = g
    rw [← pullbackXIso_hom_fst, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]

/-- The fibre product of the identity of `G` and the unit section is the trivial group
object. -/
theorem isZero_pullback_id_unitHom (G : Grp C) : IsZero (pullback (𝟙 G) (unitHom G)) := by
  have h : IsIso (pullback.snd (𝟙 G) (unitHom G)) :=
    pullback_snd_iso_of_left_iso (𝟙 G) (unitHom G)
  exact (isZero_trivial C).of_iso (@asIso _ _ _ _ (pullback.snd (𝟙 G) (unitHom G)) h)

/-- The first projection of the fibre product of a homomorphism that factors through the
trivial group object and the unit section is an isomorphism. -/
theorem isIso_fst_unitHom_of_trivial (z : G ⟶ Grp.mk (𝟙_ C)) :
    IsIso (pullback.fst (z ≫ unitHom H) (unitHom H)) :=
  ⟨⟨pullback.lift (𝟙 G) z (Category.id_comp _), pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp])
      ((isZero_trivial C).eq_of_tgt _ _), pullback.lift_fst _ _ _⟩⟩

end UnitHom

section Over

variable {D : Type u} [Category.{v} D] [HasPullbacks D] {S : D}
  [CartesianMonoidalCategory (Over S)] {G H : Grp (Over S)} (f : G ⟶ H)

/-- For group objects over `S`, the fibre product of `f` and the unit section lies over the
fibre product of the underlying morphisms of `f` and of the unit section `S ⟶ H`, with its
first projection and with its second projection as the structure morphism. -/
theorem exists_iso_left_pullback_unitHom :
    ∃ e : (pullback f (unitHom H)).X.left ≅ pullback f.hom.hom.left η[H.X].left,
      e.hom ≫ pullback.fst _ _ = (pullback.fst f (unitHom H)).hom.hom.left ∧
      e.hom ≫ pullback.snd _ _ = (pullback.snd f (unitHom H)).hom.hom.left := by
  refine ⟨((Over.forget S).mapIso (pullbackXIso f (unitHom H))).trans
    (PreservesPullback.iso (Over.forget S) f.hom.hom (unitHom H).hom.hom), ?_, ?_⟩
  · change ((Over.forget S).map (pullbackXIso f (unitHom H)).hom ≫
        (PreservesPullback.iso (Over.forget S) f.hom.hom (unitHom H).hom.hom).hom) ≫
      pullback.fst ((Over.forget S).map f.hom.hom) ((Over.forget S).map (unitHom H).hom.hom) =
        (Over.forget S).map (pullback.fst f (unitHom H)).hom.hom
    rw [Category.assoc, PreservesPullback.iso_hom_fst, ← Functor.map_comp, pullbackXIso_hom_fst]
  · change ((Over.forget S).map (pullbackXIso f (unitHom H)).hom ≫
        (PreservesPullback.iso (Over.forget S) f.hom.hom (unitHom H).hom.hom).hom) ≫
      pullback.snd ((Over.forget S).map f.hom.hom) ((Over.forget S).map (unitHom H).hom.hom) =
        (Over.forget S).map (pullback.snd f (unitHom H)).hom.hom
    rw [Category.assoc, PreservesPullback.iso_hom_snd, ← Functor.map_comp, pullbackXIso_hom_snd]

end Over

/-- The number of points of a fibre product of groups. -/
theorem natCard_pullback_X {A B D : Grp (Type u)} (f : A ⟶ D) (g : B ⟶ D) :
    Nat.card (pullback f g).X = Nat.card {p : A.X × B.X // f.hom.hom p.1 = g.hom.hom p.2} :=
  Nat.card_congr ((pullbackXIso f g).toEquiv.trans
    (Types.pullbackIsoPullback f.hom.hom g.hom.hom).toEquiv)

namespace SignExample

/-- The symmetric group `S₃` as a group object of `Type`. -/
def permThree : Grp Type :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- The group `{±1} = ℤˣ` as a group object of `Type`. -/
def unitsInt : Grp Type :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of ℤˣ)

/-- The sign homomorphism `S₃ → {±1}` as a homomorphism of group objects of `Type`. -/
def sign : permThree ⟶ unitsInt :=
  GrpTypeEquivalenceGrp.inverse.map (GrpCat.ofHom Equiv.Perm.sign)

/-- There are `3` even permutations of three letters. -/
theorem natCard_even : Nat.card {p : Equiv.Perm (Fin 3) × PUnit // Equiv.Perm.sign p.1 = 1} = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- There are `18` pairs of permutations of three letters with the same sign. -/
theorem natCard_same_sign : Nat.card {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) //
    Equiv.Perm.sign p.1 = Equiv.Perm.sign p.2} = 18 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- The fibre product of `sign` and the unit section of `{±1}` has `3` points. -/
theorem natCard_pullback_sign_unit : Nat.card (pullback sign (unitHom unitsInt)).X = 3 :=
  (natCard_pullback_X _ _).trans natCard_even

/-- The fibre product of `sign` with itself has `18` points. -/
theorem natCard_pullback_sign_sign : Nat.card (pullback sign sign).X = 18 :=
  (natCard_pullback_X _ _).trans natCard_same_sign

/-- The fibre product of the unit section of `{±1}` with itself has `1` point. -/
theorem natCard_pullback_unit_unit :
    Nat.card (pullback (unitHom unitsInt) (unitHom unitsInt)).X = 1 := by
  refine (natCard_pullback_X _ _).trans ?_
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (Prod.ext (Subsingleton.elim (α := PUnit) _ _)
    (Subsingleton.elim (α := PUnit) _ _))⟩, ⟨⟨(PUnit.unit, PUnit.unit), rfl⟩⟩⟩

/-- There are `6` pairs of a permutation of three letters and its sign. -/
theorem natCard_graph : Nat.card {p : Equiv.Perm (Fin 3) × ℤˣ // Equiv.Perm.sign p.1 = p.2} = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- The fibre product of `sign` and the identity of `{±1}` has `6` points. -/
theorem natCard_pullback_sign_id : Nat.card (pullback sign (𝟙 unitsInt)).X = 6 :=
  (natCard_pullback_X _ _).trans natCard_graph

end SignExample

end CategoryTheory.Grp

end
