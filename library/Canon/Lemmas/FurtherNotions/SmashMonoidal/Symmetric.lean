import Canon.Lemmas.FurtherNotions.SmashMonoidal.Monoids
import Canon.FurtherNotions.CommutativeRingSpectrum
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Commutative orthogonal ring spectra are commutative monoids

The exchange `x ∧ y ↦ y ∧ x` makes the monoidal category of orthogonal spectra symmetric.  Its
commutative monoids are the commutative orthogonal ring spectra.

## Main definition

* `OrthogonalSpectrum.SmashMonoidal.symmetricCategory`: this symmetric monoidal category.

## Main result

* `OrthogonalSpectrum.SmashMonoidal.exists_equivalence_commMon`: **commutative orthogonal ring
  spectra are the commutative monoids** for the smash product.
-/

open ComplementaryLemmas ComplementaryLemmas.OrthogonalSmash CategoryTheory MatrixGroupSpectrum MonoidalCategory
open FurtherNotions

noncomputable section

namespace OrthogonalSpectrum.SmashMonoidal

section Twist

variable {X Y Z X' Y' : OrthogonalSpectrum.{0}}

theorem smashMap_twist (f : X ⟶ X') (g : Y ⟶ Y') :
    smashMap f g ≫ twist X' Y' = twist X Y ≫ smashMap g f :=
  smash_ext fun n m k h x y => by
    have h' : m + n = k := by omega
    simp only [comp_f, smashMap_tmul, twist_map h h', MatrixGroupSpectrum.Hom.f_act]

variable (X Y Z) in
theorem twist_hexagon :
    assocHom X Y Z ≫ twist X (smash Y Z) ≫ assocHom Y Z X =
      smashMap (twist X Y) (𝟙 Z) ≫ assocHom Y X Z ≫ smashMap (𝟙 Y) (twist X Z) :=
  smash_ext₃ fun n m p k l h₁ h₂ x y z => by
    have e₁ : m + n = k := by omega
    have e₂ : n + (m + p) = l := by omega
    have e₃ : m + p + n = l := by omega
    have e₄ : p + n = n + p := Nat.add_comm p n
    have e₅ : m + (n + p) = l := by omega
    simp only [comp_f, assocHom_tmul h₁ h₂ rfl e₂, twist_map e₂ e₃, smashMap_tmul, twist_map h₁ e₁,
      act_tmul, MatrixGroupSpectrum.Hom.f_act, assocHom_tmul rfl e₃ e₄ e₅,
      assocHom_tmul e₁ h₂ rfl e₅, twist_map rfl e₄, tmul_act, ← (smash Y (smash Z X)).act_mul]
    refine congrArg ((smash Y (smash Z X)).act l · _) (orthogonal_ext fun w => ?_)
    obtain ⟨a, w, rfl⟩ := exists_join e₅ w
    obtain ⟨b, c, rfl⟩ := exists_join e₄ w
    rw [mul_mulVec, blockSum_join, exchange_zero_join e₄ rfl, ← join_join rfl e₃ e₄ e₅,
      exchange_zero_join e₃ e₂, OneMemClass.coe_one, Matrix.one_mulVec, ← join_join e₁ h₂ rfl e₅,
      blockSum_join, exchange_zero_join e₁ h₁, OneMemClass.coe_one, Matrix.one_mulVec,
      join_join h₁ h₂ rfl e₂]

end Twist

/-- The isomorphism `x ∧ y ↦ y ∧ x`, up to the order of the coordinates. -/
def exchangeFactors (X Y : ConvenientSpectrum.{0}) : X ⊗ Y ≅ Y ⊗ X :=
  ObjectProperty.isoMk _ (twistIso X.obj Y.obj)

theorem exchangeFactors_hexagon (X Y Z : ConvenientSpectrum.{0}) :
    α_ X Y Z ≪≫ exchangeFactors X (Y ⊗ Z) ≪≫ α_ Y Z X =
      whiskerRightIso (exchangeFactors X Y) Z ≪≫ α_ Y X Z ≪≫
        whiskerLeftIso Y (exchangeFactors X Z) :=
  Iso.ext (ObjectProperty.hom_ext _ (twist_hexagon X.obj Y.obj Z.obj))

/-- **The smash product of orthogonal spectra is symmetric.** -/
instance symmetricCategory : SymmetricCategory ConvenientSpectrum.{0} where
  braiding := exchangeFactors
  braiding_naturality_right X _ _ f := ObjectProperty.hom_ext _ (smashMap_twist (𝟙 X.obj) f.hom)
  braiding_naturality_left f Z := ObjectProperty.hom_ext _ (smashMap_twist f.hom (𝟙 Z.obj))
  hexagon_forward X Y Z := congrArg Iso.hom (exchangeFactors_hexagon X Y Z)
  hexagon_reverse X Y Z := (Category.assoc _ _ _).symm.trans
    ((congrArg Iso.inv (exchangeFactors_hexagon Z X Y)).trans (Category.assoc _ _ _))
  symmetry X Y := (exchangeFactors X Y).hom_inv_id

/-- A map out of `X ∧ X` is unchanged by the exchange exactly when it takes `x ∧ y` and `y ∧ x` to
the same element, up to the order of the coordinates. -/
theorem twist_comp_eq_iff {X Y : OrthogonalSpectrum.{0}} {φ : smash X X ⟶ Y} :
    twist X X ≫ φ = φ ↔ ∀ n m k (h : n + m = k) (h' : m + n = k) (x : X.X n) (y : X.X m),
      φ.f k (tmul h x y) = Y.act k (blockSwap n m k h) (φ.f k (tmul h' y x)) := by
  have key {n m k : ℕ} (h : n + m = k) (h' : m + n = k) (x : X.X n) (y : X.X m) :
      (twist X X ≫ φ).f k (tmul h x y) = Y.act k (blockSwap n m k h) (φ.f k (tmul h' y x)) := by
    rw [comp_f, twist_map h h', φ.f_act, blockSwap_eq_exchange]
  exact ⟨fun e n m k h h' x y => (congrArg (·.f k (tmul h x y)) e).symm.trans (key h h' x y),
    fun e => smash_ext fun n m k h x y =>
      (key h (by omega) x y).trans (e n m k h (by omega) x y).symm⟩

/-- The commutative ring spectra with compactly generated weak Hausdorff levels. -/
abbrev ConvenientCommRing : Type 1 :=
  ObjectProperty.FullSubcategory fun A : CommutativeRingSpectrum =>
    HasConvenientLevels A.obj.toMatrixGroupSpectrum

/-- A commutative ring spectrum as a ring spectrum. -/
def toConvenientRing : ConvenientCommRing ⥤ ConvenientRing :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ObjectProperty.ι _) fun A => A.property

/-- Commutative ring spectra as commutative monoids for the smash product. -/
def commRingMon : ConvenientCommRing ⥤ CommMon ConvenientSpectrum.{0} where
  obj A :=
    { ringMon.obj (toConvenientRing.obj A) with
      comm := ⟨ObjectProperty.hom_ext _ (twist_comp_eq_iff.2 fun n m k h h' x y =>
        (mulHom_tmul A.property h x y).trans ((A.obj.property n m k h h' x y).trans
          (congrArg (A.obj.obj.act k _) (mulHom_tmul A.property h' y x).symm)))⟩ }
  map φ := CommMon.homMk (ringMon.map (toConvenientRing.map φ))

instance : toConvenientRing.Full :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Full

instance : toConvenientRing.Faithful :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Faithful

/-- The monoid of a commutative ring spectrum is the monoid of the ring spectrum. -/
def commRingMonForget :
    commRingMon ⋙ CommMon.forget₂Mon ConvenientSpectrum.{0} ≅ toConvenientRing ⋙ ringMon :=
  Iso.refl _

instance : commRingMon.Faithful := .of_comp_iso commRingMonForget

instance : commRingMon.Full := .of_comp_faithful_iso commRingMonForget

instance : commRingMon.EssSurj where
  mem_essImage M := ⟨⟨⟨monRing M.toMon, fun n m k h h' x y => twist_comp_eq_iff.1
      (congrArg (·.hom) M.comm.mul_comm) n m k h h' x y⟩, M.X.property⟩,
    ⟨(CommMon.fullyFaithfulForget₂Mon _).preimageIso (ringMonIso M.toMon)⟩⟩

/-- **Commutative orthogonal ring spectra are the commutative monoids** for the smash product of
orthogonal spectra.  The multiplication of the monoid of a ring spectrum is `x ∧ y ↦ xy`, and the
maps of ring spectra are the maps of monoids. -/
theorem exists_equivalence_commMon :
    ∃ (E : ObjectProperty.FullSubcategory (fun A : CommutativeRingSpectrum =>
        HasConvenientLevels A.obj.toMatrixGroupSpectrum) ≌ CommMon ConvenientSpectrum.{0})
      (i : ∀ A, (E.functor.obj A).X ≅ ⟨A.obj.obj.toMatrixGroupSpectrum, A.property⟩),
      (∀ A n m k h x y, (i A).hom.hom.f k ((E.functor.obj A).mon.mul.hom.f k (tmul h x y)) =
        A.obj.obj.μ n m k h ((i A).hom.hom.f n x) ((i A).hom.hom.f m y)) ∧
      ∀ A B (φ : A ⟶ B) n x, (i B).hom.hom.f n ((E.functor.map φ).hom.hom.hom.f n x) =
        φ.hom.hom.f n ((i A).hom.hom.f n x) := by
  have : commRingMon.IsEquivalence := {}
  exact ⟨commRingMon.asEquivalence, fun _ => Iso.refl _,
    fun A _ _ _ h x y => mulHom_tmul A.property h x y, fun _ _ _ _ _ => rfl⟩

end OrthogonalSpectrum.SmashMonoidal
