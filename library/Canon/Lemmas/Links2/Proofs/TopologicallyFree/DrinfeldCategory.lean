/-
Drinfeld's braided monoidal category of topologically free modules, in the two parts of the library.
-/
import Canon.DrinfeldCategory.Group
import Canon.Lemmas.Links2.Proofs.TopologicallyFree.Associator
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.QuasiHopf
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Drinfeld's category of topologically free modules

An associator `Φ` of a symmetric invariant tensor `t` of a Lie algebra makes its topologically free
modules a braided monoidal category.  The proofs and the official library each say when a given
braided monoidal structure is this one.  Over a field of characteristic zero the two categories of
topologically free modules are isomorphic, and a structure on the category of the proofs is
Drinfeld's exactly when it is the same as an official one that is Drinfeld's.

## Main definition

* `Published2.Links.TopologicallyFree.IsSameStructure`: two braided monoidal structures on the two
  categories are the same.

## Main results

* `Published2.Links.TopologicallyFree.isSameStructure`: the two structures of `t` and `Φ`.
* `Published2.Links.TopologicallyFree.isDrinfeldBraiding_iff`: the two notions agree.
-/

universe u

open CategoryTheory TopologicallyFreeLieModule
open Canon.FiniteType (TopologicallyFreeModule EnvelopingPower)
open scoped TensorProduct

namespace Published2.Links.TopologicallyFree

/-- The official category of all topologically free modules, as a full subcategory. -/
abbrev AllModules (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g] : Type _ :=
  (⊤ : ObjectProperty (TopologicallyFreeLieModule k g)).FullSubcategory

section Structure

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- A braided monoidal structure on the category of the proofs is the same as one on the official
category: the tensor products and the units are the same modules, and the tensor products of
morphisms, the constraints and the braiding are the same series of linear maps. -/
structure IsSameStructure (M' : MonoidalCategory (AllModules k g))
    (B' : @BraidedCategory (AllModules k g) _ M')
    (M : MonoidalCategory (TopologicallyFreeModule k g))
    (B : @BraidedCategory (TopologicallyFreeModule k g) _ M) : Prop where
  /-- The tensor products of objects. -/
  tensorObj (X Y : AllModules k g) :
    ofOfficial (M'.tensorObj X Y).obj = M.tensorObj (ofOfficial X.obj) (ofOfficial Y.obj)
  /-- The unit objects. -/
  tensorUnit : ofOfficial M'.tensorUnit.obj = M.tensorUnit
  /-- The tensor products of a morphism with an object on the left. -/
  whiskerLeft (X : AllModules k g) {Y Z : AllModules k g} (f : Y ⟶ Z) :
    HEq (M'.whiskerLeft X f).hom.1
      (M.whiskerLeft (ofOfficial X.obj) (functor.map f.hom)).series
  /-- The tensor products of a morphism with an object on the right. -/
  whiskerRight {X Y : AllModules k g} (f : X ⟶ Y) (Z : AllModules k g) :
    HEq (M'.whiskerRight f Z).hom.1
      (M.whiskerRight (functor.map f.hom) (ofOfficial Z.obj)).series
  /-- The associativity constraint. -/
  associator (X Y Z : AllModules k g) :
    HEq (M'.associator X Y Z).hom.hom.1
      (M.associator (ofOfficial X.obj) (ofOfficial Y.obj) (ofOfficial Z.obj)).hom.series
  /-- The left unit constraint. -/
  leftUnitor (X : AllModules k g) :
    HEq (M'.leftUnitor X).hom.hom.1 (M.leftUnitor (ofOfficial X.obj)).hom.series
  /-- The right unit constraint. -/
  rightUnitor (X : AllModules k g) :
    HEq (M'.rightUnitor X).hom.hom.1 (M.rightUnitor (ofOfficial X.obj)).hom.series
  /-- The braiding. -/
  braiding (X Y : AllModules k g) :
    HEq (B'.braiding X Y).hom.hom.1 (B.braiding (ofOfficial X.obj) (ofOfficial Y.obj)).hom.series

end Structure

variable {k : Type u} [Field k] [CharZero k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {t : g ⊗[k] g} {Φ : PowerSeries (EnvelopingPower k g 3)}
  {M' : MonoidalCategory (AllModules k g)} {B' : @BraidedCategory (AllModules k g) _ M'}
  {M : MonoidalCategory (TopologicallyFreeModule k g)}
  {B : @BraidedCategory (TopologicallyFreeModule k g) _ M}

/-- The official structure of `t` and `Φ` and the one of the proofs are the same. -/
theorem isSameStructure (h' : @IsDrinfeldCategory k _ g _ _ ⊤ _ t Φ M' B')
    (h : Canon.FiniteType.IsDrinfeldBraiding t Φ M B) : IsSameStructure M' B' M B := by
  obtain ⟨hA, hu, ht, hM', hB'⟩ := h'
  obtain ⟨α, c, hα, hc, hM, hB⟩ := h.constraints
  have h₂ := hA.invariant
  have h₁ : IsUnit Φ := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hA.coeff_zero]
    exact isUnit_one
  obtain ⟨_, _⟩ := M'
  subst hM'
  obtain ⟨_, _⟩ := M
  subst hM
  exact
  { tensorObj := fun X Y => ofOfficial_tensorObj X.obj Y.obj
    tensorUnit := ofOfficial_unit
    whiskerLeft := fun _ _ _ _ => HEq.rfl
    whiskerRight := fun _ _ => HEq.rfl
    associator := fun X Y Z => heq_of_eq
      ((hα _ _ _).trans (associatorSeries_ofOfficial X.obj Y.obj Z.obj h₁ h₂)).symm
    leftUnitor := fun _ => HEq.rfl
    rightUnitor := fun _ => HEq.rfl
    braiding := fun X Y => heq_of_eq <| by
      rw [eq_of_heq (hB (ofOfficial X.obj) (ofOfficial Y.obj)), hc]
      exact (congrArg (fun f => f.hom.1) (eq_of_heq (hB' X Y))).trans
        (braidingSeries_ofOfficial X.obj Y.obj hA.symmInvariant.2).symm }

omit [CharZero k] in
/-- There is only one braided monoidal structure on the category of the proofs that is the same as a
given official one. -/
theorem IsSameStructure.unique {N : MonoidalCategory (TopologicallyFreeModule k g)}
    {C : @BraidedCategory (TopologicallyFreeModule k g) _ N} (h : IsSameStructure M' B' M B)
    (h' : IsSameStructure M' B' N C) : M = N ∧ HEq B C := by
  have hO : ∀ X : TopologicallyFreeModule k g, ∃ Y : AllModules k g, ofOfficial Y.obj = X :=
    fun X => (exists_ofOfficial X).imp' (fun Y => ⟨Y, trivial⟩) fun _ => id
  obtain @⟨⟨T, l, r, s, e, a, lu, ru⟩, hs, _, _, _, _, _, _, _, _, _⟩ := M
  obtain @⟨⟨T', l', r', s', e', a', lu', ru'⟩, hs', _, _, _, _, _, _, _, _, _⟩ := N
  obtain rfl : T = T' := by
    funext X Y
    obtain ⟨X, rfl⟩ := hO X
    obtain ⟨Y, rfl⟩ := hO Y
    exact (h.tensorObj X Y).symm.trans (h'.tensorObj X Y)
  obtain rfl : e = e' := h.tensorUnit.symm.trans h'.tensorUnit
  obtain rfl : @l = @l' := by
    funext X Y Z f
    obtain ⟨X, rfl⟩ := hO X
    obtain ⟨Y, rfl⟩ := hO Y
    obtain ⟨Z, rfl⟩ := hO Z
    let f' : Y ⟶ Z := ObjectProperty.homMk ⟨f.series, f.comm⟩
    exact TopologicallyFreeModule.hom_ext
      (eq_of_heq ((h.whiskerLeft X f').symm.trans (h'.whiskerLeft X f')))
  obtain rfl : @r = @r' := by
    funext X Y f Z
    obtain ⟨X, rfl⟩ := hO X
    obtain ⟨Y, rfl⟩ := hO Y
    obtain ⟨Z, rfl⟩ := hO Z
    let f' : X ⟶ Y := ObjectProperty.homMk ⟨f.series, f.comm⟩
    exact TopologicallyFreeModule.hom_ext
      (eq_of_heq ((h.whiskerRight f' Z).symm.trans (h'.whiskerRight f' Z)))
  obtain rfl : @s = @s' := by
    funext X₁ Y₁ X₂ Y₂ f f'
    exact (hs f f').trans (hs' f f').symm
  obtain rfl : a = a' := by
    funext X Y Z
    obtain ⟨X, rfl⟩ := hO X
    obtain ⟨Y, rfl⟩ := hO Y
    obtain ⟨Z, rfl⟩ := hO Z
    exact Iso.ext (TopologicallyFreeModule.hom_ext
      (eq_of_heq ((h.associator X Y Z).symm.trans (h'.associator X Y Z))))
  obtain rfl : lu = lu' := by
    funext X
    obtain ⟨X, rfl⟩ := hO X
    exact Iso.ext (TopologicallyFreeModule.hom_ext
      (eq_of_heq ((h.leftUnitor X).symm.trans (h'.leftUnitor X))))
  obtain rfl : ru = ru' := by
    funext X
    obtain ⟨X, rfl⟩ := hO X
    exact Iso.ext (TopologicallyFreeModule.hom_ext
      (eq_of_heq ((h.rightUnitor X).symm.trans (h'.rightUnitor X))))
  refine ⟨rfl, heq_of_eq ?_⟩
  obtain ⟨b, _, _, _, _⟩ := B
  obtain ⟨b', _, _, _, _⟩ := C
  obtain rfl : b = b' := by
    funext X Y
    obtain ⟨X, rfl⟩ := hO X
    obtain ⟨Y, rfl⟩ := hO Y
    exact Iso.ext (TopologicallyFreeModule.hom_ext
      (eq_of_heq ((h.braiding X Y).symm.trans (h'.braiding X Y))))
  rfl

/-- **The two notions of Drinfeld's braided monoidal category agree.**  Over a field of
characteristic zero a braided monoidal structure on the topologically free modules of the proofs is
the one of the tensor `t` and the associator `Φ` exactly when it is the same as a braided monoidal
structure on the official category that is the one of `t` and `Φ`. -/
theorem isDrinfeldBraiding_iff :
    Canon.FiniteType.IsDrinfeldBraiding t Φ M B ↔
      ∃ (M' : MonoidalCategory (AllModules k g)) (B' : @BraidedCategory (AllModules k g) _ M'),
        @IsDrinfeldCategory k _ g _ _ ⊤ _ t Φ M' B' ∧ IsSameStructure M' B' M B := by
  constructor
  · intro h
    have hA : LieAlgebra.IsDrinfeldAssociator k g t Φ := by
      obtain ⟨α, c, hα, hc, hM, hB⟩ := h.constraints
      exact isDrinfeldAssociator_iff.2 ⟨h.quasitriangular, h.invariant, h.expansion, h.pentagon,
        α, c, M, B, hα, hc, hM, hB⟩
    obtain ⟨N, C, hN, hC⟩ := hA.braided
    have hN := hN.struct
    obtain @⟨_, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := N
    subst hN
    let N : MonoidalCategory (TopologicallyFreeLieModule k g) :=
      @MonoidalCategory.mk _ _ (drinfeldStruct k g Φ) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    let _ : @BraidedCategory (TopologicallyFreeLieModule k g) _ N := C
    have : ObjectProperty.IsMonoidal (⊤ : ObjectProperty (TopologicallyFreeLieModule k g)) :=
      { prop_unit := trivial
        prop_tensor := fun _ _ _ _ => trivial }
    have hD : @IsDrinfeldCategory k _ g _ _ ⊤ _ t Φ (ObjectProperty.fullMonoidalSubcategory ⊤)
        (ObjectProperty.fullBraidedSubcategory ⊤) :=
      ⟨hA, trivial, fun _ _ => trivial, rfl, fun V W =>
        heq_of_eq (ObjectProperty.hom_ext _ (eq_of_heq (hC V.obj W.obj)))⟩
    exact ⟨_, _, hD, isSameStructure hD h⟩
  · rintro ⟨M', B', h', hs⟩
    have hA := isDrinfeldAssociator_iff.1 h'.1
    obtain ⟨α, c, N, C, hα, hc, hN, hC⟩ := hA.braided
    have h : Canon.FiniteType.IsDrinfeldBraiding t Φ N C :=
      ⟨hA.quasitriangular, hA.invariant, hA.expansion, hA.pentagon, α, c, hα, hc, hN, hC⟩
    obtain ⟨rfl, h₂⟩ := hs.unique (isSameStructure h' h)
    rwa [eq_of_heq h₂]

end Published2.Links.TopologicallyFree
