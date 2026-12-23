import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Objects
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Inclusion

/-!
# Graded 2-vector spaces with one summand

The graded 2-vector spaces with one summand, with all 1-morphisms between them, form a monoidal
bicategory. They are the simple objects. A 1-morphism between two of them has a basis, and the basis
of a composite or a tensor product consists of pairs.

## Main definitions

* `FurtherProofs.EmergentFermions.oneSummand`: the restriction to one summand.
* `FurtherProofs.EmergentFermions.OneSummand.deg`: the degree of an object.
* `FurtherProofs.EmergentFermions.OneSummand.basis`: the basis of a 1-morphism.
-/

open CategoryTheory Bicategory HigherFusion GradedTwoVect

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {k G : Type} [Field k] [Group G] (a : (Fin 4 → G) → kˣ) (ha : IsNormalizedCocycle a)

/-- The restriction to graded 2-vector spaces with one summand. -/
def oneSummand : Restriction.{0} (GradedTwoVect.monoidal a ha) where
  Mark X := Unique X.ι
  Mem _ _ := ⊤
  id_mem _ := trivial
  comp_mem _ _ := trivial
  tensorMark s t :=
    { default := (s.default, t.default), uniq := fun p => Prod.ext (s.uniq p.1) (t.uniq p.2) }
  tensor_mem _ _ := trivial
  assoc_mem _ _ _ := trivial
  assocInv_mem _ _ _ := trivial
  unitMark := inferInstanceAs (Unique Unit)
  left_mem _ := trivial
  leftInv_mem _ := trivial
  right_mem _ := trivial
  rightInv_mem _ := trivial

namespace OneSummand

variable {a ha} {X Y Z W X' Y' : (oneSummand a ha).Obj}

instance (X : (oneSummand a ha).Obj) : Unique X.obj.ι := X.mark

/-- The degree of an object. -/
def deg (X : (oneSummand a ha).Obj) : G := X.obj.deg default

/-- The basis of a 1-morphism. -/
abbrev basis (f : X ⟶ Y) : Type := (Restriction.Hom.hom f).basis

theorem deg_apply (X : (oneSummand a ha).Obj) (i : X.obj.ι) : X.obj.deg i = deg X :=
  congrArg X.obj.deg (Unique.eq_default i)

theorem deg_eq (f : X ⟶ Y) (b : basis f) : deg Y = deg X := by
  have h := (Restriction.Hom.hom f).deg_tgt b
  rwa [deg_apply, deg_apply] at h

/-- The basis of a composite consists of pairs. -/
def meetEquiv (f : X ⟶ Y) (g : Y ⟶ Z) : basis (f ≫ g) ≃ basis f × basis g where
  toFun p := (Meet.fst p, Meet.snd p)
  invFun p := Meet.mk p.1 p.2 (Subsingleton.elim _ _)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The basis of a tensor product consists of pairs. -/
def pairVec {f : X ⟶ X'} {g : Y ⟶ Y'} (b : basis f) (d : basis g) :
    basis ((oneSummand a ha).tensorAssociator.tensorHom f g) := (b, d)

section Unique

local instance {α β : Type} [Unique α] [Unique β] : Unique (α × β) := .mk' _

instance (X : (oneSummand a ha).Obj) : Unique (basis (𝟙 X)) := inferInstanceAs (Unique X.obj.ι)

instance (f : X ⟶ Y) (g : Y ⟶ Z) [Unique (basis f)] [Unique (basis g)] : Unique (basis (f ≫ g)) :=
  (meetEquiv f g).unique

instance (f : X ⟶ X') (g : Y ⟶ Y') [Unique (basis f)] [Unique (basis g)] :
    Unique (basis ((oneSummand a ha).tensorAssociator.tensorHom f g)) :=
  inferInstanceAs (Unique (basis f × basis g))

instance (X Y Z : (oneSummand a ha).Obj) :
    Unique (basis ((oneSummand a ha).tensorAssociator.assocApp X Y Z)) :=
  inferInstanceAs (Unique ((X.obj.ι × Y.obj.ι) × Z.obj.ι))

end Unique

instance (X Y : (oneSummand a ha).Obj) :
    ((oneSummand a ha).inclusion.toPseudofunctor.mapFunctor X Y).IsEquivalence where
  faithful := ⟨fun h => Restriction.Cell.ext h⟩
  full := ⟨fun η => ⟨⟨η⟩, rfl⟩⟩
  essSurj := ⟨fun f => ⟨⟨f, trivial⟩, ⟨Iso.refl f⟩⟩⟩

/-- Simple objects have one summand. -/
theorem exists_equivalence (X : GradedTwoVect k G) (hX : Simple (𝟙 X)) :
    ∃ b : (oneSummand a ha).Obj,
      Nonempty (Bicategory.Equivalence X ((oneSummand a ha).inclusion.obj b)) := by
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 (card_of_simple_id X hX)
  exact ⟨⟨X, ⟨⟨i⟩, hi⟩⟩, ⟨.id X⟩⟩

end OneSummand

end FurtherProofs.EmergentFermions

end
