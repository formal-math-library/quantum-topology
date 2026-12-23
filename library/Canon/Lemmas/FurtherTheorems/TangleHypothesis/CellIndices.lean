import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.Checks.FunctorSpace.WalkingCells
import Canon.Lemmas.HigherCat.GlobularYoneda
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.CoherentAdjunction
import Mathlib.CategoryTheory.Quotient

/-!
# Globular diagrams and the category of walking cells

The cells of the walking cells are the morphisms of a quotient of the category of multi-indices.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
open HigherCat.GlobularYoneda (Collapse collapse_equivalence)
open Checks.FunctorSpace (directionSpace isWeakEquivalence_evalAt_walkingCell
  isWeakEquivalence_precomp_of_isIso transformations)

namespace FurtherTheorems.TangleHypothesis

variable {n : ℕ}

/-- Two morphisms of multi-indices are related when they are the same cell of a walking cell. -/
def sameCell (n : ℕ) : HomRel (Fin n → SimplexCategory) := fun _ _ f g =>
  Collapse Set.univ f g

/-- Different morphisms are the same cell exactly when the relation of the walking cells holds. -/
theorem sameCell_iff {l k : Fin n → SimplexCategory} (f g : l ⟶ k) :
    sameCell n f g ↔ f = g ∨ NUpleSimplicialSpace.CellRel f g :=
  or_congr_right ⟨fun ⟨q, _, h, hc⟩ => ⟨q.1, h, q.2, hc⟩,
    fun ⟨i, h, c, hc⟩ => ⟨⟨i, c⟩, trivial, h, hc⟩⟩

instance : Congruence (sameCell n) where
  equivalence := collapse_equivalence
  comp_left f _ _ h := h.comp_left f
  comp_right v h := by
    rw [sameCell_iff] at h ⊢
    exact h.imp (congrArg (· ≫ v)) fun h => h.comp_right v

/-- The multi-indices, with the cells of the walking cells as morphisms. -/
abbrev CellIndex (n : ℕ) : Type := (CategoryTheory.Quotient (sameCell n))ᵒᵖ

/-- The functor that sends a morphism of multi-indices to its cell. -/
abbrev toCells (n : ℕ) : (Fin n → SimplexCategory)ᵒᵖ ⥤ CellIndex n :=
  (CategoryTheory.Quotient.functor (sameCell n)).op

/-- The walking cells are the diagrams that the cells corepresent. -/
def cellToCorepresented (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (NUpleSimplicialSpace.cellSet n).obj k.unop ⋙ uliftFunctor.{u, 0} ⟶
      toCells n ⋙ corepresented.{u} ((toCells n).obj k) where
  app l := ↾fun x => ULift.up (Quot.lift (fun f : l.unop ⟶ k.unop => (toCells n).map f.op)
    (fun f g h => congrArg Quiver.Hom.op ((CategoryTheory.Quotient.functor_map_eq_iff
      (sameCell n) f g).2 ((sameCell_iff f g).2 (Or.inr h)))) x.down)
  naturality l l' u := by
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨⟨f⟩⟩
    exact ULift.ext _ _ ((toCells n).map_comp f.op u)

instance (k : (Fin n → SimplexCategory)ᵒᵖ) : IsIso (cellToCorepresented k) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun l => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · rintro ⟨⟨f⟩⟩ ⟨⟨g⟩⟩ h
    refine congrArg ULift.up (((sameCell_iff f g).1 ((CategoryTheory.Quotient.functor_map_eq_iff
      (sameCell n) f g).1 (congrArg Quiver.Hom.unop (congrArg ULift.down h)))).elim
        (congrArg (Quot.mk _)) Quot.sound)
  · rintro ⟨u⟩
    obtain ⟨f, hf⟩ := (CategoryTheory.Quotient.functor (sameCell n)).map_surjective u.unop
    exact ⟨ULift.up (Quot.mk _ f), ULift.ext _ _ (congrArg Quiver.Hom.op hf)⟩

/-- **Coherent transformations out of a walking cell** into a globular diagram of Kan complexes are
its values, by evaluation at the cell. -/
theorem isWeakEquivalence_evalAt_toCells {X : NUpleSimplicialSpace.{u} n}
    (hK : ∀ k, SSet.KanComplex (X.obj k))
    (hX : ∀ i k, IsEssentiallyConstant ((freezeFunctor i k).op ⋙ X))
    (d : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (coherentNat.evalAt
      (F := toCells n ⋙ corepresented.{u} ((toCells n).obj d) ⋙ discrete) (G := X) d
        (ULift.up (𝟙 ((toCells n).obj d)))) := by
  let β := Functor.whiskerRight (cellToCorepresented.{u} d) discrete
  have hx : (β.app d).app (op ⦋0⦌) (ULift.up (Quot.mk _ (𝟙 d.unop))) =
      ULift.up (𝟙 ((toCells n).obj d)) :=
    ULift.ext _ _ ((toCells n).map_id d)
  have e := coherentNat.precomp_evalAt (G := X) β d (ULift.up (Quot.mk _ (𝟙 d.unop)))
  rw [hx] at e
  exact e ▸ (isWeakEquivalence_precomp_of_isIso β X).comp
    (isWeakEquivalence_evalAt_walkingCell hK hX d.unop)

/-- The walking cell of the multi-index `(0, …, 0)` is a point. -/
instance {D : Type} [SmallCategory D] (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ) (F : D ⥤ SSet.{u}) :
    IsIso (fst F (P ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (NatTrans.isIso_iff_isIso_app _).2 fun q =>
    (isIso_iff_bijective _).2 ⟨?_, fun x =>
      ⟨(x, ULift.up (Quot.mk _ (toZero (P.obj d).unop))), rfl⟩⟩
  rintro ⟨x, ⟨⟨s⟩⟩⟩ ⟨y, ⟨⟨t⟩⟩⟩ h
  exact Prod.ext h (congrArg (fun t => ULift.up (Quot.mk _ t)) (funext fun _ =>
    SimplexCategory.isTerminalZero.hom_ext _ _))

variable {D : Type} [SmallCategory D] (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ) (F G : D ⥤ SSet.{u})

/-- The coherent transformations out of the products with the walking cells form a diagram on the
category of cells. -/
def ofCellDiagram : toCells n ⋙ directionSpace (P ⋙ toCells n) F G ⟶ coherentHom P F G where
  app k := coherentNat.precomp
    (F ◁ Functor.whiskerLeft P (Functor.whiskerRight (cellToCorepresented k) discrete)) G
  naturality k k' u := by
    refine (coherentNat.precomp_comp _ _ _).symm.trans
      ((congrArg (coherentNat.precomp · G) ?_).trans (coherentNat.precomp_comp _ _ _))
    refine (MonoidalCategory.whiskerLeft_comp F _ _).symm.trans
      ((congrArg (F ◁ ·) ?_).trans (MonoidalCategory.whiskerLeft_comp F _ _))
    refine NatTrans.ext (funext fun l => SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨⟨f⟩⟩
    exact ULift.ext _ _ ((toCells n).map_comp u f.op).symm

instance (k : (Fin n → SimplexCategory)ᵒᵖ) : IsIso ((ofCellDiagram P F G).app k) :=
  Functor.map_isIso (transformations G)
    (F ◁ Functor.whiskerLeft P (Functor.whiskerRight (cellToCorepresented k) discrete)).op

end FurtherTheorems.TangleHypothesis
