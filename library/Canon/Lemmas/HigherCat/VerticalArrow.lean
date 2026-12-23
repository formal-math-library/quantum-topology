import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.OrderSpaceComplete

/-!
# The vertical walking arrow

The 2-uple simplicial space `(k, l) ↦ N(0 < 1)_l` is representable, so coherent maps from it into
a constant diagram are those out of the point, although it is not globular.

## Main results

* `HigherCat.VerticalArrow.isWeakEquivalence_precomp_toPoint`: restriction along the map to the
  point is a weak homotopy equivalence of spaces of maps into a constant diagram.
* `HigherCat.VerticalArrow.not_isNFoldSegal`: the vertical walking arrow is not globular.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace VerticalArrow

/-- The vertical walking arrow. -/
abbrev space : NUpleSimplicialSpace.{0} 2 :=
  ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ orderNerve (Fin 2)) ⋙ discrete

/-- The map of the vertical walking arrow to the point. -/
def toPoint : space ⟶ NUpleSimplicialSpace.const 2 (discrete.obj PUnit.{1}) where
  app _ := discrete.map (↾fun _ => PUnit.unit)
  naturality _ _ _ := rfl

/-- The identity of the order with two elements is a universal element. -/
def element :
    UniversalElement ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ orderNerve (Fin 2))
      (op fun i => ⦋(i : ℕ)⦌) where
  elt := OrderHom.id (α := Fin 2)
  arrow {m} p := Quiver.Hom.op (X := m.unop) (fun
    | 0 => SimplexCategory.const _ ⦋0⦌ 0
    | 1 => SimplexCategory.Hom.mk p)
  map_arrow _ := rfl
  arrow_map f := by
    refine congrArg Quiver.Hom.op (funext fun i => ?_)
    fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim
        (α := Fin 1) _ _))
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- The element of the one-point diagram at the zero index is universal. -/
def pointElement : UniversalElement
    ((Functor.const (Fin 2 → SimplexCategory)ᵒᵖ).obj PUnit.{1}) (op (zeroIndex 2)) where
  elt := PUnit.unit
  arrow {m} _ := (toZero m.unop).op
  map_arrow _ := rfl
  arrow_map _ := congrArg Quiver.Hom.op (funext fun _ => Subsingleton.elim _ _)

/-- Into a constant diagram, restriction along the map of the vertical walking arrow to the point
is a weak homotopy equivalence. -/
theorem isWeakEquivalence_precomp_toPoint (Y : SSet.{0}) :
    IsWeakEquivalence (coherentNat.precomp toPoint (NUpleSimplicialSpace.const 2 Y)) := by
  let α : (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ orderNerve (Fin 2) ⟶
      (Functor.const (Fin 2 → SimplexCategory)ᵒᵖ).obj PUnit.{1} :=
    { app := fun _ => ↾fun _ => PUnit.unit }
  have e : pointElement.coherentNatSection (NUpleSimplicialSpace.const 2 Y) ≫
      coherentNat.precomp toPoint (NUpleSimplicialSpace.const 2 Y) =
      element.coherentNatSection (NUpleSimplicialSpace.const 2 Y) := by
    ext Δ y
    refine Subtype.ext ?_
    change (pointElement.sect (SSet.yonedaEquiv.symm y)).precomp toPoint =
      element.sect (SSet.yonedaEquiv.symm y)
    have h := pointElement.sect_precomp element α
      (G := NUpleSimplicialSpace.const 2 Y) (SSet.yonedaEquiv.symm y)
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · exact congrArg _ (Category.comp_id _)
  have hP : IsWeakEquivalence
      (pointElement.coherentNatSection (NUpleSimplicialSpace.const 2 Y)) :=
    IsWeakEquivalence.of_comp_right (pointElement.isWeakEquivalence_evalAt _)
      ((pointElement.coherentNatSection_evalAt _).symm ▸ isWeakEquivalence_id _)
  have hA : IsWeakEquivalence
      (element.coherentNatSection (NUpleSimplicialSpace.const 2 Y)) :=
    IsWeakEquivalence.of_comp_right (element.isWeakEquivalence_evalAt _)
      ((element.coherentNatSection_evalAt _).symm ▸ isWeakEquivalence_id _)
  exact IsWeakEquivalence.of_comp_left hP (e.symm ▸ hA)

/-- Behind a `0` in the first direction the vertical walking arrow still depends on the second
index, so it is not a 2-fold Segal space. -/
theorem not_isNFoldSegal : ¬ IsNFoldSegal space := by
  intro h
  have h1 := h.2 0 (zeroIndex 2) fun _ => ⦋1⦌
  obtain ⟨c, hc⟩ := ((isWeakEquivalence_discrete_map_iff _).1 h1).2 (OrderHom.id (α := Fin 2))
  have e0 := DFunLike.congr_fun hc (0 : Fin 2)
  have e1 := DFunLike.congr_fun hc (1 : Fin 2)
  exact absurd (e0.symm.trans e1) (by decide)

end VerticalArrow

end HigherCat
