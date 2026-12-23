/-
The closed cells of the empty framed manifold are the identities of the unit.
-/
import Canon.Lemmas.Bordism.Higher.FramedLoopComponents
import Canon.Lemmas.HigherCat.ClosedCellsUnitSource
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.PrTensor.ClosedCellEmptiness

/-!
# Closed cells of empty bordisms

The cells of the unit part of a symmetric monoidal functor out of Segal's category form a
contractible space. So the closed cells that they give, the identities of the unit, are all
isomorphic. For the framed bordisms they are the closed cells of the bordisms without points.

## Main results

* `FurtherTheory.FramedMarking.nonempty_iso_ofZero`: the identities of the unit are isomorphic.
* `FurtherTheory.FramedMarking.map_unitHom_unitCell`: a bordism without points is the image of a
  cell of the unit part.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

namespace FurtherTheory.FramedMarking

/-- Objects in one path component are isomorphic in the homotopy category. -/
theorem nonempty_iso_of_π₀_mk_eq {X : NUpleSimplicialSpace.{w} 1} {x y : X.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  induction (SSet.π₀.mk_eq_mk_iff _ _).1 h with
  | rel u u' e => exact e.elim hoCat.nonempty_iso_of_edge
  | refl u => exact ⟨Iso.refl _⟩
  | symm u u' _ ih => exact (ih ((SSet.π₀.mk_eq_mk_iff _ _).2 (by assumption))).map Iso.symm
  | trans u u' u'' h1 h2 ih1 ih2 =>
    obtain ⟨i⟩ := ih1 ((SSet.π₀.mk_eq_mk_iff _ _).2 h1)
    obtain ⟨j⟩ := ih2 ((SSet.π₀.mk_eq_mk_iff _ _).2 h2)
    exact ⟨i ≪≫ j⟩

section General

variable (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + k))
  (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))

include cA

/-- The closed cells given by cells of a contractible unit part are isomorphic. -/
theorem nonempty_iso_ofZero (c c' : (onesCells k (n := 1) (A.obj (0 : ℕ))).Obj) :
    Nonempty (hoCat.mk (objMap (closedCells.ofZero k (n := 1) A) c) ≅
      hoCat.mk (objMap (closedCells.ofZero k (n := 1) A) c')) :=
  nonempty_iso_of_π₀_mk_eq (closedCells.π₀_mk_ofZero_eq k A cA (op (zeroIndex 1)) c c')

/-- The closed cell of the image of a cell of a contractible unit part is isomorphic to every
closed cell given by a cell of it. -/
theorem nonempty_iso_ofCell_ofZero
    {p : ((A.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌}
    (hu : closedCells.HasUnitFaces k A (zeroIndex 1) p)
    {e : ((A.obj (0 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌}
    (he : ((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k (zeroIndex 1)))).app
      (op ⦋0⦌) e = p) (c : (onesCells k (n := 1) (A.obj (0 : ℕ))).Obj) :
    Nonempty (hoCat.mk (closedCells.ofCell k (n := 1) A (zeroIndex 1) p hu) ≅
      hoCat.mk (objMap (closedCells.ofZero k (n := 1) A) c)) := by
  let U := A.obj (0 : ℕ)
  let c₀ : (onesCells k (n := 1) U).Obj := (onesCells.ofCell k U (zeroIndex 1)).app (op ⦋0⦌) e
  have hc : (onesCells.toCell k U (zeroIndex 1)).app (op ⦋0⦌) c₀ = e :=
    congrArg (fun t => t.app (op ⦋0⦌) e) (onesCells.ofCell_toCell k U (zeroIndex 1))
  obtain ⟨i⟩ := nonempty_iso_ofZero k A cA c₀ c
  exact ⟨eqToIso (congrArg hoCat.mk ((closedCells.ofCell_congr k _ _ _ _
    (he.symm.trans (congrArg _ hc.symm))).trans
      (closedCells.ofZero_app_app k A (zeroIndex 1) c₀).symm)) ≪≫ i⟩

end General

variable {n : ℕ}

/-- A framed bordism without points is the image of the cell of the unit part under it. -/
theorem map_unitHom_unitCell {M : Fin (1 + n) → SimplexCategory}
    {p : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op M)) _⦋0⦌}
    (h : p.down.1.2 (0 : Fin 1) = ∅) :
    (((extendedFrGamma.{w} n).map (SegalGamma.unitHom (1 : ℕ))).app (op M)).app (op ⦋0⦌)
      (closedCells.unitCell (extendedFrGamma.{w} n) M p) = p := by
  refine ULift.ext _ _ (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact (Set.iUnion_eq_empty.2 fun b : Fin 0 => b.elim0).trans h.symm

/-- The unit part of the framed bordisms is contractible. -/
theorem isWeakEquivalence_toUnit_extendedFrGamma_zero (M : (Fin (1 + n) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit (((extendedFrGamma.{w} n).obj (0 : ℕ)).obj M)) :=
  extendedFrGamma.isWeakEquivalence_toUnit_zero M
    (ULift.up (StableStrTuple.empty _ _ n 0 fun _ => IntSimplex.unitFamily 0 0))

end FurtherTheory.FramedMarking
