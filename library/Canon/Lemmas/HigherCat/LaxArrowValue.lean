import Canon.HigherCat.LaxTransformation
import Canon.Lemmas.HigherCat.LaxArrowEvaluation
import Canon.Lemmas.HigherCat.LaxArrowOrdered

/-!
# The component of a lax transformation at an object

The grid of the zero multi-index tensored with an arrow contains the edge of the arrow. A lax
transformation therefore has, at every object, an arrow from the value of its source to that of
its target; in a preordered monoid this is an inequality.

## Main results

* `HigherCat.LaxTransformation.element_le`: in a preordered monoid the source lies below the
  target at every object.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open HigherCat.NUpleSimplicialSpace

namespace HigherCat

namespace BasedComplex

/-- The multi-index `(1, 0)`. -/
def edgeIndex : Fin 2 → SimplexCategory := fun i => if i = 0 then ⦋1⦌ else ⦋0⦌

/-- The edge of the arrow over the one vertex of the grid of the zero multi-index. -/
def arrowEdge : (pasting 2).obj edgeIndex ⟶
    withArrow.obj ((pasting 2).obj ((appendZero 1).obj (zeroIndex 1))) := Hom.mk
  (mat := Matrix.of
    (fun (x : Fin 2 ⊕ Fin 1 × (Fin 1 ⊕ Fin 0 × Unit))
        (p : (Fin 1 ⊕ Fin 0 × (Fin 1 ⊕ Fin 0 × Unit)) × Fin 3) =>
      if p = (Sum.inl 0, Sum.elim Fin.castSucc (fun _ => 2) x) then (1 : ℤ) else 0))
  (nonneg := fun a b => by
    change 0 ≤ if b = _ then (1 : ℤ) else 0
    split_ifs <;> simp)
  (dim_eq := by
    change ∀ (a : Fin 2 ⊕ Fin 1 × (Fin 1 ⊕ Fin 0 × Unit))
      (b : (Fin 1 ⊕ Fin 0 × (Fin 1 ⊕ Fin 0 × Unit)) × Fin 3),
      (if b = (Sum.inl 0, Sum.elim Fin.castSucc (fun _ => 2) a) then (1 : ℤ) else 0) ≠ 0 →
        Sum.elim (fun _ => 0) (fun p => Sum.elim (fun _ => 0) (fun _ => 1) p.2 + 1) b.1 +
            (if b.2 = 2 then 1 else 0) =
          Sum.elim (fun _ => 0) (fun p => Sum.elim (fun _ => 0) (fun _ => 1) p.2 + 1) a
    decide +kernel)
  (bdry_comm := by decide +kernel)
  (sum_eq_one := by
    change ∀ a : Fin 2 ⊕ Fin 1 × (Fin 1 ⊕ Fin 0 × Unit), _ → ∑ b : (Fin 1 ⊕ Fin 0 ×
      (Fin 1 ⊕ Fin 0 × Unit)) × Fin 3,
        (if b = (Sum.inl 0, Sum.elim Fin.castSucc (fun _ => 2) a) then (1 : ℤ) else 0) = 1
    intro a _
    simp)

/-- The vertex `ε` of the multi-index `(1, 0)`. -/
def edgeEnd (ε : Fin 2) : (appendZero 1).obj (zeroIndex 1) ⟶ edgeIndex :=
  fun i => if h : i = 0 then SimplexCategory.const _ ⦋1⦌ ε ≫ eqToHom (by subst h; rfl)
    else SimplexCategory.const _ (edgeIndex i) 0

/-- The edge of the arrow runs from the end `0` to the end `1`. -/
theorem map_edgeEnd_comp_arrowEdge (ε : Fin 2) :
    (pasting 2).map (edgeEnd ε) ≫ arrowEdge =
      (pasting 2).map (𝟙 _) ≫ (endInclusion ε).app _ := by
  refine hom_ext ?_
  revert ε
  decide +kernel

end BasedComplex

section Ordered

variable {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- A lax transformation of functors to a preordered monoid has, at every object, a source
below its target. -/
theorem LaxTransformation.element_le {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    {F G : (symmMonoidalFun A (orderedGamma M)).Obj} (Q : LaxTransformation F G)
    (p : (A.obj (1 : ℕ)).Obj) :
    orderedGamma.element ((symmMonoidalFun.evalObj (orderedGamma M) p).app (op ⦋0⦌) F) ≤
      orderedGamma.element ((symmMonoidalFun.evalObj (orderedGamma M) p).app (op ⦋0⦌) G) := by
  have hend : ∀ {ε : Fin 2} {Z : (symmMonoidalFun A (orderedGamma M)).Obj},
      symmMonoidalFun.postcompObj (laxArrowEnd ε _) Q.toLaxArrow =
        symmMonoidalFun.postcompObj (toLaxArrowEndsModel _) Z → _ := fun {ε Z} h =>
    (laxValue_map Q.toLaxArrow p (BasedComplex.edgeEnd ε) (hasConstantPaths_discrete _)
      BasedComplex.arrowEdge).symm.trans ((congrArg (laxValue Q.toLaxArrow p)
        (BasedComplex.map_edgeEnd_comp_arrowEdge ε)).trans (laxValue_end h p))
  rw [symmMonoidalFun.evalObj_eq]
  have hu := (show Fin 2 →o MonoidChain M 1 from
    laxValue Q.toLaxArrow p BasedComplex.arrowEdge).monotone (show (0 : Fin 2) ≤ 1 by decide)
  have e0 := congrArg (fun w => (show Fin 1 →o MonoidChain M 1 from w) 0) (hend Q.source_eq)
  have e1 := congrArg (fun w => (show Fin 1 →o MonoidChain M 1 from w) 0) (hend Q.target_eq)
  have := (le_of_eq e0.symm).trans (hu.trans (le_of_eq e1))
  exact this 0 1

/-- A map to the natural numbers gives, for `c₀ ≤ c₁`, a lax transformation from the theory of
the powers of `c₀` to that of the powers of `c₁`. -/
def orderedGamma.powTransformation {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (Z : A ⟶ (gammaConst 1).obj (AddCommMonCat.of (ULift.{u} ℕ))) {c₀ c₁ : M} (hc : c₀ ≤ c₁) :
    LaxTransformation (symmMonoidalFun.ofNatTrans (Z ≫ orderedGamma.powTrans c₀))
      (symmMonoidalFun.ofNatTrans (Z ≫ orderedGamma.powTrans c₁)) where
  toLaxArrow := symmMonoidalFun.ofNatTrans (Z ≫ orderedGamma.powArrow hc)
  source_eq := by
    simp only [symmMonoidalFun.postcompObj_ofNatTrans, Category.assoc, orderedGamma.powArrow_end]
    rfl
  target_eq := by
    simp only [symmMonoidalFun.postcompObj_ofNatTrans, Category.assoc, orderedGamma.powArrow_end]
    rfl

end Ordered

end HigherCat
