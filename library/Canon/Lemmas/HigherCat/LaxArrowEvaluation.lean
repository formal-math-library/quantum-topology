import Canon.Lemmas.HigherCat.EvaluationArrows
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal

/-!
# The values of a functor to lax arrows

A symmetric monoidal functor `Z` to the lax arrows of `C` has a value at every cell `p` of its
source and every map from a grid to the grid of `p` tensored with an arrow: for `p` an object and
the map onto the arrow, the component of `Z` at `p`; for `p` an arrow and the map onto the square,
the 2-morphism that fills the naturality square.

## Main definitions

* `HigherCat.laxValue Z p f`: this value.

## Main results

* `HigherCat.laxValue_map`, `HigherCat.laxValue_comap`: the values are natural in the grid and in
  the cell.
* `HigherCat.laxValue_end`: at the ends of the arrow they are the values of the two ends of `Z`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open HigherCat.NUpleSimplicialSpace HigherCat.BasedComplex

namespace HigherCat

variable {n : ℕ} {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The value of a functor to lax arrows at a cell `p` of its source and a map from a grid to the
grid of the cell tensored with an arrow. -/
def laxValue (Z : (symmMonoidalFun A (laxArrow C)).Obj) {l : Fin n → SimplexCategory}
    (p : ((A.obj (1 : ℕ)).obj (op l)) _⦋0⦌) {K : Fin (n + 1) → SimplexCategory}
    (f : (pasting (n + 1)).obj K ⟶ withArrow.obj ((pasting (n + 1)).obj ((appendZero n).obj l))) :
    ((C.obj (1 : ℕ)).extension.obj (op K)) _⦋0⦌ :=
  (coherentNat.evalAt (F := (arrowGrid.{u} n).obj l) (op K) (ULift.up f)).app (op ⦋0⦌)
    ((symmMonoidalFun.evalAt (laxArrow C) (op l) p).app (op ⦋0⦌) Z)

/-- The values are natural in the grid. -/
theorem laxValue_map (Z : (symmMonoidalFun A (laxArrow C)).Obj) {l : Fin n → SimplexCategory}
    (p : ((A.obj (1 : ℕ)).obj (op l)) _⦋0⦌) {K K' : Fin (n + 1) → SimplexCategory} (g : K' ⟶ K)
    (hC : HasConstantPaths ((C.obj (1 : ℕ)).extension.obj (op K')))
    (f : (pasting (n + 1)).obj K ⟶ withArrow.obj ((pasting (n + 1)).obj ((appendZero n).obj l))) :
    laxValue Z p ((pasting (n + 1)).map g ≫ f) =
      ((C.obj (1 : ℕ)).extension.map g.op).app (op ⦋0⦌) (laxValue Z p f) :=
  congrArg (fun t => t.app (op ⦋0⦌) ((symmMonoidalFun.evalAt (laxArrow C) (op l) p).app (op ⦋0⦌) Z))
    (coherentNat.evalAt_map (F := (arrowGrid.{u} n).obj l) g.op hC (ULift.up f))

/-- The values are natural in the cell, as seen by maps to discrete spaces. -/
theorem laxValue_comap (Z : (symmMonoidalFun A (laxArrow C)).Obj) {l l' : Fin n → SimplexCategory}
    (θ : l' ⟶ l) (p : ((A.obj (1 : ℕ)).obj (op l)) _⦋0⦌) {K : Fin (n + 1) → SimplexCategory}
    {S : Type u} (d : (C.obj (1 : ℕ)).extension.obj (op K) ⟶ discrete.obj S)
    (f : (pasting (n + 1)).obj K ⟶
      withArrow.obj ((pasting (n + 1)).obj ((appendZero n).obj l'))) :
    d.app (op ⦋0⦌) (laxValue Z (((A.obj (1 : ℕ)).map θ.op).app (op ⦋0⦌) p) f) =
      d.app (op ⦋0⦌) (laxValue Z p
        (f ≫ withArrow.map ((pasting (n + 1)).map ((appendZero n).map θ)))) := by
  let g : (((1 : ℕ), op l) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), op l') :=
    (Prod.sectR (C := SegalGamma) (1 : ℕ) _).map θ.op
  let x : (((arrowGrid.{u} n).obj l').obj (op K)) _⦋0⦌ := ULift.up f
  let ev := coherentNat.evalAt (G := (C.obj (1 : ℕ)).extension) (op K) x
  let F := Functor.uncurry.obj A ⊗
    (CategoryTheory.Prod.snd SegalGamma _ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))
  have h := congrArg (discreteHomEquiv (ev ≫ d)) (coherentNat.π₀_mk_evalAt_map (F := F)
    (G := Functor.uncurry.obj (laxArrow C)) Z g ⟨p, ULift.up (Quot.mk _ (toZero l))⟩)
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (fun v => d.app (op ⦋0⦌) (ev.app (op ⦋0⦌) ((coherentNat.evalAt (F := F)
      (G := Functor.uncurry.obj (laxArrow C)) (((1 : ℕ), op l') : SegalGamma × _) v).app
        (op ⦋0⦌) Z))) (Prod.ext ?_ ?_)
    · exact congrArg (fun t => t.app (op ⦋0⦌) p) (symmMonoidalFun.uncurry_map_sectR A θ.op).symm
    · exact congrArg (fun t => ULift.up (Quot.mk _ t)) (funext fun _ => Subsingleton.elim _ _)
  · let y := (symmMonoidalFun.evalAt (laxArrow C) (op l) p).app (op ⦋0⦌) Z
    have e := congrArg (fun t => t.app (op ⦋0⦌) y)
      (symmMonoidalFun.uncurry_map_sectR (laxArrow C) θ.op)
    refine Eq.trans (congrArg (fun t => d.app (op ⦋0⦌) (ev.app (op ⦋0⦌) t)) e) ?_
    exact congrArg (fun t => d.app (op ⦋0⦌) (t.app (op ⦋0⦌) y))
      (coherentNat.precomp_evalAt (G := (C.obj (1 : ℕ)).extension) ((arrowGrid.{u} n).map θ)
        (op K) x)

/-- At the end `ε` of the arrow the value is that of the functor `F` which is the end `ε`. -/
theorem laxValue_end {Z : (symmMonoidalFun A (laxArrow C)).Obj} {F : (symmMonoidalFun A C).Obj}
    {ε : Fin 2} (h : symmMonoidalFun.postcompObj (laxArrowEnd ε C) Z =
      symmMonoidalFun.postcompObj (toLaxArrowEndsModel C) F) {l : Fin n → SimplexCategory}
    (p : ((A.obj (1 : ℕ)).obj (op l)) _⦋0⦌) :
    laxValue Z p ((pasting (n + 1)).map (𝟙 _) ≫ (endInclusion ε).app _) =
      ((C.obj (1 : ℕ)).map ((appendZeroInit n).app l).op).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt C (op l) p).app (op ⦋0⦌) F) := by
  let c : (Fin (n + 1) → SimplexCategory)ᵒᵖ := op ((appendZero n).obj l)
  let v : (((representedZero.{u} n).obj l).obj c) _⦋0⦌ := ULift.up (𝟙 _)
  have h1 := congrArg (fun W => (coherentNat.evalAt (G := (C.obj (1 : ℕ)).extension) c v).app
    (op ⦋0⦌) ((symmMonoidalFun.evalAt _ (op l) p).app (op ⦋0⦌) W)) h
  dsimp only at h1
  rw [symmMonoidalFun.evalAt_postcompObj, symmMonoidalFun.evalAt_postcompObj] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · exact (congrArg (fun t => t.app (op ⦋0⦌)
      ((symmMonoidalFun.evalAt (laxArrow C) (op l) p).app (op ⦋0⦌) Z))
        (coherentNat.precomp_evalAt ((arrowGridEnd n ε).app l) c v)).symm
  · exact congrArg (fun t : (C.obj (1 : ℕ)).extension.obj c ⟶ _ => t.app (op ⦋0⦌)
        (((C.obj (1 : ℕ)).map ((appendZeroInit n).app l).op).app (op ⦋0⦌)
          ((symmMonoidalFun.evalAt C (op l) p).app (op ⦋0⦌) F)))
      ((representedZero.universalElement.{u} l).coherentNatSection_evalAt
        (C.obj (1 : ℕ)).extension)

end HigherCat
