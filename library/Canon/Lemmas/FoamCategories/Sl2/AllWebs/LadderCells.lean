/-
Combinations of foams between ladders as combinations of foams between webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Pieces
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Gauge

/-!
# Foams between ladders among all foams

An elementary foam between ladders is a foam between their webs (`FoamCat.Sl2.AllWebs.pieceCell`),
and so is a combination of composites of such foams. The values of both on the colourings of a
ladder are the same, up to factors of its rungs that are not zero.

* `FoamCat.Sl2.AllWebs.ladderCell`: the combination of foams between webs.
* `FoamCat.Sl2.AllWebs.evaluation_ladderCell`: **its values.**
* `FoamCat.Sl2.AllWebs.evaluation_ladderCell_eq_zero_iff`: both vanish on the same colourings.
-/

open PresentedBicategory
open Finsupp (single)
open FurtherTheory.PresentedBaseChange

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {m : ℕ} {k : Type} [CommRing k] {x : Option (Labels m)} {u v : List (Rung m)}

variable (k) in
/-- The combination of foams between webs of a combination of foams between ladders. -/
def ladderCell : Sl2.Cell m k →ₐ[k] Cell k :=
  cellTranslate Row.act rungRow (fun g _ => pieceCell g k) none

/-- The translation does not depend on a level. -/
theorem cellTranslate_pieceCell (y : Option Level) :
    cellTranslate Row.act rungRow (fun g _ => pieceCell g k) y = ladderCell (m := m) k :=
  FreeAlgebra.hom_ext <| funext fun l => by
    rw [Function.comp_apply, Function.comp_apply, ladderCell, cellTranslate_ι, cellTranslate_ι]

/-- The translation commutes with writing rungs on both sides. -/
theorem ladderCell_whisk (u v : List (Rung m)) (c : Sl2.Cell m k) :
    ladderCell k (whisk k u v c) =
      whisk k (u.map rungRow) (v.map rungRow) (ladderCell k c) := by
  rw [ladderCell, cellTranslate_whisk, cellTranslate_pieceCell]
  rfl

/-- The translation of a layer. -/
theorem ladderCell_ι (l : Layer (Rung m) (Sl2.Gen m)) :
    ladderCell k (FreeAlgebra.ι k l) =
      whisk k (l.1.map rungRow) (l.2.2.map rungRow) (pieceCell l.2.1 k) :=
  cellTranslate_ι ..

/-- The translation of integral combinations, read over `k`. -/
theorem toRing_ladderCell (c : Sl2.Cell m) :
    toRing k (ladderCell ℤ c) = ladderCell k (toRing k c) := by
  induction c using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 l => rw [ladderCell_ι, toRing_whisk, toRing_pieceCell, toRing_ι, ladderCell_ι]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The translation of a combination of foams between two ladders goes between their webs. -/
theorem ladderCell_mem_cells {c : Sl2.Cell m k}
    (hc : c ∈ cells k Rung.act Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod x u v) :
    ladderCell k c ∈ cells k Row.act Gen.reg Gen.dom Gen.cod (x.map labelLevel) (u.map rungRow)
      (v.map rungRow) := by
  rw [← cellTranslate_pieceCell (x.map labelLevel)]
  refine cellTranslate_mem_cells (C := fun a y => a ≠ none → y = a.map labelLevel)
    (fun r a y h ha => ?_) (fun g y h => ?_) (fun _ => rfl) hc
  · rcases a with _ | ℓ
    · exact (ha rfl).elim
    · obtain ⟨ℓ', hℓ'⟩ := Option.ne_none_iff_exists'.1 ha
      rw [h (by simp), hℓ', Option.map_some, act_rungRow hℓ']
      rfl
  · rw [h (by simp [Sl2.Gen.reg])]
    exact pieceCell_mem_cells g k

/-! ### Evaluation -/

/-- The value of an elementary foam on a colouring of its lower ladder is a combination of
colourings of its upper ladder with the same ends. -/
theorem _root_.FoamCat.Sl2.Colouring.pieceValue_mem {K : Type*} [Field K] {y : Bool → K}
    (hy : y false ≠ y true) (g : Sl2.Gen m) (t : List (Colouring m))
    (ht : IsPath Colouring.fits Colouring.rungMove g.reg g.dom t) :
    Colouring.pieceValue y g.1.2.2.2 t ∈ Finsupp.supported K K {t' |
      IsChain Colouring.rungMove g.cod t' ∧ t'.head? = t.head? ∧ t'.getLast? = t.getLast?} := by
  have hw : chainWeight (Colouring.gauge y) g.dom t ≠ 0 :=
    chainWeight_ne_zero (fun l _ _ _ => Colouring.gauge_ne_zero hy l _ _) ht.1
  refine (Finsupp.mem_supported K _).2 fun t' ht' => ?_
  refine (Finsupp.mem_supported K _).1 (Colouring.genOp_mem (x := y) g t ht)
    (Finsupp.mem_support_iff.2 fun h => Finsupp.mem_support_iff.1 ht' ?_)
  have e := DFunLike.congr_fun (Colouring.scale_genOp hy g ht) t'
  rw [scale_apply, h, mul_zero, Finsupp.smul_apply, smul_eq_mul] at e
  exact (mul_eq_zero.1 e.symm).resolve_left hw

/-- The letters of a ladder carry colourings of its labels to those of its webs. -/
theorem act_rungRow_of_rungMove (r : Rung m) (a : Option (Labels m)) (y : Option Level)
    (L R : Colouring m) (hy : y = a.map labelLevel) (hR : Colouring.fits a R)
    (h : Colouring.rungMove r L R) : (rungRow r).act y = (r.act a).map labelLevel := by
  have e : r.act a = some L.labels := Colouring.fits_step r a L R h hR
  obtain rfl : a = some R.labels := hR
  rw [hy, e]
  exact act_rungRow e

variable {c : Sl2.Cell m} (hc : c ∈ foamCells x u v)
include hc

/-- **The values of foams between ladders** as foams between ladders and as foams between webs
differ by the factors of the rungs. -/
theorem evaluation_ladderCell {s : List (Colouring m) →₀ RatFunc ℚ} (hs : s ∈
      Finsupp.supported _ (RatFunc ℚ) {s | IsPath Colouring.fits Colouring.rungMove x u s}) :
    evaluation oppositeVars (ladderCell ℤ c)
        (pathTranslate (rungWeight (oppositeVars 0 - oppositeVars 1)) pairOf u s) =
      pathTranslate (rungWeight (oppositeVars 0 - oppositeVars 1)) pairOf v
        (Colouring.evaluation Colouring.genericVar c s) := by
  let : Algebra ℤ (RatFunc ℚ) := Ring.toIntAlgebra _
  rw [← cellTranslate_pieceCell (x.map labelLevel)]
  exact pathOp_cellTranslate (C := fun a y => y = a.map labelLevel) Colouring.fits_step
    (Colouring.pieceValue_mem Colouring.genericVar_ne) act_rungRow_of_rungMove
    (fun g y t h ht => evaluation_pieceCell g ht) rfl hc hs

/-- A combination of foams vanishes on the same colourings of its lower ladder as a combination of
foams between ladders and of foams between webs. -/
theorem evaluation_ladderCell_eq_zero_iff {s : List (Colouring m)}
    (hs : IsPath Colouring.fits Colouring.rungMove x u s) :
    evaluation oppositeVars (ladderCell ℤ c) (single (s.map pairOf) 1) = 0 ↔
      Colouring.evaluation Colouring.genericVar c (single s 1) = 0 := by
  let : Algebra ℤ (RatFunc ℚ) := Ring.toIntAlgebra _
  rw [← cellTranslate_pieceCell (x.map labelLevel)]
  exact pathOp_cellTranslate_eq_zero_iff (C := fun a y => y = a.map labelLevel) Colouring.fits_step
    (Colouring.pieceValue_mem Colouring.genericVar_ne) act_rungRow_of_rungMove
    (fun g y t h ht => evaluation_pieceCell g ht)
    (fun l c d _ => rungWeight_ne_zero (by simp [oppositeVars, ← two_mul, RatFunc.X_ne_zero]) l c d)
    pairOf_injective rfl hc hs

end FoamCat.Sl2.AllWebs
