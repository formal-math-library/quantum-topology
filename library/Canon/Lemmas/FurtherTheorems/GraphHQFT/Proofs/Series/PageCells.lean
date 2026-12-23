/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotCoupon

/-!
# The weight of a coupon by the cells of its pages

The collar of a slot between a coupon and one with one slot has on its inner end an annulus of the
first and on its outer end those of the second.

## Main definitions

* `FurtherTheorems.GraphHQFT.annulusCell`: the cell of an annulus on an end of the collar.
* `FurtherTheorems.GraphHQFT.changedCells`: the cells of a page with another one at a slot.

## Main results

* `FurtherTheorems.GraphHQFT.pageWeight_outerCells`: the weight of a coupon with one slot on the outer
  end.
* `FurtherTheorems.GraphHQFT.pageWeight_changed`: the weight of a coupon with another annulus at one
  slot.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open DefectTQFT.TetraSystem
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open FieldTheoryResults.PinchCollar FieldTheoryResults.DeltaSurface
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre
open CenterInduction CategoryTheory.Semisimple DefectTQFT.SurgeryHQFT.OpenBook.Stages
open scoped Classical

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- A list with one entry changed. -/
theorem ofFn_eq_append {α : Type*} {n : ℕ} {g g' : Fin n → α} (j : Fin n)
    (h : ∀ i ≠ j, g' i = g i) :
    List.ofFn g' = (List.ofFn g).take j ++ g' j :: (List.ofFn g).drop (j + 1) := by
  have hj : (j : ℕ) < (List.ofFn g').length := by simp
  conv_lhs => rw [← List.take_append_drop j (List.ofFn g'), ← List.getElem_cons_drop hj]
  refine congrArg₂ (· ++ ·) (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
    (congrArg₂ List.cons (by simp) (List.ext_getElem (by simp) fun i h₁ h₂ => ?_))
  · simp only [List.length_take, List.length_ofFn, lt_min_iff] at h₁
    simpa using h ⟨i, h₁.2⟩ (Fin.ne_of_val_ne h₁.1.ne)
  · simp only [List.length_drop, List.length_ofFn] at h₁
    simpa using h ⟨j + 1 + i, by omega⟩ (Fin.ne_of_val_ne (show (j : ℕ) + 1 + i ≠ j by omega))

/-- The side between two slots is one of both. -/
theorem stdFace_gap {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i + 1 < n) :
    stdFace hn (cellTriangle ⟨i, Nat.lt_of_succ_lt hi⟩ 3) (sideMiddlePoint 1) =
      stdFace hn (cellTriangle ⟨i + 1, hi⟩ 0) (sideMiddlePoint 1) := by
  have h := (wholeSegment hn).innerGap_castSucc [] ⟨i + 1, hi⟩ false
  have hinj : Injective (doublePoint hn true) := fun z z' e =>
    (pageEquiv hn).symm.injective ((wholeSegment hn).sheet_eq_iff.1 e).1
  refine hinj ?_
  rw [← edgeMiddle_succAbove]
  exact (doublePoint_pageSide hn true _ 3 1).trans ((congrArg (fun z => z.1.1) h).trans
    (doublePoint_pageSide hn true _ 0 1).symm)

section Cells

variable {J I₀ : Type*}

/-- The side after the first cells of a list. -/
theorem endSide_take (v : J) : ∀ {l : List (Cell J I₀)} {i : ℕ} (h : i < l.length),
    endSide v (l.take (i + 1)) = l[i].side
  | _ :: _, 0, _ => rfl
  | y :: l, _ + 1, h => endSide_take y.side (l := l) (Nat.lt_of_succ_lt_succ h)

/-- **The cell of an annulus** on an end of the collar of a slot. -/
def annulusCell (μ : slotPattern.Space → J) (r : slotPattern.Space → I₀) (o e : Bool) : Cell J I₀ :=
  ringCell (fun t l => μ (slotFace o e t (sideMiddlePoint l)))
    fun t => r (slotFace o e t stdSimplex.barycenter)

variable {n : ℕ} (hn : 0 < n) (χ : Bool → couponPage n → J) (s : Bool → couponPage n → I₀)
  (j : Fin n)

/-- **The cells of a page**, with another cell at one slot of the page that is not `e`. -/
def changedCells (e : Bool) (z : Cell J I₀) (b : Bool) : List (Cell J I₀) :=
  List.ofFn fun i => if b = (!e) ∧ i = j then z else
    ringCell (fun t l => χ b (stdFace hn (cellTriangle i t) (sideMiddlePoint l)))
      fun t => s b (stdFace hn (cellTriangle i t) stdSimplex.barycenter)

theorem changedCells_self (e : Bool) (z : Cell J I₀) :
    changedCells hn χ s j e z e = pageCells hn (χ e) (s e) := by
  rw [pageCells_eq_ringCell]
  exact congrArg List.ofFn (funext fun i => if_neg fun h => by simp at h)

theorem changedCells_not (e : Bool) (z : Cell J I₀) : changedCells hn χ s j e z (!e) =
    (pageCells hn (χ !e) (s !e)).take j ++ z :: (pageCells hn (χ !e) (s !e)).drop (j + 1) := by
  rw [pageCells_eq_ringCell, changedCells, ofFn_eq_append j fun i hi => if_neg fun h => hi h.2,
    if_pos ⟨rfl, rfl⟩]

variable {label : Fin 4 → Fin 3 → J} {b : Bool}
  (hχ : ∀ i l, χ b (stdFace hn (cellTriangle j i) (sideMiddlePoint l)) = label i l)

include hχ

/-- The cells of a page by the annulus of a slot. -/
theorem pageCells_eq_append {state : Fin 4 → I₀}
    (hs : ∀ i, s b (stdFace hn (cellTriangle j i) stdSimplex.barycenter) = state i) :
    pageCells hn (χ b) (s b) = (pageCells hn (χ b) (s b)).take j ++ ringCell label state ::
      (pageCells hn (χ b) (s b)).drop (j + 1) := by
  conv_lhs => rw [pageCells_eq_ringCell, ofFn_eq_append j fun _ _ => rfl, ← pageCells_eq_ringCell]
  rw [funext₂ hχ, funext hs]

/-- The side before a slot. -/
theorem endSide_pageCells : endSide (χ b (stdFace hn (cellTriangle ⟨0, hn⟩ 0) (sideMiddlePoint 1)))
    ((pageCells hn (χ b) (s b)).take j) = label 0 1 := by
  rw [← hχ]
  obtain ⟨i, hi⟩ := j
  cases i with
  | zero => rfl
  | succ i =>
    rw [endSide_take _ (by simpa [pageCells] using Nat.lt_of_succ_lt hi), ← stdFace_gap hn hi]
    simp [pageCells_eq_ringCell, ringCell]

end Cells

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (hγ : γ.IsGFusion k) [IsIdempotentComplete C]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {ι : Type} [Finite ι] {V : ι → γ.GCentre}
  (m : ∀ a, SlitMap R (V a))

/-- **The weight of a coupon by its cells.** -/
theorem pageWeight_eq_cellsWeight {n : ℕ} (hn : 0 < n) {r r' : List (G × ι)}
    (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r')
    (χ : Bool → couponPage n → R.Label) (s : Bool → couponPage n → ℕ) :
    pageWeight hγ cr m f hn χ s = cellsWeight hγ cr (slitHom hγ cr m f)
      (χ false (stdFace hn (cellTriangle ⟨0, hn⟩ 0) (sideMiddlePoint 1)))
      (χ false (stdFace hn (cellTriangle ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ 3) (sideMiddlePoint 1)))
      (pageCells hn (χ true) (s true)) (pageCells hn (χ false) (s false)) := by
  have h := fun (j : Fin n) t => congrArg (fun q => χ false (stdFace hn (cellTriangle j t) q))
    (edgeMiddle_succAbove 1)
  exact congrFun₂ (congr (congrArg (cellsWeight hγ cr _) (h _ 0)) (h _ 3)) _ _

/-- **The weight of a coupon with one slot** on the outer end of the collar. -/
theorem pageWeight_outerCells {x y : G × ι}
    (h : ((Crossing.structure' hγ.anchor cr).action.F x.1).obj (V x.2) ⟶
      ((Crossing.structure' hγ.anchor cr).action.F y.1).obj (V y.2))
    {n : ℕ} (hn : 0 < n) (hn' : n = 1) (j : Fin n) {μ : slotPattern.Space → R.Label}
    {r : slotPattern.Space → ℕ} {χ : Bool → couponPage n → R.Label} {s : Bool → couponPage n → ℕ}
    (hχ : ∀ b i l, χ b (stdFace hn (cellTriangle j i) (sideMiddlePoint l)) =
      μ (slotFace true (!b) i (sideMiddlePoint l)))
    (hs : ∀ b i, s b (stdFace hn (cellTriangle j i) stdSimplex.barycenter) =
      r (slotFace true (!b) i stdSimplex.barycenter)) :
    pageWeight hγ cr m (placeHom (Crossing.structure' hγ.anchor cr) V [] h []) hn χ s =
      cellsWeight hγ cr (placeHom _ _ [] (strandSlit hγ cr m h) [])
        (μ (slotFace true true 0 (sideMiddlePoint 1)))
        (μ (slotFace true true 3 (sideMiddlePoint 1)))
        [annulusCell μ r true false] [annulusCell μ r true true] := by
  subst hn'
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hcells : ∀ b, pageCells hn (χ b) (s b) = [annulusCell μ r true !b] := fun b =>
    (pageCells_eq_ringCell hn _ _).trans
      (congrArg (fun y => [y]) (congrArg₂ ringCell (funext₂ (hχ b)) (funext (hs b))))
  refine (pageWeight_eq_cellsWeight hγ cr m hn _ _ _).trans ?_
  rw [slitHom_placeHom]
  exact congr (congr (congr (congrArg (cellsWeight hγ cr _) (hχ false 0 1)) (hχ false 3 1))
    (hcells true)) (hcells false)

/-- **The weight of a coupon with another annulus** at one slot. -/
theorem pageWeight_changed {n : ℕ} (hn : 0 < n) (j : Fin n) (e : Bool)
    {χ : Bool → couponPage n → R.Label} {s : Bool → couponPage n → ℕ} {r r' : List (G × ι)}
    (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r') {μ : slotPattern.Space → R.Label}
    {u : slotPattern.Space → ℕ}
    (hχ : ∀ i l, μ (slotFace false e i (sideMiddlePoint l)) =
      χ (!e) (stdFace hn (cellTriangle j i) (sideMiddlePoint l)))
    {χ' : Bool → couponPage n → R.Label} {s' : Bool → couponPage n → ℕ}
    (h₁ : ∀ b j' i l, ¬(b = (!e) ∧ j' = j) →
      χ' b (stdFace hn (cellTriangle j' i) (sideMiddlePoint l)) =
        χ b (stdFace hn (cellTriangle j' i) (sideMiddlePoint l)))
    (h₂ : ∀ b j' i, ¬(b = (!e) ∧ j' = j) →
      s' b (stdFace hn (cellTriangle j' i) stdSimplex.barycenter) =
        s b (stdFace hn (cellTriangle j' i) stdSimplex.barycenter))
    (h₃ : ∀ i l, χ' (!e) (stdFace hn (cellTriangle j i) (sideMiddlePoint l)) =
      μ (slotFace false (!e) i (sideMiddlePoint l)))
    (h₄ : ∀ i, s' (!e) (stdFace hn (cellTriangle j i) stdSimplex.barycenter) =
      u (slotFace false (!e) i stdSimplex.barycenter)) :
    pageWeight hγ cr m f hn χ' s' = cellsWeight hγ cr (slitHom hγ cr m f)
      (χ false (stdFace hn (cellTriangle ⟨0, hn⟩ 0) (sideMiddlePoint 1)))
      (χ false (stdFace hn (cellTriangle ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ 3) (sideMiddlePoint 1)))
      (changedCells hn χ s j e (annulusCell μ u false !e) true)
      (changedCells hn χ s j e (annulusCell μ u false !e) false) := by
  have hside : ∀ b j' t, t = 0 ∨ t = 3 → χ' b (stdFace hn (cellTriangle j' t) (sideMiddlePoint 1)) =
      χ b (stdFace hn (cellTriangle j' t) (sideMiddlePoint 1)) := fun b j' t ht => by
    by_cases hb : b = (!e) ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hb
      rw [h₃, ← hχ]
      exact congrArg μ (slotSide_eq_iff.2 ⟨rfl, .inr (by
        rcases ht with rfl | rfl <;> simp [ringSide])⟩)
    · exact h₁ b j' t 1 hb
  have hcells : ∀ b, pageCells hn (χ' b) (s' b) =
      changedCells hn χ s j e (annulusCell μ u false !e) b := fun b => by
    refine (pageCells_eq_ringCell hn _ _).trans (congrArg List.ofFn (funext fun i => ?_))
    split_ifs with hb
    · obtain ⟨rfl, rfl⟩ := hb
      exact congrArg₂ ringCell (funext₂ h₃) (funext h₄)
    · exact congrArg₂ ringCell (funext₂ fun t l => h₁ b i t l hb) (funext fun t => h₂ b i t hb)
  exact (pageWeight_eq_cellsWeight hγ cr m hn f χ' s').trans (congr (congr (congr
    (congrArg (cellsWeight hγ cr _) (hside _ _ 0 (.inl rfl))) (hside _ _ 3 (.inr rfl)))
      (hcells true)) (hcells false))

end FurtherTheorems.GraphHQFT

end
