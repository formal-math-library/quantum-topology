/-
The shift by the turned crossings of an oriented composite, crossing by crossing.
-/
import Canon.FoamCategories.Sl2.LinkComplex
import Canon.Lemmas.Diagram.SlicedLookup
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.GradingShifts
import Canon.Lemmas.FoamCategories.Sl2.DiagramCircles
import Canon.Lemmas.FoamCategories.Sl2.SmoothedWord

/-!
# The shift by the turned crossings

* `FurtherTheory.Sl2Homology.sumFourth_dartEnds`: the crossings of a sliced word that are
  `crossNeg`, counted at their first ends.
* `FurtherTheory.Sl2Homology.turnShift_eq_sum`: a crossing of two strands that run the same way adds
  `0` to the shift, and every other crossing adds its sign.
-/

open CategoryTheory Bicategory PresentedBicategory
open Diagram Diagram.Sliced
open FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.Sl2Homology

section Blocks

variable {α β : Type*} (d : α) (f : α → ℤ)

/-- The sum of the values of `f` at every fourth entry of a list. -/
def sumFourth (L : List α) : ℤ := ∑ c ∈ Finset.range (L.length / 4), f (L.getD (4 * c) d)

theorem sumFourth_append {L : List α} (hL : 4 ∣ L.length) (L' : List α) :
    sumFourth d f (L ++ L') = sumFourth d f L + sumFourth d f L' := by
  obtain ⟨n, hn⟩ := hL
  have h : (L ++ L').length / 4 = n + L'.length / 4 := by
    rw [List.length_append, hn]; omega
  have h' : L.length / 4 = n := by omega
  rw [sumFourth, h, Finset.sum_range_add, sumFourth, h', sumFourth]
  congr 1 <;> refine Finset.sum_congr rfl fun c hc => ?_
  · rw [List.getD_append _ _ _ _ (by rw [hn]; have := Finset.mem_range.1 hc; omega)]
  · rw [List.getD_append_right _ _ _ _ (by rw [hn]; omega), hn]
    congr 2
    omega

theorem sumFourth_flatMap (F : β → List α) : ∀ l : List β, (∀ x ∈ l, 4 ∣ (F x).length) →
    sumFourth d f (l.flatMap F) = (l.map fun x => sumFourth d f (F x)).sum
  | [], _ => by simp [sumFourth]
  | x :: l, h => by
    rw [List.flatMap_cons, sumFourth_append d f (h x (by simp)), List.map_cons, List.sum_cons,
      sumFourth_flatMap F l fun y hy => h y (by simp [hy])]

/-- A sum over the places of a list is a sum over its entries. -/
theorem sum_range_getD (l : List α) :
    ((List.range l.length).map fun k => f (l.getD k d)).sum = (l.map f).sum :=
  congrArg List.sum (List.ext_getElem (by simp) fun i _ h => by
    simp [List.getElem_map] at h ⊢
    simp [h])

end Blocks

variable {m : ℕ} {ℓ : Labels m} (w : List (List Elementary))

/-- The number of the crossings of a word that are `crossNeg`, counted at their first ends. -/
theorem sumFourth_dartEnds :
    sumFourth (0, false, 0) (fun g => if isNegEnd w g = true then 1 else 0) (dartEnds w) =
      w.flatten.count .crossNeg := by
  have hrow : ∀ j k, k < (layer w j).length →
      let L := (pieceEnds j ((layer w j).getD k .id) (simpleEnds ((layer w j).take k) true)
        (simpleEnds ((layer w j).take k) false)).filter (isCrossEnd w)
      4 ∣ L.length ∧ sumFourth (0, false, 0) (fun g => if isNegEnd w g = true then 1 else 0) L =
        if (layer w j).getD k .id = .crossNeg then 1 else 0 := by
    intro j k hk
    have hl := eq_take_append_getD_cons_drop hk
    simp only [filter_isCrossEnd_pieceEnds hl]
    generalize (layer w j).getD k .id = e at hl ⊢
    by_cases he : e.isCross = true
    · have h4 := length_pieceEnds_of_isCross he j (simpleEnds ((layer w j).take k) true)
        (simpleEnds ((layer w j).take k) false)
      have h0 : 0 < (pieceEnds j e (simpleEnds ((layer w j).take k) true)
        (simpleEnds ((layer w j).take k) false)).length := by rw [h4]; exact Nat.succ_pos 3
      obtain ⟨-, a, ha⟩ := pieceAt_of_mem_pieceEnds hl (List.getElem_mem h0)
      rw [if_pos he, sumFourth, h4]
      refine ⟨dvd_rfl, ?_⟩
      simp only [Nat.div_self (Nat.succ_pos 3), Finset.sum_range_one, mul_zero]
      rw [List.getD_eq_getElem _ _ h0, isNegEnd, ha]
      cases e <;> rfl
    · have he' : e ≠ .crossNeg := by rintro rfl; exact he rfl
      rw [if_neg he, if_neg he']
      exact ⟨dvd_zero _, by simp [sumFourth]⟩
  rw [dartEnds_eq_flatMap, sumFourth_flatMap]
  · have hj : ∀ j, sumFourth (0, false, 0) (fun g => if isNegEnd w g = true then 1 else 0)
        ((List.range (layer w j).length).flatMap fun k =>
          (pieceEnds j ((layer w j).getD k .id) (simpleEnds ((layer w j).take k) true)
            (simpleEnds ((layer w j).take k) false)).filter (isCrossEnd w)) =
          ((w.getD j []).count .crossNeg : ℤ) := fun j => by
      rw [sumFourth_flatMap _ _ _ _ fun k hk => (hrow j k (List.mem_range.1 hk)).1,
        List.map_congr_left fun k hk => (hrow j k (List.mem_range.1 hk)).2,
        sum_range_getD Elementary.id (fun e => if e = .crossNeg then 1 else 0),
        List.sum_map_ite_eq _ (fun _ => 1) fun _ => 0]
      simp [layer]
    simp only [hj]
    rw [sum_range_getD [] (fun s : List Elementary => (s.count .crossNeg : ℤ)), List.count_flatten]
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  · intro j _
    rw [length_flatMap_filter_pieceEnds w j _ le_rfl]
    exact ⟨_, rfl⟩

variable {w}

/-- The crossings `crossNeg` of an oriented sliced diagram less its negative crossings. -/
theorem count_crossNeg_sub_card (hw : IsSliced w 0 0) {D : PD} (hD : toPD w = D)
    (o : D.Orientation) :
    (w.flatten.count Elementary.crossNeg : ℤ) -
        ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) =
      ∑ c : D.Crossing, if o.out (c, 0) = o.out (c, 1) then 0 else D.sign o c := by
  obtain rfl : D = wordPD w hw := hD.symm.trans (toPD_eq_wordPD hw)
  have hcount : (w.flatten.count Elementary.crossNeg : ℤ) =
      ∑ c : (wordPD w hw).Crossing, if (wordPD w hw).oddOver c = true then 1 else 0 := by
    rw [← sumFourth_dartEnds, sumFourth, Finset.sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [PD.oddOver, PD.overOfOdd]
  rw [hcount, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [PD.sign]
  cases (wordPD w hw).oddOver c <;> cases o.out (c, 0) <;> cases o.out (c, 1) <;> simp

/-- **A crossing of two strands that run the same way adds `0`** to the shift by the turned
crossings, and every other crossing adds its sign. -/
theorem turnShift_eq_sum (hℓ : IsClosedLabels ℓ) {w : List (Letter m)}
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (o : (linkDiagram ℓ w).Orientation) :
    turnShift ℓ w o = ∑ c : (linkDiagram ℓ w).Crossing,
      if o.out (c, 0) = o.out (c, 1) then 0 else (linkDiagram ℓ w).sign o c :=
  count_crossNeg_sub_card (isSliced_linkRows_zero hℓ hw) rfl o

/-- Translation by `0` changes nothing. -/
def shiftZeroIso (a b : FoamZero m) : FoamZero.shift a b 0 ≅ 𝟭 (a ⟶ b) :=
  SkewHowe.sumShiftIso (B := FoamZeroDiagrams m) (FormalSums.as a) (FormalSums.as b) 0 ≪≫
    rightUnitorNatIso a b

/-- **If the two strands of every crossing run the same way**, the complex of the diagram is the
composite of the complexes of the letters. -/
theorem nonempty_linkComplex_of_parallel (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (o : (linkDiagram ℓ w).Orientation)
    (ho : ∀ c, o.out (c, 0) = o.out (c, 1)) :
    Nonempty ((linkComplex hℓ w hw o).1 ≅ (wordComplex w hw).1) := by
  have h : turnShift ℓ w o = 0 := by
    rw [turnShift_eq_sum hℓ hw]
    exact Finset.sum_eq_zero fun c _ => if_pos (ho c)
  have key : ∀ n, n = 0 → Nonempty ((moveUp (wordComplex w hw) n).1 ≅
      (wordComplex w hw).1) := by
    rintro _ rfl
    exact ⟨(shiftFunctorZero _ ℤ).app _ ≪≫
      (NatIso.mapHomologicalComplex (shiftZeroIso _ _) (ComplexShape.up ℤ)).app _⟩
  exact key _ h

end FurtherTheory.Sl2Homology

end
