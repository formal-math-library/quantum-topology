/-
The weights of the steps round the rectangles of a drawn closure.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepMonochrome
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepPaths
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRational

/-!
# Births and deaths of circles

The step round the next rectangle gives it one pigment `a`.  A birth weighs
`-1 / ∏_{j ≠ a} (x_a - x_j)` and a death `1`, up to the gauges of the two webs, and both have
degree `-(N - 1)`.

* `GlFoam.BraidDrawing.circleData`: the data of coloured rectangles.
* `GlFoam.BraidDrawing.colourMatrix_birth`, `GlFoam.BraidDrawing.colourMatrix_death`: the weights.
* `GlFoam.BraidDrawing.isMatrixOfDegree_birth`, `GlFoam.BraidDrawing.isMatrixOfDegree_death`: the
  degrees.
-/

namespace GlFoam

open Triangulation

/-- Two equal flows part no pairs. -/
theorem legWeight_self (N : ℕ) (Φ : ℤ) : legWeight N 1 Φ Φ = 0 := by simp [legWeight]

namespace BraidDrawing

variable {m N p : ℕ}

/-- The rectangles with a pigment. -/
def circlesWith (κ : Fin m → Finset (Fin N)) (i : Fin N) : Finset (Fin m) :=
  Finset.univ.filter fun q => i ∈ κ q

/-- The data of coloured rectangles: no references and the numbers of rectangles. -/
def circleData (κ : Fin m → Finset (Fin N)) : LevelData N where
  refs _ _ := ∅
  mono i := (circlesWith κ i).card
  bi i j := (circlesWith κ i).card + (circlesWith κ j).card

/-- The data fit every coloured web of rectangles. -/
theorem fits_circleData {γ : Fin (circleWeb m p).numEdges → Finset (Fin N)}
    (hγ : (circleWeb m p).IsColouring γ) : (circleData (circleColours γ)).Fits γ := by
  refine ⟨fun i j hij => ?_, ⟨fun i => ?_, fun i j hij => ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := crossings_eq_empty hγ hij.ne
    rw [h₁, h₂]
    exact SlabFoam.isLevelReference_empty
  · rw [circlesOf_filter hγ (fun s => i ∈ s) (by simp)]
    exact Even.add_self _
  · rw [circlesOf_filter hγ (fun s => ¬ (i ∈ s ↔ j ∈ s)) (by simp)]
    have hone : ∀ q, i ∈ circleColours γ q → j ∉ circleColours γ q := fun q hi hj => by
      have hc := card_circleColours hγ q
      have hle : (circleColours γ q).card ≤ 1 := by rw [hc]; split_ifs <;> omega
      exact hij.ne (Finset.card_le_one.1 hle i hi j hj)
    have : (Finset.univ.filter fun q => ¬ (i ∈ circleColours γ q ↔ j ∈ circleColours γ q)) =
        circlesWith (circleColours γ) i ∪ circlesWith (circleColours γ) j := by
      ext q
      have := hone q
      simp only [circlesWith, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hi : i ∈ circleColours γ q <;> by_cases hj : j ∈ circleColours γ q <;>
        simp [hi, hj] at this ⊢
    have hd : Disjoint (circlesWith (circleColours γ) i) (circlesWith (circleColours γ) j) :=
      Finset.disjoint_left.2 fun q hi hj =>
        hone q (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
    rw [this, Finset.card_union_of_disjoint hd, Nat.cast_add]
    exact Even.add_self _

variable (q : Fin m) {γ : Fin (circleWeb m q).numEdges → Finset (Fin N)}
  {γ' : Fin (circleWeb m (q + 1)).numEdges → Finset (Fin N)} {a : Fin N}

/-- The rectangles at two ends of a change by `a`. -/
theorem circleColours_change
    (h : (diagram (emptyWord m)).IsPigmentChange a (circleThickness q) (circleThickness (q + 1))
      ((diagram (emptyWord m)).webColour (circleThickness q) γ)
      ((diagram (emptyWord m)).webColour (circleThickness (q + 1)) γ')) (r : Fin m) :
    circleColours γ' r = if r = q then {a} else circleColours γ r := by
  split_ifs with hr
  · obtain rfl : r = q := hr
    have h0 : (diagram (emptyWord m)).webColour (circleThickness r) γ
        (.inl (seg (emptyWord m) 0 r)) = ∅ :=
      DrawnDiagram.webColour_of_absent _ (by simp [circleThickness])
    obtain ⟨-, h1⟩ := h.of_succ (x := .inl (seg (emptyWord m) 0 r)) (by simp [circleThickness])
    rw [circleColours, h1, h0, insert_empty_eq]
  · refine h.eq_of_eq (x := .inl (seg (emptyWord m) 0 r)) ?_
    have : (r : ℕ) ≠ q := fun e => hr (Fin.ext e)
    simp only [circleThickness, piecePosition_seg]
    split_ifs <;> omega

/-- A birth adds the rectangle of its pigment. -/
theorem card_circlesWith_change
    (h : (diagram (emptyWord m)).IsPigmentChange a (circleThickness q) (circleThickness (q + 1))
      ((diagram (emptyWord m)).webColour (circleThickness q) γ)
      ((diagram (emptyWord m)).webColour (circleThickness (q + 1)) γ')) (i : Fin N) :
    ((circlesWith (circleColours γ') i).card : ℤ) =
      (circlesWith (circleColours γ) i).card + if i = a then 1 else 0 := by
  have h0 : circleColours γ q = ∅ :=
    DrawnDiagram.webColour_of_absent _ (by simp [circleThickness])
  have hq : q ∉ circlesWith (circleColours γ) i := by simp [circlesWith, h0]
  have : circlesWith (circleColours γ') i =
      if i = a then insert q (circlesWith (circleColours γ) i)
      else circlesWith (circleColours γ) i := by
    ext r
    have e := circleColours_change q h r
    by_cases hr : r = q
    · subst hr
      rw [if_pos rfl] at e
      split_ifs with hi <;> simp [circlesWith, e, h0, hi]
    · rw [if_neg hr] at e
      split_ifs with hi <;> simp [circlesWith, e, hr]
  rw [this]
  split_ifs
  · rw [Finset.card_insert_of_notMem hq, Nat.cast_add, Nat.cast_one]
  · rw [add_zero]

/-- The rectangle of the next position gives exits to the circles. -/
theorem hasExits_circle :
    HasExits (circleWeb m q) (circleWeb m (q + 1)) (circleCycle q) :=
  ⟨⟨0, by rw [netFlow_circleWeb, if_neg (lt_irrefl _)]⟩,
    ⟨0, by rw [netFlow_circleWeb]; split_ifs <;> norm_num⟩,
    ⟨0, .inl (by rw [netFlow_circleWeb, if_neg (lt_irrefl _)])⟩⟩

/-- So does the same rectangle read backwards. -/
theorem hasExits_circle_rev :
    HasExits (circleWeb m (q + 1)) (circleWeb m q) (circleCycle q ∘ Fin.rev) := by
  have hflow : ∀ p', (circleWeb m p').netFlow ((circleCycle q ∘ Fin.rev) (0 : Fin 5))
      ((circleCycle q ∘ Fin.rev) (0 + 1)) = -(if (q : ℕ) < p' then 1 else 0) := fun p' => by
    rw [← netFlow_circleWeb p' q 3]
    simp only [PlaneWeb.netFlow, Function.comp_apply,
      show (0 : Fin 5).rev = 3 + 1 from rfl, show ((0 : Fin 5) + 1).rev = 3 from rfl]
    ring
  exact ⟨⟨0, by rw [hflow]; split_ifs <;> norm_num⟩,
    ⟨0, by rw [hflow, if_neg (lt_irrefl _), neg_zero]⟩,
    ⟨0, .inr (by rw [hflow, if_neg (lt_irrefl _), neg_zero])⟩⟩

/-- **The open weight of a step between coloured rectangles**, from its surfaces. -/
theorem openWeight_circles {p p' n : ℕ} [NeZero n] {P : Fin n → ℝ × ℝ} {left : Bool}
    (hs : IsCycleStep (circleWeb m p) (circleWeb m p') 1 P left)
    (he : HasExits (circleWeb m p) (circleWeb m p') P) (y : Colouring N hs.foam)
    {μ : Fin N → ℤ}
    (hμ : ∀ i, (eulerChar (hs.slab 1).vertex (y.monochrome i) +
        (circlesWith (circleColours ((hs.slab 1).topPigments y)) i).card -
        (circlesWith (circleColours ((hs.slab 1).bottomPigments y)) i).card) / 2 = μ i)
    {δ : Fin N → Fin N → ℤ}
    (hδ : ∀ i j, i < j → (eulerChar (hs.slab 1).vertex (y.bichrome i j) +
        ((circlesWith (circleColours ((hs.slab 1).topPigments y)) i).card +
          (circlesWith (circleColours ((hs.slab 1).topPigments y)) j).card : ℤ) -
        ((circlesWith (circleColours ((hs.slab 1).bottomPigments y)) i).card +
          (circlesWith (circleColours ((hs.slab 1).bottomPigments y)) j).card : ℤ)) / 2 = δ i j) :
    Colouring.openWeight (F := (hs.slab 1).toFoam) y
        (circleData (circleColours ((hs.slab 1).bottomPigments y)))
        (circleData (circleColours ((hs.slab 1).topPigments y))) =
      (-1) ^ (∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * μ i) /
        ∏ x ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ) _
          (MvPolynomial.X x.1 - MvPolynomial.X x.2) ^ δ x.1 x.2 := by
  have hb := (hs.slab 1).isColouring_bottomPigments y
  have ht := (hs.slab 1).isColouring_topPigments y
  have hc : ∀ i j, i < j → y.openCircleCount i j (∅ : Finset ((ℝ × ℝ) × (ℝ × ℝ))) ∅ = 0 := by
    intro i j hij
    obtain ⟨b₁, b₂⟩ := crossings_eq_empty hb hij.ne
    obtain ⟨t₁, t₂⟩ := crossings_eq_empty ht hij.ne
    rw [hs.openCircleCount_eq_paths 1 he y ((isThinning_circles p).isFillable _ hb)
      ((isThinning_circles p').isFillable _ ht)
      (by rw [b₁, b₂]; exact SlabFoam.isLevelReference_empty)
      (by rw [t₁, t₂]; exact SlabFoam.isLevelReference_empty)
      (sP := (Empty.elim : Empty → (ℝ × ℝ) × ℝ)) (tP := Empty.elim)
      (fun x => x.elim) (fun x => x.elim) (fun v => by simp [b₁, t₂]) fun v => by simp [b₂, t₁]]
    exact Nat.card_of_isEmpty
  simp only [Colouring.openWeight, Colouring.openSign, Colouring.openDenominator, circleData]
  congr 1
  · congr 1
    refine add_eq_left.2 ?_ |>.trans ?_
    refine Finset.sum_eq_zero fun x hx => ?_
    erw [hc x.1 x.2 (Finset.mem_filter.1 hx).2]
    rfl
    exact Finset.sum_congr rfl fun i _ => congrArg _ (hμ i)
  · exact Finset.prod_congr rfl fun x hx => by erw [hδ x.1 x.2 (Finset.mem_filter.1 hx).2]

/-- The sign and the denominator of a birth. -/
theorem birth_eq (a : Fin N) :
    (-1) ^ (∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * if i = a then 1 else 0) /
        ∏ x ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ) _
          (MvPolynomial.X x.1 - MvPolynomial.X x.2) ^
            (if x.1 = a ∨ x.2 = a then (1 : ℤ) else 0) =
      -(∏ j ∈ Finset.univ.erase a, LinkPoly.FoamEvaluation.diagonal ℤ a j)⁻¹ := by
  classical
  set f := fun i j : Fin N => algebraMap (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) (MvPolynomial.X i - MvPolynomial.X j)
  have hprod : ∏ x ∈ pigmentPairs N, f x.1 x.2 ^ (if x.1 = a ∨ x.2 = a then (1 : ℤ) else 0) =
      ∏ j ∈ Finset.univ.erase a, (if j < a then -1 else 1) * f a j := by
    rw [Finset.prod_congr rfl fun x _ =>
      show f x.1 x.2 ^ (if x.1 = a ∨ x.2 = a then (1 : ℤ) else 0) =
        if x.1 = a ∨ x.2 = a then f x.1 x.2 else 1 by split_ifs <;> simp, ← Finset.prod_filter]
    refine Finset.prod_nbij' (fun x => if x.1 = a then x.2 else x.1)
      (fun j => if j < a then (j, a) else (a, j)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hx
      simp [pigmentPairs] at hx ⊢
      split_ifs with h
      · exact fun e => hx.1.ne (h.trans e.symm)
      · exact h
    · intro j hj
      simp [pigmentPairs] at hj ⊢
      split_ifs with h
      · simp [h]
      · simpa using lt_of_le_of_ne (not_lt.1 h) (Ne.symm hj)
    · rintro ⟨i, j⟩ hx
      simp [pigmentPairs] at hx
      rcases hx with ⟨hlt, rfl | rfl⟩
      · simp [hlt.not_gt]
      · simp [hlt.ne, hlt]
    · intro j hj
      simp at hj
      rcases lt_or_ge j a with h | h
      · simp [h, h.ne]
      · simp [h.not_gt]
    · rintro ⟨i, j⟩ hx
      simp [pigmentPairs] at hx
      rcases hx with ⟨hlt, rfl | rfl⟩
      · simp [hlt.not_gt, f]
      · simp [hlt.ne, hlt, f]
  show _ / ∏ x ∈ pigmentPairs N, f x.1 x.2 ^ _ = -(∏ j ∈ Finset.univ.erase a, f a j)⁻¹
  rw [hprod, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
    show (Finset.univ.erase a).filter (· < a) = Finset.Iio a by
      ext j; simpa using fun h : j < a => h.ne, Fin.card_Iio,
    show (∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * if i = a then 1 else 0) = ((a : ℕ) + 1 : ℕ) by simp,
    zpow_natCast, pow_succ, mul_comm ((-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ^ (a : ℕ)),
    neg_one_mul, neg_div, div_mul_eq_div_div,
    div_self (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)), one_div]

/-- A colouring of the step changes the rectangles by the pigment of its membrane. -/
theorem exists_change {p p' n : ℕ} [NeZero n] {P : Fin n → ℝ × ℝ} {left : Bool}
    (hs : IsCycleStep (circleWeb m p) (circleWeb m p') 1 P left) (y : Colouring N hs.foam) :
    ∃ a, y.1 hs.membraneFacet = {a} ∧
      (diagram (emptyWord m)).IsPigmentChange a (circleThickness p) (circleThickness p')
        ((diagram (emptyWord m)).webColour (circleThickness p) ((hs.slab 1).bottomPigments y))
        ((diagram (emptyWord m)).webColour (circleThickness p') ((hs.slab 1).topPigments y)) := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hs.card_membrane y)
  refine ⟨a, ha, (DrawnDiagram.isPigmentStep_iff (isThinning_circles p) (isThinning_circles p')
    hs _ _).1 ?_⟩
  have := hs.isPigmentStep 1 y
  rwa [ha] at this

/-- Along the rectangle read backwards pigments flow backwards. -/
theorem pigmentFlow_rev {γ : Fin (circleWeb m p).numEdges → Finset (Fin N)}
    (hγ : (circleWeb m p).IsColouring γ) (i : Fin N) (k : Fin 5) :
    (circleWeb m p).pigmentFlow γ i ((circleCycle q ∘ Fin.rev) k)
        ((circleCycle q ∘ Fin.rev) (k + 1)) =
      -if i ∈ circleColours γ q then 1 else 0 := by
  have hrev : ∀ k : Fin 5, k.rev = (k + 1).rev + 1 := by decide
  rw [Function.comp_apply, Function.comp_apply, PlaneWeb.pigmentFlow_swap, hrev k,
    pigmentFlow_circleWeb hγ]

/-- The slab foam of a birth. -/
noncomputable def birth : SlabFoam (circleWeb m q) (circleWeb m (q + 1)) :=
  (isCycleStep_circle q).slab 1

/-- The slab foam of a death. -/
noncomputable def death : SlabFoam (circleWeb m (q + 1)) (circleWeb m q) :=
  (isCycleStep_circle q).symm.slab 1

/-- **A birth.**  Between gauges it divides by the differences from its pigment. -/
theorem colourMatrix_birth (hγ : (circleWeb m q).IsColouring γ)
    (hγ' : (circleWeb m (q + 1)).IsColouring γ')
    (h : (diagram (emptyWord m)).IsPigmentChange a (circleThickness q) (circleThickness (q + 1))
      ((diagram (emptyWord m)).webColour (circleThickness q) γ)
      ((diagram (emptyWord m)).webColour (circleThickness (q + 1)) γ')) :
    SlabFoam.colourMatrix N (birth q) γ γ' *
        SlabFoam.levelGauge (circleData (circleColours γ)) γ =
      SlabFoam.levelGauge (circleData (circleColours γ')) γ' *
        -(∏ j ∈ Finset.univ.erase a, LinkPoly.FoamEvaluation.diagonal ℤ a j)⁻¹ := by
  classical
  have hs := isCycleStep_circle q
  have hW := DrawnDiagram.isPieceStep_slab (N := N) (isThinning_circles (q : ℕ))
    (isThinning_circles (q + 1)) hs
  obtain ⟨y, rfl, rfl⟩ := hW.exists_colouring γ γ' hγ hγ' a h
  rw [birth]
  erw [hW.colourMatrix_eq, (hs.slab 1).transferWeight_mul_levelGauge_of_fits y
    ((isThinning_circles (q : ℕ)).isFillable _ hγ) ((isThinning_circles (q + 1)).isFillable _ hγ')
    (fits_circleData hγ) (fits_circleData hγ')]
  congr 1
  obtain ⟨b, hb, hch⟩ := exists_change hs y
  have e := (circleColours_change q hch q).symm.trans (circleColours_change q h q)
  rw [if_pos rfl, if_pos rfl] at e
  obtain rfl : b = a := Finset.singleton_injective e
  have hflow : ∀ i k, turnFlow (circleWeb m q) ((hs.slab 1).bottomPigments y) (circleCycle q) i k
      = 0 := fun i k => by
    rw [turnFlow, pigmentFlow_circleWeb hγ,
      show circleCycle q k = circleCycle q (k - 1 + 1) by rw [sub_add_cancel],
      pigmentFlow_circleWeb hγ, sub_self]
  rw [openWeight_circles hs (hasExits_circle q) y (μ := fun i => if i = b then 1 else 0)
    (δ := fun i j => if i = b ∨ j = b then 1 else 0) (fun i => ?_) fun i j hij => ?_]
  · exact birth_eq b
  · have e := hs.two_mul_eulerChar_monochrome 1 y i
    simp only [hflow, ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, hb,
      Finset.mem_singleton, Nat.cast_zero, sub_zero] at e
    rw [card_circlesWith_change q h i]
    split_ifs at e ⊢ <;> omega
  · have e := hs.two_mul_eulerChar_bichrome 1 y i j
    simp only [hflow, ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, hb,
      Finset.mem_singleton, Nat.cast_zero, sub_zero] at e
    rw [card_circlesWith_change q h i, card_circlesWith_change q h j]
    have : ¬ (i = b ∧ j = b) := fun k => hij.ne (k.1.trans k.2.symm)
    by_cases h₁ : i = b <;> by_cases h₂ : j = b <;> simp [h₁, h₂] at e this ⊢ <;> omega

/-- **A death.**  Between gauges it weighs one. -/
theorem colourMatrix_death (hγ : (circleWeb m q).IsColouring γ)
    (hγ' : (circleWeb m (q + 1)).IsColouring γ')
    (h : (diagram (emptyWord m)).IsPigmentChange a (circleThickness q) (circleThickness (q + 1))
      ((diagram (emptyWord m)).webColour (circleThickness q) γ)
      ((diagram (emptyWord m)).webColour (circleThickness (q + 1)) γ')) :
    SlabFoam.colourMatrix N (death q) γ' γ *
        SlabFoam.levelGauge (circleData (circleColours γ')) γ' =
      SlabFoam.levelGauge (circleData (circleColours γ)) γ := by
  classical
  have hs := (isCycleStep_circle q).symm
  have hW := DrawnDiagram.isPieceStep_slab (N := N) (isThinning_circles (q + 1))
    (isThinning_circles (q : ℕ)) hs
  obtain ⟨y, rfl, rfl⟩ := hW.exists_colouring γ' γ hγ' hγ a h.symm
  rw [death]
  erw [hW.colourMatrix_eq, (hs.slab 1).transferWeight_mul_levelGauge_of_fits y
    ((isThinning_circles (q + 1)).isFillable _ hγ') ((isThinning_circles (q : ℕ)).isFillable _ hγ)
    (fits_circleData hγ') (fits_circleData hγ)]
  refine mul_right_eq_self₀.2 (.inl ?_)
  obtain ⟨b, hb, hch⟩ := exists_change hs y
  have e := (circleColours_change q hch.symm q).symm.trans (circleColours_change q h q)
  rw [if_pos rfl, if_pos rfl] at e
  obtain rfl : b = a := Finset.singleton_injective e
  have hflow : ∀ i k, turnFlow (circleWeb m (q + 1)) ((hs.slab 1).bottomPigments y)
      (circleCycle q ∘ Fin.rev) i k = 0 := fun i k => by
    have e := pigmentFlow_rev q hγ' i (k - 1)
    rw [sub_add_cancel] at e
    rw [turnFlow, e, pigmentFlow_rev q hγ', sub_self]
  rw [openWeight_circles hs (hasExits_circle_rev q) y (μ := 0) (δ := 0) (fun i => ?_)
    fun i j hij => ?_]
  · simp
  · have e := hs.two_mul_eulerChar_monochrome 1 y i
    simp only [hflow, ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, hb,
      Finset.mem_singleton, Nat.cast_zero, sub_zero] at e
    rw [card_circlesWith_change q h i, Pi.zero_apply]
    split_ifs at e ⊢ <;> omega
  · have e := hs.two_mul_eulerChar_bichrome 1 y i j
    simp only [hflow, ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, hb,
      Finset.mem_singleton, Nat.cast_zero, sub_zero] at e
    rw [card_circlesWith_change q h i, card_circlesWith_change q h j, Pi.zero_apply, Pi.zero_apply]
    have : ¬ (i = b ∧ j = b) := fun k => hij.ne (k.1.trans k.2.symm)
    by_cases h₁ : i = b <;> by_cases h₂ : j = b <;> simp [h₁, h₂] at e this ⊢ <;> omega

/-- A birth has degree `-(N - 1)`. -/
theorem isMatrixOfDegree_birth :
    IsMatrixOfDegree (-((N : ℤ) - 1)) (rationalMatrix (SlabFoam.colourMatrix N (birth q))) :=
  SlabFoam.isMatrixOfDegree_colourMatrix
    ((isCycleStep_circle q).hasWeightDegree 1 (e := 0) (MvPolynomial.isHomogeneous_one _ _) (by
      have hflow : ∀ k, (circleWeb m q).netFlow (circleCycle q k) (circleCycle q (k + 1)) = 0 :=
        fun k => by rw [netFlow_circleWeb, if_neg (lt_irrefl _)]
      have hleg : ∀ k : Fin 5, legWeight N 1
          ((circleWeb m q).netFlow (circleCycle q (k - 1)) (circleCycle q k))
          ((circleWeb m q).netFlow (circleCycle q k) (circleCycle q (k + 1))) = 0 := fun k => by
        have e := hflow (k - 1)
        rw [sub_add_cancel] at e
        rw [e, hflow, legWeight_self]
      simp only [hleg, Finset.sum_const_zero]
      push_cast
      ring))
    ((isThinning_circles _).hasDualFamilies N) ((isThinning_circles _).hasDualFamilies N)

/-- A death has degree `-(N - 1)`. -/
theorem isMatrixOfDegree_death :
    IsMatrixOfDegree (-((N : ℤ) - 1)) (rationalMatrix (SlabFoam.colourMatrix N (death q))) :=
  SlabFoam.isMatrixOfDegree_colourMatrix
    ((isCycleStep_circle q).symm.hasWeightDegree 1 (e := 0) (MvPolynomial.isHomogeneous_one _ _)
      (by
      have hrev : ∀ k : Fin 5, k.rev = (k + 1).rev + 1 := by decide
      have hflow : ∀ k, (circleWeb m (q + 1)).netFlow ((circleCycle q ∘ Fin.rev) k)
          ((circleCycle q ∘ Fin.rev) (k + 1)) = -1 := fun k => by
        have e := netFlow_circleWeb (q + 1) q (k + 1).rev
        rw [← hrev k, if_pos (Nat.lt_succ_self _)] at e
        simp only [PlaneWeb.netFlow, Function.comp_apply] at e ⊢
        linarith
      have hleg : ∀ k : Fin 5, legWeight N 1
          ((circleWeb m (q + 1)).netFlow ((circleCycle q ∘ Fin.rev) (k - 1))
            ((circleCycle q ∘ Fin.rev) k))
          ((circleWeb m (q + 1)).netFlow ((circleCycle q ∘ Fin.rev) k)
            ((circleCycle q ∘ Fin.rev) (k + 1))) = 0 := fun k => by
        have e := hflow (k - 1)
        rw [sub_add_cancel] at e
        rw [e, hflow, legWeight_self]
      simp only [hleg, Finset.sum_const_zero]
      push_cast
      ring))
    ((isThinning_circles _).hasDualFamilies N) ((isThinning_circles _).hasDualFamilies N)

end BraidDrawing

end GlFoam
