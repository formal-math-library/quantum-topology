/-
Rasmussen's invariant of a connected sum of two planar knot diagrams.
-/
import Canon.Lemmas.Lee.DartCube
import Canon.Lemmas.Lee.GradingBounds
import Canon.Lemmas.Khovanov.LeeCubeSum
import Canon.Lemmas.Diagram.ConnectSumCircles

/-!
# Rasmussen's invariant of a connected sum of diagrams

Let `D₁` and `D₂` be oriented planar diagrams of knots, `a` a dart of `D₁` and `b` a dart of
`D₂` with the same direction, and suppose that the connected sum `D₁.connectSum a D₂ b` is a
planar diagram of a knot.  Then

  `rasmussenS (D₁.connectSum a D₂ b) = rasmussenS D₁ + rasmussenS D₂`.

The cube of resolutions of the sum is the product of the cubes of the summands with the circles
through `a` and `b` merged (`KhovanovB.isSumCube_connectSum`).  The merge of the two circles
carries the product of two cycles of top degree to a cycle of the sum with a nonzero canonical
coordinate, which bounds `s_max` of the sum from below; the split of the merged circle, followed
by the product of two functionals that detect the canonical classes in the bottom degree, bounds
`s_min` of the sum from above; and `s_max = s_min + 2` for the three diagrams.
-/

namespace KhovanovB

open Diagram LeeCube CubeCommutes

variable {D₁ D₂ : PD} {a : D₁.Dart} {b : D₂.Dart}

/-- The circle of a state of the connected sum through a dart of one of the summands. -/
def sumCircleOf (a : D₁.Dart) (b : D₂.Dart) (s : (D₁.connectSum a D₂ b).State)
    (x : D₁.Dart ⊕ D₂.Dart) : (D₁.connectSum a D₂ b).Circle s :=
  (D₁.connectSum a D₂ b).dartCircle s (PD.sumDart D₁ D₂ x)

/-- Equality of the circles of a state of a connected sum can be decided. -/
instance instDecidableEqSumCircle (s : Fin (D₁.numCrossings + D₂.numCrossings) → Bool) :
    DecidableEq ((D₁.connectSum a D₂ b).Circle s) :=
  PD.instDecidableEqCircle (D₁.connectSum a D₂ b) s

/-- A state of a connected sum has finitely many circles. -/
instance instFintypeSumCircle (s : Fin (D₁.numCrossings + D₂.numCrossings) → Bool) :
    Fintype ((D₁.connectSum a D₂ b).Circle s) :=
  PD.instFintypeCircle (D₁.connectSum a D₂ b) s

/-- The darts in a fixed position at the crossings of the two summands are the darts in that
position at the crossings of the sum. -/
theorem sumDart_prodPoint (i : ZMod 4) (c : Fin (D₁.numCrossings + D₂.numCrossings)) :
    PD.sumDart D₁ D₂ (prodPoint (fun c : Fin D₁.numCrossings => ((c, i) : D₁.Dart))
      (fun c : Fin D₂.numCrossings => ((c, i) : D₂.Dart)) c) = (c, i) := by
  induction c using Fin.addCases with
  | left c => rw [prodPoint, Fin.addCases_left]; rfl
  | right c => rw [prodPoint, Fin.addCases_right]; rfl

/-- **The cube of a connected sum.**  The cube of resolutions of a connected sum of two planar
diagrams without components without crossings is the product of the cubes of the summands with
the circles through the two chosen darts merged. -/
theorem isSumCube_connectSum (h₁ : D₁.IsPlanar) (h₂ : D₂.IsPlanar)
    (hJ : (D₁.connectSum a D₂ b).IsPlanar) (hl₁ : D₁.loops = 0) (hl₂ : D₂.loops = 0) :
    IsSumCube (CircB := fun s => (D₁.connectSum a D₂ b).Circle s) D₁.dartCircle D₂.dartCircle
      (sumCircleOf a b) (fun c => ((c, 0) : D₁.Dart)) (fun c => ((c, 2) : D₁.Dart))
      (fun c => ((c, 0) : D₂.Dart)) (fun c => ((c, 2) : D₂.Dart)) a b where
  surj₁ := PD.dartCircle_surjective hl₁
  surj₂ := PD.dartCircle_surjective hl₂
  surj s := by
    have hl : (D₁.connectSum a D₂ b).loops = 0 := by
      rw [PD.connectSum_loops, hl₁, hl₂]
    exact (PD.dartCircle_surjective hl s).comp (PD.sumDart D₁ D₂).surjective
  ms₁ := mergeOrSplit_dartCircle h₁
  ms₂ := mergeOrSplit_dartCircle h₂
  ms s s' c hs hs' := by
    have key : MergeOrSplit ((D₁.connectSum a D₂ b).dartCircle s)
        ((D₁.connectSum a D₂ b).dartCircle s')
        (PD.sumDart D₁ D₂ (prodPoint (fun c : Fin D₁.numCrossings => ((c, 0) : D₁.Dart))
          (fun c : Fin D₂.numCrossings => ((c, 0) : D₂.Dart)) c))
        (PD.sumDart D₁ D₂ (prodPoint (fun c : Fin D₁.numCrossings => ((c, 2) : D₁.Dart))
          (fun c : Fin D₂.numCrossings => ((c, 2) : D₂.Dart)) c)) := by
      rw [sumDart_prodPoint, sumDart_prodPoint]
      exact mergeOrSplit_dartCircle hJ s s' c hs hs'
    exact MergeOrSplit.comp (PD.sumDart D₁ D₂) key
  refines s := by
    refine ⟨Sum.inl_ne_inr, ?_, ?_⟩
    · exact (PD.connectSum_dartCircle_sumInl_eq_sumInr_iff h₁ h₂ s a b).2 ⟨rfl, rfl⟩
    · rintro (d | d) (d' | d')
      · have key := PD.connectSum_dartCircle_sumInl_eq_sumInl_iff (a := a) (b := b) h₁ h₂ s d d'
        show (D₁.connectSum a D₂ b).dartCircle s (PD.sumInl a b d) =
          (D₁.connectSum a D₂ b).dartCircle s (PD.sumInl a b d') ↔ _
        rw [key]
        simp only [prodCircleOf, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq, or_false]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h, h'⟩)
          · exact h
          · exact h.trans h'.symm
      · have key := PD.connectSum_dartCircle_sumInl_eq_sumInr_iff (a := a) (b := b) h₁ h₂ s d d'
        show (D₁.connectSum a D₂ b).dartCircle s (PD.sumInl a b d) =
          (D₁.connectSum a D₂ b).dartCircle s (PD.sumInr a b d') ↔ _
        rw [key]
        simp only [prodCircleOf, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, or_false, false_or]
        rfl
      · have key := PD.connectSum_dartCircle_sumInl_eq_sumInr_iff (a := a) (b := b) h₁ h₂ s d' d
        show (D₁.connectSum a D₂ b).dartCircle s (PD.sumInr a b d) =
          (D₁.connectSum a D₂ b).dartCircle s (PD.sumInl a b d') ↔ _
        rw [eq_comm, key]
        simp only [prodCircleOf, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, or_false, false_or]
        exact and_comm
      · have key := PD.connectSum_dartCircle_sumInr_eq_sumInr_iff (a := a) (b := b) h₁ h₂ s d d'
        show (D₁.connectSum a D₂ b).dartCircle s (PD.sumInr a b d) =
          (D₁.connectSum a D₂ b).dartCircle s (PD.sumInr a b d') ↔ _
        rw [key]
        simp only [prodCircleOf, Sum.map_inl, Sum.map_inr, Sum.inr.injEq, reduceCtorEq, false_or]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h, h'⟩)
          · exact h
          · exact h.trans h'.symm

/-- Lee's incidence matrix of the cube of the connected sum pointed by the darts of the two
summands is the matrix of the cube pointed by the darts of the sum. -/
theorem leeMatrix_sumCircleOf :
    leeMatrix (sumCircleOf a b)
        (prodPoint (fun c : Fin D₁.numCrossings => ((c, 0) : D₁.Dart))
          (fun c : Fin D₂.numCrossings => ((c, 0) : D₂.Dart)))
        (prodPoint (fun c : Fin D₁.numCrossings => ((c, 2) : D₁.Dart))
          (fun c : Fin D₂.numCrossings => ((c, 2) : D₂.Dart))) =
      leeMatrix (D₁.connectSum a D₂ b).dartCircle
        (fun c => ((c, 0) : (D₁.connectSum a D₂ b).Dart))
        (fun c => ((c, 2) : (D₁.connectSum a D₂ b).Dart)) := by
  have key := leeMatrix_comp (D₁.connectSum a D₂ b).dartCircle (PD.sumDart D₁ D₂)
    (PD.sumDart D₁ D₂).surjective
    (prodPoint (fun c : Fin D₁.numCrossings => ((c, 0) : D₁.Dart))
      (fun c : Fin D₂.numCrossings => ((c, 0) : D₂.Dart)))
    (prodPoint (fun c : Fin D₁.numCrossings => ((c, 2) : D₁.Dart))
      (fun c : Fin D₂.numCrossings => ((c, 2) : D₂.Dart)))
  refine key.trans ?_
  have e0 : (fun c => PD.sumDart D₁ D₂
      (prodPoint (fun c : Fin D₁.numCrossings => ((c, 0) : D₁.Dart))
        (fun c : Fin D₂.numCrossings => ((c, 0) : D₂.Dart)) c)) =
      fun c => ((c, 0) : (D₁.connectSum a D₂ b).Dart) := funext fun c => sumDart_prodPoint 0 c
  have e2 : (fun c => PD.sumDart D₁ D₂
      (prodPoint (fun c : Fin D₁.numCrossings => ((c, 2) : D₁.Dart))
        (fun c : Fin D₂.numCrossings => ((c, 2) : D₂.Dart)) c)) =
      fun c => ((c, 2) : (D₁.connectSum a D₂ b).Dart) := funext fun c => sumDart_prodPoint 2 c
  exact congrArg₂ (leeMatrix (D₁.connectSum a D₂ b).dartCircle) e0 e2

/-- The number of indices of `Fin (m + n)` with a property is the number of the first `m` indices
with the property plus the number of the last `n`. -/
theorem card_filter_fin_add {m n : ℕ} (P : Fin (m + n) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun i : Fin m => P (Fin.castAdd n i)).card +
        (Finset.univ.filter fun j : Fin n => P (Fin.natAdd m j)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]

/-- The crossings of a connected sum of oriented diagrams have the signs of the crossings of the
summands, so the shifts of the `q`-gradings add. -/
theorem crossingShift_connectSum (o₁ : D₁.Orientation) (o₂ : D₂.Orientation)
    (hab : o₁.out a = o₂.out b) :
    crossingShift (D₁.connectSum a D₂ b) (o₁.connectSum o₂ hab) =
      crossingShift D₁ o₁ + crossingShift D₂ o₂ := by
  have hL : ∀ c : D₁.Crossing,
      (D₁.connectSum a D₂ b).sign (o₁.connectSum o₂ hab) (Fin.castAdd D₂.numCrossings c) =
        D₁.sign o₁ c := by
    intro c
    have h0 : (o₁.connectSum o₂ hab).out (Fin.castAdd D₂.numCrossings c, 0) = o₁.out (c, 0) :=
      PD.Orientation.connectSum_out_sumInl (a := a) (b := b) (h := hab) (c, 0)
    have h1 : (o₁.connectSum o₂ hab).out (Fin.castAdd D₂.numCrossings c, 1) = o₁.out (c, 1) :=
      PD.Orientation.connectSum_out_sumInl (a := a) (b := b) (h := hab) (c, 1)
    have h2 := PD.connectSum_oddOver_castAdd (a := a) (b := b) c
    unfold PD.sign
    rw [h0, h1, h2]
  have hR : ∀ c : D₂.Crossing,
      (D₁.connectSum a D₂ b).sign (o₁.connectSum o₂ hab) (Fin.natAdd D₁.numCrossings c) =
        D₂.sign o₂ c := by
    intro c
    have h0 : (o₁.connectSum o₂ hab).out (Fin.natAdd D₁.numCrossings c, 0) = o₂.out (c, 0) :=
      PD.Orientation.connectSum_out_sumInr (a := a) (b := b) (h := hab) (c, 0)
    have h1 : (o₁.connectSum o₂ hab).out (Fin.natAdd D₁.numCrossings c, 1) = o₂.out (c, 1) :=
      PD.Orientation.connectSum_out_sumInr (a := a) (b := b) (h := hab) (c, 1)
    have h2 := PD.connectSum_oddOver_natAdd (a := a) (b := b) c
    unfold PD.sign
    rw [h0, h1, h2]
  unfold crossingShift
  have e1 := @card_filter_fin_add D₁.numCrossings D₂.numCrossings
    (fun c => (D₁.connectSum a D₂ b).sign (o₁.connectSum o₂ hab) c = 1)
    (fun c => inferInstanceAs (Decidable (_ = (1 : ℤ))))
  have e2 := @card_filter_fin_add D₁.numCrossings D₂.numCrossings
    (fun c => (D₁.connectSum a D₂ b).sign (o₁.connectSum o₂ hab) c = -1)
    (fun c => inferInstanceAs (Decidable (_ = (-1 : ℤ))))
  simp only [hL, hR] at e1 e2
  have e1' : ((Finset.univ.filter fun c =>
      (D₁.connectSum a D₂ b).sign (o₁.connectSum o₂ hab) c = 1).card : ℤ) =
      ((Finset.univ.filter fun c => D₁.sign o₁ c = 1).card : ℤ) +
        ((Finset.univ.filter fun c => D₂.sign o₂ c = 1).card : ℤ) := by
    exact_mod_cast e1
  have e2' : ((Finset.univ.filter fun c =>
      (D₁.connectSum a D₂ b).sign (o₁.connectSum o₂ hab) c = -1).card : ℤ) =
      ((Finset.univ.filter fun c => D₁.sign o₁ c = -1).card : ℤ) +
        ((Finset.univ.filter fun c => D₂.sign o₂ c = -1).card : ℤ) := by
    exact_mod_cast e2
  rw [e1', e2']
  ring

/-- The canonical colouring of the sum cube given by an alternating enhanced state of the
connected sum is alternating. -/
theorem col_sumCircleOf_of_isAlternating {y₀ : EnhancedState (D₁.connectSum a D₂ b)}
    (hy₀ : y₀.IsAlternating) (c : Fin (D₁.numCrossings + D₂.numCrossings)) :
    col (sumCircleOf a b) (EnhancedState.equivSigma _ y₀)
        (prodPoint (fun c : Fin D₁.numCrossings => ((c, 0) : D₁.Dart))
          (fun c : Fin D₂.numCrossings => ((c, 0) : D₂.Dart)) c) ≠
      col (sumCircleOf a b) (EnhancedState.equivSigma _ y₀)
        (prodPoint (fun c : Fin D₁.numCrossings => ((c, 2) : D₁.Dart))
          (fun c : Fin D₂.numCrossings => ((c, 2) : D₂.Dart)) c) := by
  show y₀.label ((D₁.connectSum a D₂ b).dartCircle y₀.state (PD.sumDart D₁ D₂ _)) ≠
    y₀.label ((D₁.connectSum a D₂ b).dartCircle y₀.state (PD.sumDart D₁ D₂ _))
  rw [sumDart_prodPoint, sumDart_prodPoint]
  exact hy₀ c

variable (o₁ : D₁.Orientation) (o₂ : D₂.Orientation) (hab : o₁.out a = o₂.out b)

/-- **The merge bound.**  For planar diagrams of knots, `s_max` of a connected sum is at least the
sum of the two `s_max` minus one. -/
theorem le_sMax_connectSum (h₁ : D₁.IsPlanar) (h₂ : D₂.IsPlanar)
    (hJ : (D₁.connectSum a D₂ b).IsPlanar) (hc₁ : D₁.numComponentsB = 1)
    (hc₂ : D₂.numComponentsB = 1) (hcJ : (D₁.connectSum a D₂ b).numComponentsB = 1) :
    sMax D₁ o₁ + sMax D₂ o₂ - 1 ≤ sMax (D₁.connectSum a D₂ b) (o₁.connectSum o₂ hab) := by
  have hl₁ : D₁.loops = 0 :=
    ((D₁.numComponents_eq_one_iff.1 hc₁).resolve_left fun h => (Fin.pos a.1).ne' h.1).2
  have hl₂ : D₂.loops = 0 :=
    ((D₂.numComponents_eq_one_iff.1 hc₂).resolve_left fun h => (Fin.pos b.1).ne' h.1).2
  have hlJ : (D₁.connectSum a D₂ b).loops = 0 := by rw [PD.connectSum_loops, hl₁, hl₂]
  have hS := isSumCube_connectSum (a := a) (b := b) h₁ h₂ hJ hl₁ hl₂
  obtain ⟨z₁, hz₁, hm₁, hx₁⟩ := exists_cycle_sMax o₁ h₁ hc₁
  obtain ⟨z₂, hz₂, hm₂, hx₂⟩ := exists_cycle_sMax o₂ h₂ hc₂
  obtain ⟨y₀, hy₀⟩ := exists_isAlternating hJ hcJ
  have hy := col_sumCircleOf_of_isAlternating hy₀
  have hz₁' : Matrix.vecMul (cubeEquiv D₁ z₁) (leeMatrix D₁.dartCircle
      (fun c => ((c, 0) : D₁.Dart)) (fun c => ((c, 2) : D₁.Dart))) = 0 := by
    rw [← cubeEquiv_leeDifferential h₁ hl₁, hz₁, map_zero]
  have hz₂' : Matrix.vecMul (cubeEquiv D₂ z₂) (leeMatrix D₂.dartCircle
      (fun c => ((c, 0) : D₂.Dart)) (fun c => ((c, 2) : D₂.Dart))) = 0 := by
    rw [← cubeEquiv_leeDifferential h₂ hl₂, hz₂, map_zero]
  have hd₁ := (mem_qFiltration_iff_cubeEquiv o₁ _ z₁).1 hm₁
  have hd₂ := (mem_qFiltration_iff_cubeEquiv o₂ _ z₂).1 hm₂
  have hZ := hS.vecMul_mergeChain_leeMatrix hz₁' hz₂'
  obtain ⟨ZJ, hZJ⟩ : ∃ ZJ : EnhancedState (D₁.connectSum a D₂ b) → ℚ,
      cubeEquiv (D₁.connectSum a D₂ b) ZJ =
        hS.mergeChain (cubeEquiv D₁ z₁) (cubeEquiv D₂ z₂) :=
    ⟨fun e => hS.mergeChain (cubeEquiv D₁ z₁) (cubeEquiv D₂ z₂)
      (EnhancedState.equivSigma _ e), rfl⟩
  refine le_sMax_of_leeCoord_ne_zero (o₁.connectSum o₂ hab) hJ (z := ZJ) ?_ ?_ hy₀ ?_
  · apply (cubeEquiv (D₁.connectSum a D₂ b)).injective
    rw [cubeEquiv_leeDifferential hJ hlJ, hZJ, map_zero, ← leeMatrix_sumCircleOf]
    exact hZ
  · rw [mem_qFiltration_iff_cubeEquiv, hZJ]
    intro w hw
    have h3 : sMax D₁ o₁ - crossingShift D₁ o₁ + (sMax D₂ o₂ - crossingShift D₂ o₂) - 1 ≤
        CubeDegree.qDegree w :=
      hS.qDegree_of_mergeChain_ne_zero
        (fun x hx => by have := hd₁ x hx; omega) (fun x hx => by have := hd₂ x hx; omega) hw
    rw [crossingShift_connectSum]
    omega
  · have hc := hS.coord_mergeChain (cubeEquiv D₁ z₁) (cubeEquiv D₂ z₂)
      (EnhancedState.equivSigma _ y₀)
    have key : leeCoord y₀ ZJ =
        coord (prodFst (hS.pull (EnhancedState.equivSigma _ y₀))) (cubeEquiv D₁ z₁) *
          coord (prodSnd (hS.pull (EnhancedState.equivSigma _ y₀))) (cubeEquiv D₂ z₂) := by
      rw [leeCoord_eq_coord_cubeEquiv, hZJ]
      exact hc
    rw [key]
    refine mul_ne_zero ?_ ?_
    · exact hx₁ ((EnhancedState.equivSigma D₁).symm
        (prodFst (hS.pull (EnhancedState.equivSigma _ y₀)))) (fun c => hS.col_prodFst_pull hy c)
    · exact hx₂ ((EnhancedState.equivSigma D₂).symm
        (prodSnd (hS.pull (EnhancedState.equivSigma _ y₀)))) (fun c => hS.col_prodSnd_pull hy c)

/-- **The split bound.**  For planar diagrams of knots, `s_min` of a connected sum is at most the
sum of the two `s_min` plus one. -/
theorem sMin_connectSum_le (h₁ : D₁.IsPlanar) (h₂ : D₂.IsPlanar)
    (hJ : (D₁.connectSum a D₂ b).IsPlanar) (hc₁ : D₁.numComponentsB = 1)
    (hc₂ : D₂.numComponentsB = 1) (hcJ : (D₁.connectSum a D₂ b).numComponentsB = 1) :
    sMin (D₁.connectSum a D₂ b) (o₁.connectSum o₂ hab) ≤ sMin D₁ o₁ + sMin D₂ o₂ + 1 := by
  have hl₁ : D₁.loops = 0 :=
    ((D₁.numComponents_eq_one_iff.1 hc₁).resolve_left fun h => (Fin.pos a.1).ne' h.1).2
  have hl₂ : D₂.loops = 0 :=
    ((D₂.numComponents_eq_one_iff.1 hc₂).resolve_left fun h => (Fin.pos b.1).ne' h.1).2
  have hlJ : (D₁.connectSum a D₂ b).loops = 0 := by rw [PD.connectSum_loops, hl₁, hl₂]
  have hS := isSumCube_connectSum (a := a) (b := b) h₁ h₂ hJ hl₁ hl₂
  obtain ⟨y₀, hy₀⟩ := exists_isAlternating hJ hcJ
  have hy := col_sumCircleOf_of_isAlternating hy₀
  have hx₁ : ((EnhancedState.equivSigma D₁).symm (prodFst (hS.pull
      (EnhancedState.equivSigma _ y₀)))).IsAlternating := fun c => hS.col_prodFst_pull hy c
  have hx₂ : ((EnhancedState.equivSigma D₂).symm (prodSnd (hS.pull
      (EnhancedState.equivSigma _ y₀)))).IsAlternating := fun c => hS.col_prodSnd_pull hy c
  obtain ⟨φ₁, hφ₁d, hφ₁F, hφ₁x⟩ := exists_functional_sMin o₁ h₁ hc₁ hx₁
  obtain ⟨φ₂, hφ₂d, hφ₂F, hφ₂x⟩ := exists_functional_sMin o₂ h₂ hc₂ hx₂
  have h1d : ∀ g, (φ₁ ∘ₗ (cubeEquiv D₁).symm.toLinearMap) (Matrix.vecMul g
      (leeMatrix D₁.dartCircle (fun c => ((c, 0) : D₁.Dart)) (fun c => ((c, 2) : D₁.Dart)))) =
      0 := by
    intro g
    have h3 := cubeEquiv_leeDifferential h₁ hl₁ ((cubeEquiv D₁).symm g)
    rw [LinearEquiv.apply_symm_apply] at h3
    show φ₁ ((cubeEquiv D₁).symm (Matrix.vecMul g _)) = 0
    rw [← h3, LinearEquiv.symm_apply_apply]
    exact hφ₁d _
  have h2d : ∀ g, (φ₂ ∘ₗ (cubeEquiv D₂).symm.toLinearMap) (Matrix.vecMul g
      (leeMatrix D₂.dartCircle (fun c => ((c, 0) : D₂.Dart)) (fun c => ((c, 2) : D₂.Dart)))) =
      0 := by
    intro g
    have h3 := cubeEquiv_leeDifferential h₂ hl₂ ((cubeEquiv D₂).symm g)
    rw [LinearEquiv.apply_symm_apply] at h3
    show φ₂ ((cubeEquiv D₂).symm (Matrix.vecMul g _)) = 0
    rw [← h3, LinearEquiv.symm_apply_apply]
    exact hφ₂d _
  have h1F : ∀ x, sMin D₁ o₁ + 1 - crossingShift D₁ o₁ ≤ CubeDegree.qDegree x →
      (φ₁ ∘ₗ (cubeEquiv D₁).symm.toLinearMap) (Pi.single x 1) = 0 := by
    intro x hx
    show φ₁ ((cubeEquiv D₁).symm (Pi.single x 1)) = 0
    apply hφ₁F
    rw [mem_qFiltration_iff_cubeEquiv, LinearEquiv.apply_symm_apply]
    intro w hw
    have hwx : w = x := by
      by_contra hne
      exact hw (Pi.single_eq_of_ne hne 1)
    subst hwx
    omega
  have h2F : ∀ x, sMin D₂ o₂ + 1 - crossingShift D₂ o₂ ≤ CubeDegree.qDegree x →
      (φ₂ ∘ₗ (cubeEquiv D₂).symm.toLinearMap) (Pi.single x 1) = 0 := by
    intro x hx
    show φ₂ ((cubeEquiv D₂).symm (Pi.single x 1)) = 0
    apply hφ₂F
    rw [mem_qFiltration_iff_cubeEquiv, LinearEquiv.apply_symm_apply]
    intro w hw
    have hwx : w = x := by
      by_contra hne
      exact hw (Pi.single_eq_of_ne hne 1)
    subst hwx
    omega
  have hlt := sMin_lt_of_functional (o₁.connectSum o₂ hab) hJ
    (hS.splitFunctional (φ₁ ∘ₗ (cubeEquiv D₁).symm.toLinearMap)
      (φ₂ ∘ₗ (cubeEquiv D₂).symm.toLinearMap) ∘ₗ
        (cubeEquiv (D₁.connectSum a D₂ b)).toLinearMap)
    (N := sMin D₁ o₁ + sMin D₂ o₂ + 2) ?_ ?_ hy₀ ?_
  · omega
  · intro g
    show hS.splitFunctional _ _ (cubeEquiv _ (leeDifferential _ g)) = 0
    rw [cubeEquiv_leeDifferential hJ hlJ, ← leeMatrix_sumCircleOf]
    exact hS.splitFunctional_vecMul_leeMatrix h1d h2d _
  · intro f hf
    show hS.splitFunctional _ _ (cubeEquiv _ f) = 0
    refine hS.splitFunctional_eq_zero h1F h2F (fun w hw => ?_)
    have h3 : sMin D₁ o₁ + sMin D₂ o₂ + 2 ≤ CubeDegree.qDegree w +
        crossingShift (D₁.connectSum a D₂ b) (o₁.connectSum o₂ hab) :=
      (mem_qFiltration_iff_cubeEquiv _ _ f).1 hf w hw
    rw [crossingShift_connectSum] at h3
    omega
  · intro h0
    have hc := hS.splitFunctional_canonicalCycle (φ₁ ∘ₗ (cubeEquiv D₁).symm.toLinearMap)
      (φ₂ ∘ₗ (cubeEquiv D₂).symm.toLinearMap) (EnhancedState.equivSigma _ y₀)
    exact mul_ne_zero (mul_ne_zero two_ne_zero (sg_ne_zero _)) (mul_ne_zero hφ₁x hφ₂x)
      (hc.symm.trans h0)

/-- **Rasmussen's invariant of a connected sum of diagrams.**  Let `D₁` and `D₂` be oriented
planar diagrams of knots, and `a`, `b` darts of `D₁`, `D₂` with the same direction such that the
connected sum `D₁.connectSum a D₂ b` is a planar diagram of a knot.  Then the invariant `s` of
the sum, with the direction of the two summands, is the sum of the invariants of `D₁` and
`D₂`. -/
theorem rasmussenS_connectSum (h₁ : D₁.IsPlanar) (h₂ : D₂.IsPlanar)
    (hJ : (D₁.connectSum a D₂ b).IsPlanar) (hc₁ : D₁.numComponentsB = 1)
    (hc₂ : D₂.numComponentsB = 1) (hcJ : (D₁.connectSum a D₂ b).numComponentsB = 1) :
    rasmussenS (D₁.connectSum a D₂ b) (o₁.connectSum o₂ hab) =
      rasmussenS D₁ o₁ + rasmussenS D₂ o₂ := by
  have hge := le_sMax_connectSum o₁ o₂ hab h₁ h₂ hJ hc₁ hc₂ hcJ
  have hle := sMin_connectSum_le o₁ o₂ hab h₁ h₂ hJ hc₁ hc₂ hcJ
  obtain ⟨-, e₁, -⟩ := rasmussen_of_isPlanar o₁ h₁ hc₁
  obtain ⟨-, e₂, -⟩ := rasmussen_of_isPlanar o₂ h₂ hc₂
  obtain ⟨-, eJ, -⟩ := rasmussen_of_isPlanar (o₁.connectSum o₂ hab) hJ hcJ
  unfold rasmussenS
  omega

end KhovanovB
