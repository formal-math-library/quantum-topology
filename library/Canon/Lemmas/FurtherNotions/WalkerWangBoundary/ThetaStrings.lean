/-
A curve over two edges of the theta graph.
-/
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesExamples
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.Circle
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.SignStrings

/-!
# A curve over two edges of the theta graph

The thickened theta graph without any two-cell, and on its surface a closed curve over the edges `0`
and `1`, in the top or in the bottom sheet. At the vertex `0` it crosses the edge `2`, over it or
under it.

## Main definitions

* `FurtherNotions.WalkerWang.bareTheta`: the theta graph without curves.
* `FurtherNotions.WalkerWang.thetaCurve`: the curve.
-/

open CombinatorialMapB CombinatorialMapB.ThetaSphere FusionTheory LatticeConjectures
  LatticeConjectures.SignModel

set_option synthInstance.maxSize 2000

namespace FurtherNotions.WalkerWang

/-- No curve at all on the theta graph. -/
def bareTheta : PlaquetteCurves thetaSphere Empty where
  trivalent := by decide
  mid _ _ := 0
  corner _ := 0
  chord := Equiv.refl _
  start := Empty.elim
  chord_chord _ := rfl
  chord_ne x := by obtain ⟨d, c, top, i⟩ := x; cases c <;> exact i.elim0
  chord_vert _ := rfl
  chord_sheet _ := rfl
  noncrossing x := by obtain ⟨d, c, top, i⟩ := x; cases c <;> exact i.elim0
  start_mid p := p.elim
  cover x := by obtain ⟨d, c, top, i⟩ := x; cases c <;> exact i.elim0

instance (d : Fin 6) (c top : Bool) :
    IsEmpty (Fin (thetaSphere.sidePoints bareTheta.mid bareTheta.corner d c top)) := by
  cases c <;> exact Fin.isEmpty

instance : IsEmpty (thetaSphere.SidePoint bareTheta.mid bareTheta.corner) :=
  ⟨fun x => isEmptyElim x.2.2.2⟩

/-- One point on the middle of each of the edges `0` and `1` in the sheet `top`. -/
abbrev thetaMid (top : Bool) (e : Fin 3) (t : Bool) : ℕ := if e ≠ 2 ∧ t = top then 1 else 0

/-- The point on the middle of the edge of a dart. -/
abbrev thetaPoint (top : Bool) (d : Fin 6)
    (h : 0 < thetaSphere.sidePoints (thetaMid top) (fun _ => 0) d false top) :
    thetaSphere.SidePoint (thetaMid top) (fun _ => 0) :=
  ⟨d, false, top, ⟨0, h⟩⟩

/-- The closed curve over the edges `0` and `1`. It enters the vertex `0` along the edge `1`. -/
def thetaCurve (top : Bool) : PlaquetteCurves thetaSphere (Option Empty) where
  trivalent := by decide
  mid := thetaMid top
  corner := fun _ => 0
  chord := (Equiv.swap (thetaPoint top 0 (by revert top; decide))
      (thetaPoint top 1 (by revert top; decide))).trans
    (Equiv.swap (thetaPoint top 3 (by revert top; decide))
      (thetaPoint top 4 (by revert top; decide)))
  start _ := thetaPoint top 1 (by revert top; decide)
  chord_chord := by revert top; decide +kernel
  chord_ne := by revert top; decide +kernel
  chord_vert := by revert top; decide +kernel
  chord_sheet := by revert top; decide +kernel
  noncrossing := by revert top; decide +kernel
  start_mid := by revert top; decide
  cover := cover_of_periodic _ _ 2 (by decide) (by revert top; decide +kernel)
    (by revert top; decide +kernel)

/-- The two points at which the curve enters a hexagon. -/
theorem loop_thetaCurve (top : Bool) : (thetaCurve top).loop none =
    [(thetaCurve top).start none, (thetaCurve top).next ((thetaCurve top).start none)] :=
  (thetaCurve top).loop_eq_iterate none 2 (by decide) (by revert top; decide +kernel)
    (by revert top; decide +kernel)

/-- The curve runs along each edge at most once. -/
theorem once_thetaCurve (top : Bool) {x y : thetaSphere.SidePoint (thetaCurve top).mid
      (thetaCurve top).corner} (hx : x ∈ (thetaCurve top).loop none)
    (hy : y ∈ (thetaCurve top).loop none) (h : thetaSphere.edge x.1 = thetaSphere.edge y.1) :
    x = y := by
  simp only [loop_thetaCurve, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [rfl, absurd h (by cases top <;> decide), absurd h (by cases top <;> decide), rfl]

/-- The points of the curve up to its second one, or all of them. -/
theorem takeWhile_thetaCurve (top closed : Bool) : ((thetaCurve top).start none ::
      ((thetaCurve top).loop none).tail.takeWhile fun x => x ≠ bif closed then
        (thetaCurve top).start none else (thetaCurve top).next ((thetaCurve top).start none)) =
    bif closed then (thetaCurve top).loop none else [(thetaCurve top).start none] := by
  rw [loop_thetaCurve]
  revert top closed
  decide

/-- Distances of the gaps of `bareTheta` from one of them. -/
abbrev bareThetaRank : Fin 6 → List (List ℕ) :=
  ![[[0], [3], [1], [2]], [[2], [3], [3], [4]], [[2], [3], [1], [2]], [[1], [4], [2], [3]],
    [[3], [4], [2], [3]], [[3], [4], [4], [5]]]

/-- Distances of the gaps of `thetaCurve` from one of them. -/
abbrev thetaCurveRank : Bool → Fin 6 → List (List ℕ)
  | true => ![[[0], [3, 3], [1], [2]], [[2], [3, 4], [3], [4]], [[2], [3], [1], [2]],
    [[1], [4, 4], [2], [3]], [[3], [5, 4], [2], [3]], [[3], [4], [4], [5]]]
  | false => ![[[0, 6], [3], [5], [4]], [[6, 1], [4], [2], [3]], [[2], [3], [1], [2]],
    [[7, 1], [4], [2], [3]], [[2, 7], [5], [6], [5]], [[3], [4], [3], [4]]]

/-- The surface of the thickened theta graph has one piece. -/
theorem natCard_pieces_bareTheta : Nat.card (Quot bareTheta.AreAdjacent) = 1 :=
  natCard_pieces_eq_one bareTheta ⟨0, false, false, 0⟩
    (fun g => rankOf bareThetaRank g.1 g.2.1 g.2.2.1 g.2.2.2) (by decide +kernel)

/-- The curve does not separate the surface. -/
theorem natCard_pieces_thetaCurve (top : Bool) : Nat.card (Quot (thetaCurve top).AreAdjacent) = 1 :=
  natCard_pieces_eq_one (thetaCurve top) ⟨0, false, false, 0⟩
    (fun g => rankOf (thetaCurveRank top) g.1 g.2.1 g.2.2.1 g.2.2.2)
    (by revert top; decide +kernel)

/-- The edge `1` leaves the vertex `0` and the edges `0` and `2` enter it. -/
abbrev thetaAlong : {dir : Fin 3 → Fin 6 // thetaSphere.IsBranching dir} :=
  ⟨![3, 1, 5], by decide⟩

/-- At the vertex `0` the end of a string along the curve crosses the edge `2`. -/
theorem chordSteps_thetaCurve (top : Bool) :
    (thetaCurve top).chordSteps thetaAlong ((thetaCurve top).start none)
        ((thetaCurve top).chord ((thetaCurve top).start none)) =
      [Sum.inl (Sum.inl 1), Sum.inl (Sum.inr (2, top, true)), Sum.inl (Sum.inl 2)] := by
  revert top
  decide

/-- **The phase of a semion string at the vertex `0`**: it crosses the edge `2` over it (`top`) or
under it. -/
theorem stateSum_thetaCurve (top : Bool) (k₀ k₁ : ℤˣ) {W : Finset (Fin 2)} (hW : W = {0})
    {Q : Prop} [Decidable Q] (hQ : ¬ Q) :
    stateSum thetaAlong true W ![k₀, k₁, k₀ * k₁] ![-k₀, -k₁, k₀ * k₁] Q
        (([Sum.inl 1, Sum.inr (2, top, true), Sum.inl 2].map
          (stringStep thetaAlong true (-1) W)).reverse.prod) =
      if k₀ * k₁ = 1 then 1 else bif top then Complex.I else -Complex.I := by
  subst hW
  refine (stateSum_eq thetaAlong true (-1) (by decide) (fun d hd => ?_) hQ (rt := ![1, 4])
    (by decide) ?_ ?_ (-1, -k₁) (n := if k₀ * k₁ = 1 then 0 else bif top then 1 else 3)
    ?_ ?_ ?_).trans ?_
  · simp only [List.mem_cons, Sum.inl.injEq, reduceCtorEq, List.not_mem_nil, false_or,
      or_false] at hd
    rcases hd with rfl | rfl <;> decide
  · revert k₀ k₁
    decide
  · revert k₀ k₁
    decide
  · revert top k₀ k₁
    decide +kernel
  · revert top k₀ k₁
    decide +kernel
  · revert top k₀ k₁
    decide +kernel
  · have h3 : iPow 3 = -Complex.I := by
      rw [show (3 : ZMod 4) = 1 + 2 from rfl, iPow_add, iPow_values.2.1, iPow_values.2.2,
        mul_neg_one]
    split_ifs
    · exact iPow_values.1
    · cases top
      exacts [h3, iPow_values.2.1]

end FurtherNotions.WalkerWang
