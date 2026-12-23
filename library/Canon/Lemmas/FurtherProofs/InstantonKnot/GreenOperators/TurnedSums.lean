/-
Turned direct sums of operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SumPaths

/-!
# Turned pairs of paths

The values of two operators over a line may be turned side by side by constant turns.  Then the
isomorphisms of the unknowns and of the values act part by part.

## Main results

* `FurtherProofs.InstantonKnot.IsTurn.sum_const`: constant turns of pairs.
* `FurtherProofs.InstantonKnot.IsTurn.pairIso_unknowns`: **the isomorphism of the unknowns.**
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory WithLp
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'}

theorem lpProd_compLpL_termSum (β : H →L[ℝ] H) (β' : H' →L[ℝ] H')
    (f : SquarePaths (WithLp 2 (H × H'))) :
    lpProd H H' volume ((termSum β β').compLpL 2 volume f) =
      (β.compLpL 2 volume (lpProd H H' volume f).1,
        β'.compLpL 2 volume (lpProd H H' volume f).2) := by
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [(fstL 2 ℝ H H').coeFn_compLpL (p := 2) ((termSum β β').compLpL 2 volume f),
      (termSum β β').coeFn_compLpL (p := 2) f, (fstL 2 ℝ H H').coeFn_compLpL (p := 2) f,
      β.coeFn_compLpL (p := 2) ((fstL 2 ℝ H H').compLpL 2 volume f)] with t h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ h4.symm)
    rw [h2, h3]
    rfl
  · filter_upwards [(sndL 2 ℝ H H').coeFn_compLpL (p := 2) ((termSum β β').compLpL 2 volume f),
      (termSum β β').coeFn_compLpL (p := 2) f, (sndL 2 ℝ H H').coeFn_compLpL (p := 2) f,
      β'.coeFn_compLpL (p := 2) ((sndL 2 ℝ H H').compLpL 2 volume f)] with t h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ h4.symm)
    rw [h2, h3]
    rfl

/-- Direct sums of turned limits. -/
theorem termSum_comp_termSum {g c β p : H →L[ℝ] H} {g' c' β' p' : H' →L[ℝ] H'}
    (h : g ∘L β = c + p ∘L g) (h' : g' ∘L β' = c' + p' ∘L g') :
    termSum g g' ∘L termSum β β' = termSum c c' + termSum p p' ∘L termSum g g' :=
  ContinuousLinearMap.ext fun x => ofLp_injective 2 <|
    Prod.ext (DFunLike.congr_fun h x.fst) (DFunLike.congr_fun h' x.snd)

theorem turnedUnknowns_const (u : (H →L[ℝ] H)ˣ) (c : H →L[ℝ] H) (f : SquarePaths H) :
    turnedUnknowns R (constTurn u) (.const ℝ c) f =
      u.1.compLpL 2 volume f + c.compLpL 2 volume (R f) :=
  congrArg₂ (· + ·) (fibreMul_const _ _) (fibreMul_const _ _)

/-- The unknowns of pairs are turned part by part. -/
private theorem lpProd_turnedUnknowns (u : (H →L[ℝ] H)ˣ) (u' : (H' →L[ℝ] H')ˣ) (c : H →L[ℝ] H)
    (c' : H' →L[ℝ] H') (f : SquarePaths (WithLp 2 (H × H'))) : lpProd H H' volume
      (turnedUnknowns (greenSum R R') (constTurn (unitSum u u')) (.const ℝ (termSum c c')) f) =
        (turnedUnknowns R (constTurn u) (.const ℝ c) (lpProd H H' volume f).1,
          turnedUnknowns R' (constTurn u') (.const ℝ c') (lpProd H H' volume f).2) := by
  have h1 := lpProd_compLpL_termSum c c' (greenSum R R' f)
  rw [lpProd_greenSum] at h1
  rw [turnedUnknowns_const, turnedUnknowns_const, turnedUnknowns_const]
  exact (map_add (lpProd H H' volume) _ _).trans
    (congrArg₂ (· + ·) (lpProd_compLpL_termSum u.1 u'.1 f) h1)

/-- Constant turns of pairs. -/
theorem IsTurn.sum_const {u : (H →L[ℝ] H)ˣ} {u' : (H' →L[ℝ] H')ˣ} {c : H →L[ℝ] H} {c' : H' →L[ℝ] H'}
    (h : IsTurn R (constTurn u) (.const ℝ c)) (h' : IsTurn R' (constTurn u') (.const ℝ c')) :
    IsTurn (greenSum R R') (constTurn (unitSum u u')) (.const ℝ (termSum c c')) :=
  h.sum h'

/-- **The isomorphism of the unknowns** of pairs. -/
theorem IsTurn.pairIso_unknowns {u : (H →L[ℝ] H)ˣ} {u' : (H' →L[ℝ] H')ˣ} {c : H →L[ℝ] H}
    {c' : H' →L[ℝ] H'} (h : IsTurn R (constTurn u) (.const ℝ c))
    (h' : IsTurn R' (constTurn u') (.const ℝ c')) :
    pairIso h.unknowns h'.unknowns = (h.sum_const h').unknowns :=
  ContinuousLinearEquiv.ext (funext fun f => (lpProd H H' volume).symm_apply_eq.2
    (lpProd_turnedUnknowns u u' c c' f).symm)

theorem pairIso_turnValues (u : (H →L[ℝ] H)ˣ) (u' : (H' →L[ℝ] H')ˣ) :
    pairIso (turnValues (constTurn u)) (turnValues (constTurn u')) =
      turnValues (constTurn (unitSum u u')) :=
  ContinuousLinearEquiv.ext (funext fun f => (lpProd H H' volume).symm_apply_eq.2
    ((Prod.ext (fibreMul_const _ _) (fibreMul_const _ _)).trans
      ((lpProd_compLpL_termSum u.1 u'.1 f).symm.trans
        (congrArg (lpProd H H' volume) (fibreMul_const _ _).symm))))

private theorem turnedUnknowns_one (f : SquarePaths H) :
    turnedUnknowns R (constTurn 1) (.const ℝ 0) f = f := by
  have h1 : (0 : H →L[ℝ] H).compLpL 2 (volume : Measure ℝ) = 0 := by
    simpa using ContinuousLinearMap.add_compLpL (p := 2) (μ := (volume : Measure ℝ))
      (0 : H →L[ℝ] H) 0
  rw [turnedUnknowns_const, h1, zero_apply, add_zero]
  exact Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL f)

/-- The identity is a turn. -/
theorem isTurn_one (R : PathOperator H) :
    IsTurn R (constTurn (1 : (H →L[ℝ] H)ˣ)) (.const ℝ 0) := by
  have h1 : CommutesUpTo R (constTurn (1 : (H →L[ℝ] H)ˣ)).1 (.const ℝ 0) := fun f =>
    (congrArg R (turnedUnknowns_one (R := R) f)).trans (fibreMul_one (R f)).symm
  have h2 : ContinuousLinearMap.id ℝ H ∘L ContinuousLinearMap.id ℝ H = ContinuousLinearMap.id ℝ H :=
    ContinuousLinearMap.id_comp _
  have h3 : ContinuousLinearMap.id ℝ H ∘L (0 : H →L[ℝ] H) +
      (0 : H →L[ℝ] H) ∘L ContinuousLinearMap.id ℝ H = 0 := by simp
  refine ⟨fun f => (h1 f).symm, (constTurn (1 : (H →L[ℝ] H)ˣ)).1, .const ℝ 0, fun _ => h2,
    fun _ => h2, ?_⟩
  exact ⟨fun _ => h3, fun f => (h1 f).symm⟩

theorem unknowns_one (R : PathOperator H) : (isTurn_one R).unknowns = .refl ℝ (SquarePaths H) :=
  ContinuousLinearEquiv.ext (funext turnedUnknowns_one)

theorem turnValues_one : turnValues (constTurn (1 : (H →L[ℝ] H)ˣ)) = .refl ℝ (SquarePaths H) :=
  ContinuousLinearEquiv.ext (funext fibreMul_one)

end FurtherProofs.InstantonKnot
