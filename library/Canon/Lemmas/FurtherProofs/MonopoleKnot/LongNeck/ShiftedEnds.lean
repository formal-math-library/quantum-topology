/-
Ends of four-manifolds with spin-c structures which begin at other times.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Ends

/-!
# Ends which begin at other times

The fields with given limits at the ends of a four-manifold stay the same if the ends begin earlier
or later, and the same families have regular ends.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsShift W W'`: the ends `W'` are the ends `W` which
  begin at other times.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsShift.near_eq`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsShift.withLimits_eq`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsShift.isAsymptotic`: the fields with given
  limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsShift.isCylindrical`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsShift.hasRegularEnds`: families with cylindrical
  and with regular ends.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {W W' : S.Ends N ε}

section Slices

variable {k : κ} {t t' : ℝ} (h : ∀ y, W'.map k (t, y) = W.map k (t', y)) (v : M → PairSpace)
include h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- A field on equal slices. -/
theorem time_slice_eq_of_map : (W'.toEnd k).time v t = (W.toEnd k).time v t' ∧
    (W'.toEnd k).slice v t = (W.toEnd k).slice v t' :=
  (W'.toEnd k).time_slice_eq (c := fun _ => (W.toEnd k).time v t')
    (z := fun _ => (W.toEnd k).slice v t') fun y =>
      (congrArg v (h y)).trans ((W.toEnd k).toPath_time_slice v (t', y)).symm

/-- The perturbation on equal slices. -/
theorem term_one_eq_of_map (ht : 0 < ε k * t) (ht' : 0 < ε k * t') (y : (N k).Slice) :
    (W'.toEnd k).term 1 v (W'.map k (t, y)) = (W.toEnd k).term 1 v (W.map k (t', y)) := by
  refine ((W'.toEnd k).term_one_map v ht y).trans (Eq.trans ?_
    ((W.toEnd k).term_one_map v ht' y).symm)
  exact congrArg (fun x => (N k).pathEquiv (0, fun _ => (N k).perturbation x) (0, y))
    (time_slice_eq_of_map h v).2

end Slices

/-- The ends `W'` are the ends `W` which begin at other times. -/
def IsShift (W W' : S.Ends N ε) : Prop :=
  ∃ (c : κ → ℝ) (R : ℝ), ∀ k p, R < ε k * p.1 → W'.map k p = W.map k (p.1 + ε k * c k, p.2)

namespace IsShift

variable [Finite κ] (h : W.IsShift W')
include h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
theorem symm : W'.IsShift W := by
  obtain ⟨c, R, h⟩ := h
  obtain ⟨C, hC⟩ := (finite_range c).bddAbove
  refine ⟨fun k => -c k, R + C, fun k p hp => ?_⟩
  have h1 := hC (mem_range_self k)
  have h2 := h k (p.1 + ε k * -c k, p.2) (by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
    linarith)
  rw [h2, mul_neg, neg_add_cancel_right]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The late slices of the ends `W'` are late slices of the ends `W`. -/
private theorem exists_map_eq (R : ℝ) : ∃ R', ∀ k t, R' < ε k * t → ∃ t', R < ε k * t' ∧
    ∀ y, W'.map k (t, y) = W.map k (t', y) := by
  obtain ⟨c, R₀, h⟩ := h
  obtain ⟨C, hC⟩ := (finite_range fun k => -c k).bddAbove
  refine ⟨max R₀ (R + C), fun k t ht => ⟨t + ε k * c k, ?_, fun y => h k (t, y)
    ((le_max_left _ _).trans_lt ht)⟩⟩
  rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  have h1 := hC (mem_range_self k)
  have h2 := (le_max_right _ _).trans_lt ht
  linarith

private theorem near_subset (B : ∀ k, (N k).Monopole) : W.near B ⊆ W'.near B := by
  rintro v ⟨v₀, R, hv₀, hv, h1⟩
  obtain ⟨R', hR'⟩ := h.exists_map_eq R
  refine ⟨v₀, R', hv₀, hv, fun k t ht => ?_⟩
  obtain ⟨t', ht', h2⟩ := hR' k t ht
  rw [(time_slice_eq_of_map h2 v₀).1, (time_slice_eq_of_map h2 v₀).2]
  exact h1 k t' ht'

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Fields which are constant far out. -/
private theorem exists_isConstantAfter (R : ℝ) : ∃ R', ∀ k (v : M → PairSpace)
    (a : (N k).CriticalClass), (W.toEnd k).IsConstantAfter v a R →
      (W'.toEnd k).IsConstantAfter v a R' := by
  obtain ⟨R', hR'⟩ := h.exists_map_eq R
  refine ⟨R', fun k v a ⟨x, hx, h1⟩ => ⟨x, hx, fun t ht => ?_⟩⟩
  obtain ⟨t', ht', h2⟩ := hR' k t ht
  obtain ⟨h3, h4⟩ := time_slice_eq_of_map h2 v
  exact ⟨h3.trans (h1 t' ht').1, h4.trans (h1 t' ht').2⟩

private theorem withLimits_subset (x : ∀ k, (N k).CriticalClass) :
    withLimits W.toEnd x ⊆ withLimits W'.toEnd x := fun _ ⟨v₀, w, R, h1, h2, h3, h4⟩ =>
  let ⟨R', hR'⟩ := h.exists_isConstantAfter R
  ⟨v₀, w, R', h1, h2, h3, fun k => hR' k v₀ (x k) (h4 k)⟩

/-- **The fields near given ones** do not change. -/
theorem near_eq (B : ∀ k, (N k).Monopole) : W'.near B = W.near B :=
  (h.symm.near_subset B).antisymm (h.near_subset B)

/-- **The fields with given limits** do not change. -/
theorem withLimits_eq (x : ∀ k, (N k).CriticalClass) :
    withLimits W'.toEnd x = withLimits W.toEnd x :=
  (h.symm.withLimits_subset x).antisymm (h.withLimits_subset x)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [Finite κ] in
/-- **The limits of a field** do not change. -/
theorem isAsymptotic {v : M → PairSpace} {x : ∀ k, MonopoleFloer.Field (N k).Slice}
    (hv : IsAsymptotic W.toEnd v x) : IsAsymptotic W'.toEnd v x :=
  let ⟨_, _, h⟩ := h
  ⟨hv.1, fun k => End.hasLimit_iff.1 ((End.hasLimit_iff.2 (hv.2 k)).shift (W.sign_mul_self k)
    fun t ht => time_slice_eq_of_map (fun y => h k (t, y) ht) v)⟩

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ}

/-- The orientations, if the ends begin at other times. -/
def signs (o : ∀ x, P.Signs (withLimits W.toEnd x)) (x : ∀ k, (N k).CriticalClass) :
    P.Signs (withLimits W'.toEnd x) :=
  Problem.Signs.mono (o x) fun _ hz => ⟨hz.1, (h.withLimits_eq x).subset hz.2⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **Cylindrical families** are cylindrical if the ends begin at other times. -/
theorem isCylindrical (hP : P.IsCylindrical W) : P.IsCylindrical W' where
  posDef := hP.posDef
  hasEnds := by
    refine ⟨?_, fun {v x R} hv => ?_⟩
    · obtain ⟨R, hR⟩ := hP.hasEnds.isAdapted
      obtain ⟨R', hR'⟩ := h.exists_map_eq (max R 0)
      refine ⟨max R' 0, fun k l v t y ht => ?_⟩
      obtain ⟨h1, h2⟩ := max_lt_iff.1 (show max R' 0 < ε k * t from ht)
      obtain ⟨t', ht', h3⟩ := hR' k t h1
      obtain ⟨h4, h5⟩ := max_lt_iff.1 ht'
      exact (congrArg (P.term l v) (h3 y)).trans ((hR k l v t' y h4).trans
        (term_one_eq_of_map h3 v h2 h5 y).symm)
    · obtain ⟨R', hR'⟩ := h.symm.exists_isConstantAfter R
      exact hP.hasEnds.isConstantFarOut (a := x) fun k => hR' k v (x k) (hv k)
  isPerturbation_or_disjoint := hP.isPerturbation_or_disjoint

/-- **Families with regular ends** have them if the ends begin at other times. -/
theorem hasRegularEnds {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {C : Λ → (M → PairSpace) → Φ} (hP : P.HasRegularEnds W C) : P.HasRegularEnds W' C where
  toIsCylindrical := h.isCylindrical hP.toIsCylindrical
  isRegular := hP.isRegular
  keepsAllowed l v x hv hx := hP.keepsAllowed l v x hv (h.symm.isAsymptotic hx)
  exists_lt_time t U hU hU' := by
    obtain ⟨R, hR⟩ := h.symm.exists_map_eq (max t 0)
    obtain ⟨x, hx, h1⟩ := hP.exists_lt_time (max R 0) U hU hU'
    obtain ⟨h2, h3⟩ := max_lt_iff.1 h1
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq h3
    refine ⟨_, hx, ?_⟩
    obtain ⟨t', ht', h4⟩ := hR k p.1 (h2.trans_eq (W.isEndSystem.apply_map k p hp))
    obtain ⟨h5, h6⟩ := max_lt_iff.1 ht'
    exact h5.trans_eq ((W'.isEndSystem.apply_map k (t', p.2)
      ((W'.mem_source_map k _).2 h6)).symm.trans (congrArg W'.time (h4 p.2).symm))
  isCondition := hP.isCondition

end IsShift

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
