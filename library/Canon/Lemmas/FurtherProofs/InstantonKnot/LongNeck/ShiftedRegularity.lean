/-
Equations on four-manifolds whose ends begin at other times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndMajorants
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ShiftedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedBundle

/-!
# Regular equations and the times of the ends

A regular equation on a four-manifold with cylindrical ends stays regular if the ends begin at other
times, each at its own.  For this the averages in the estimates of the perturbation are taken over
the slices of single ends.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.exists_isLocalOver_endwise`: the perturbation is local
  over the new time.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.of_isShift`: the equation is
  regular.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace lateTime_of_ge lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W W₁ : F.Ends N ε} {P : Perturbation F} [BoundarylessManifold I M] [SigmaCompactSpace M]
  [T2Space M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- Far out on an end the new time is the old one up to a constant. -/
private theorem exists_forall_time_eq (h : W.IsShift W₁) : ∃ (c : κ → ℝ) (R : ℝ), 3 ≤ R ∧
    ∀ k, ∀ y ∈ (W.endAt k).map.target, R < W.time y → W₁.time y = W.time y - c k := by
  obtain ⟨c, R, h⟩ := id h
  obtain ⟨b, hb⟩ := (finite_range c).bddAbove
  refine ⟨c, max 3 (max R 0 + b), le_max_left _ _, fun k y hy ht => ?_⟩
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (W.endAt k).map.source, (W.endAt k).map p = y :=
    ⟨_, (W.endAt k).map.map_target hy, (W.endAt k).map.right_inv hy⟩
  have h0 := W.time_map k (((W.endAt k).mem_source_map p).1 hp)
  have h1 : c k ≤ b := hb (mem_range_self k)
  have h2 : ε k * (p.1 - ε k * c k) = ε k * p.1 - c k := by
    rw [mul_sub, ← mul_assoc, W.sign_mul_self, one_mul]
  have h3 : max R 0 < ε k * (p.1 - ε k * c k) := by
    rw [h2]
    rw [h0] at ht
    linarith [(le_max_right _ _).trans_lt ht]
  have h4 := h k (p.1 - ε k * c k, p.2) ((le_max_left _ _).trans_lt h3)
  rw [sub_add_cancel] at h4
  rw [h0, ← h2, ← W₁.time_map k (p := (p.1 - ε k * c k, p.2)) ((le_max_right _ _).trans_lt h3), h4]

/-- **With averages over single slices** the perturbation is local also over the time of ends which
begin elsewhere. -/
theorem Perturbation.exists_isLocalOver_endwise (h : P.IsLocalOver fun x => max 0 (W.time x))
    (h' : P.DependsOnSlices W) (hW : W.IsShift W₁) :
    ∃ R, (endwise h h').IsLocalOver fun x => max R (W₁.time x) := by
  obtain ⟨c, R₀, h3, hc⟩ := exists_forall_time_eq hW
  obtain ⟨R, hR⟩ := (W.isEndSystem.isCompact_le R₀).bddAbove_image
    W₁.isEndSystem.contMDiff.continuous.continuousOn
  have hR₀ {y : M} (hy : W.time y ≤ R₀) : max R (W₁.time y) = R :=
    max_eq_left (hR (mem_image_of_mem _ hy))
  refine ⟨R, fun u v x huv => ?_⟩
  rcases le_or_gt (W.time x) R₀ with hx | hx
  · refine isLocalOver_endwise_time h h' u v x fun y hy => huv y ?_
    have hy' : max 0 (W.time y) = max 0 (W.time x) := hy
    exact (hR₀ ((le_max_right 0 _).trans (hy'.trans_le (max_le (by linarith) hx)))).trans
      (hR₀ hx).symm
  · obtain ⟨k, hxk⟩ : ∃ k, x ∈ (W.endAt k).map.target := by
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (show 0 < W.time x by linarith)
      exact ⟨k, (W.endAt k).map.map_source hp⟩
    obtain ⟨s, hs⟩ := W.isEndSystem.exists_isEndTime fun _ : Unit => k
    refine isLocalOver_endwise h h' (f := fun _ : Unit => k) hs u v _ fun y hy => huv y ?_
    have hsx := hs.eq_of_mem (k := ()) hxk
    rw [lateTime_of_ge (by linarith)] at hsx
    have hyx : s y = s x := by
      have hy' : max 0 (s y) = max 0 (s x) := hy
      rcases max_cases 0 (s y) with h1 | h1 <;> rcases max_cases 0 (s x) with h2 | h2 <;> linarith
    have hyk : y ∈ (W.endAt k).map.target := by
      by_contra h1
      have h2 := hs.eq_neg_one y (by simpa using h1)
      linarith
    have hsy := hs.eq_of_mem (k := ()) hyk
    have h1 : 2 < W.time y - 1 := lateTime_pos_iff.1 (by linarith)
    rw [lateTime_of_ge h1.le] at hsy
    have ht : W.time y = W.time x := by linarith
    exact congrArg (max R) ((hc k y hyk (by linarith)).trans
      ((congrArg (· - c k) ht).trans (hc k _ hxk hx).symm))

namespace QuaternionBundle.Ends

variable [J.Boundaryless] {d : ℤ}

/-- **Regular equations** are regular also if the ends begin at other times. -/
theorem IsRegularUpTo.of_isShift (hP : W.IsRegularUpTo P d)
    (h : (P.family Unit).IsCylindricalAfter W 0) (hW : W.IsShift W₁) :
    W₁.IsRegularUpTo (P.endwise h.isLocalOver h.dependsOnSlices_fixedTerm) d where
  isMorse := hP.isMorse
  isCylindrical :=
    { posDef := fun _ _ => Matrix.PosDef.one
      isAdapted := by
        obtain ⟨c, R, hR⟩ := hW
        obtain ⟨b, hb⟩ := (finite_range fun k => -c k).bddAbove
        refine ⟨max R b, fun k A hA t y ht => ?_⟩
        have ht : max R b < ε k * t := ht
        have h1 (y) : (W₁.endAt k).map (t, y) = (W.endAt k).map (t + ε k * c k, y) :=
          hR k (t, y) ((le_max_left _ _).trans_lt ht)
        have h2 : P.toFun A ((W.endAt k).map (t + ε k * c k, y)) =
            liftForm ((N k).term.toFun ((W.toEnd k).slice A (t + ε k * c k)) y) := by
          refine h.isSliceTermAfter k A hA _ y ?_
          show 0 < ε k * (t + ε k * c k)
          rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
          linarith [(le_max_right _ _).trans_lt ht, hb (mem_range_self k)]
        refine (congrArg (P.toFun A) (h1 y)).trans (h2.trans ?_)
        exact congrArg (fun B => liftForm ((N k).term.toFun B y)) (funext fun y =>
          congrArg (fun x => WithLp.toLp 2 fun i : Fin 3 => A x i.succ) (h1 y).symm)
      exists_isLocalOver :=
        (Perturbation.exists_isLocalOver_endwise h.isLocalOver h.dependsOnSlices_fixedTerm hW).imp
          fun _ h => ⟨h, Empty.rec⟩ }
  isRegularTo x := (hP.isRegularTo x).mono fun z hz => (hW.withLimits_eq x).subset hz
  isRegularTo_perturbation := hP.isRegularTo_perturbation

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
