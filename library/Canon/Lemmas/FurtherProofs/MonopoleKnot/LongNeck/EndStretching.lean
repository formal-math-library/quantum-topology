/-
The Seiberg-Witten equations on an end of a four-manifold which is cut later and later.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ConditionMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.ReorderedEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceCondition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.LateEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SplitLimits

/-!
# Ends as stretched necks

A far part of an end of a four-manifold is a long neck between the manifold and the cylinder over
the end.  If the end is cut later and later, the equations on the manifold are those on longer and
longer necks, and a clock of the end is a condition on the cylinder.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.isStretching_endNeck`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (lateTime lateTime_lt_iff lateTime_nonpos)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} (k : κ)

/-- The time on the end `k` is constant on the slices of the ends. -/
private theorem lateTimeOn_eq (j : κ) {t : ℝ} (ht : 0 < ε j * t) (y y' : (N j).Slice) :
    lateTimeOn W.time (fun k => (W.toEnd k).toMetricEnd) {k} (W.map j (t, y)) =
      lateTimeOn W.time (fun k => (W.toEnd k).toMetricEnd) {k} (W.map j (t, y')) := by
  have h1 (y : (N j).Slice) : (t, y) ∈ (W.map j).source := (W.mem_source_map j (t, y)).2 ht
  by_cases hj : j = k
  · subst hj
    exact (W.isEndSystem.lateTimeOn_map (mem_singleton j) (h1 y)).trans
      (W.isEndSystem.lateTimeOn_map (mem_singleton j) (h1 y')).symm
  · have h2 (y : (N j).Slice) : W.map j (t, y) ∉
        ⋃ i ∈ ({k} : Set κ), (W.toEnd i).toMetricEnd.map.target := by
      rw [biUnion_singleton]
      exact (W.isEndSystem.disjoint hj).notMem_of_mem_left ((W.map j).map_source (h1 y))
    rw [lateTimeOn, lateTimeOn, indicator_of_notMem (h2 y), indicator_of_notMem (h2 y')]

/-- The time on the end `k` is not positive off the ends. -/
private theorem lateTimeOn_nonpos {x : M} (hx : W.time x ≤ 0) :
    lateTimeOn W.time (fun k => (W.toEnd k).toMetricEnd) {k} x ≤ 0 := by
  by_contra! h
  obtain ⟨j, -, p, hp, rfl⟩ := W.isEndSystem.lateTimeOn_pos_iff.1 h
  have h1 : 0 < ε j * p.1 := three_pos.trans hp
  exact hx.not_gt (h1.trans_eq (W.isEndSystem.apply_map j p ((W.mem_source_map j p).2 h1)).symm)

variable (W) in
include W in
/-- The right half of the neck is on the end. -/
private theorem pos_of_lateTime_lt {r : ℝ} (hr : 0 < r) {p : ℝ × (N k).Slice}
    (hp : lateTime (2 + -ε k * p.1) < 2 * r) : 0 < ε k * (p.1 + ε k * (2 * r + 3)) := by
  rw [lateTime_lt_iff (by positivity)] at hp
  rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  linarith

section Halves

variable {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {P : S.Family Λ}
  (hP : P.IsCylindricalAfter W 0) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) {r R₀ : ℝ} (hr : 0 < r)
include hP

/-- **The manifold as a half of the neck** at the end `k`. -/
private theorem isHalf_left (hR₀ : 0 < R₀) : (P.comp hf).IsHalf P (W.endNeck k hr).left
    (lateTimeOn W.time (fun k => (W.toEnd k).toMetricEnd) {k}) r R₀ f where
  metric_eq _ _ _ := rfl
  metric_eq_one l x hx := hP.metric_eq_one l
    (not_le.1 fun h => (hR₀.trans_le hx).not_ge (lateTimeOn_nonpos k h))
  term_eq l u v b hb _ huv x hx := by
    change P.term (f l) v x = P.term (f l) u x
    rcases le_or_gt (W.time x) 0 with h0 | h0
    · exact hP.term_congr (f l) (fun y hy =>
        (huv y ((lateTimeOn_nonpos k hy).trans_lt (hR₀.trans_le hb))).symm) x h0
    · obtain ⟨j, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq h0
      have ht := (W.mem_source_map j (t, y)).1 hp
      refine (hP.term_map (f l) v j t y ht).trans (Eq.trans ?_ (hP.term_map (f l) u j t y ht).symm)
      refine (W.toEnd j).term_congr fun _ _ y' => ?_
      have h1 : (W.map j).symm (W.map j (t, y)) = (t, y) := (W.map j).left_inv hp
      change v (W.map j (((W.map j).symm (W.map j (t, y))).1, y')) =
        u (W.map j (((W.map j).symm (W.map j (t, y))).1, y'))
      rw [h1]
      exact (huv _ ((lateTimeOn_eq k j ht y' y).trans_lt hx)).symm

/-- **The cylinder as a half of the neck** at the end `k`. -/
private theorem isHalf_right (g : Λ' → Λ'') : (P.comp hf).IsHalf ((N k).family Λ'')
    (W.endNeck k hr).right (fun p => lateTime (2 + -ε k * p.1)) r R₀ g where
  metric_eq l p hp := hP.metric_eq_one (f l) (by
    have h1 := W.pos_of_lateTime_lt k hr hp
    exact h1.trans_eq (W.isEndSystem.apply_map k (p.1 + ε k * (2 * r + 3), p.2)
      ((W.mem_source_map k _).2 h1)).symm)
  metric_eq_one _ _ _ := rfl
  term_eq l u v b _ hb huv p hp := by
    have h1 := W.pos_of_lateTime_lt k hr (hp.trans_le hb)
    have h2 := (W.toEnd k).term_one_eq (v := v) (w := u) (a := -(ε k * (2 * r + 3))) h1
      (fun y => (huv (p.1, y) hp).symm.trans
        (congrArg (fun t => u (t, y)) (add_neg_cancel_right p.1 _).symm)) p.2
    rw [add_neg_cancel_right] at h2
    exact (hP.term_map (f l) v k _ p.2 h1).trans (h2.trans (congrFun
      (((N k).family_term 0 u).trans ((N k).family_term (g l) u).symm) p))

end Halves

/-- **The clock of the end** is that of the cylinder. -/
private theorem clock_eq {f : MonopoleFloer.Field (N k).Slice → ℝ} {ρ R r : ℝ} (hR : ρ < R)
    {hr : 0 < r} {v : M → PairSpace} {u : ℝ × (N k).Slice → PairSpace}
    (h : ∀ p, lateTime (2 + -ε k * p.1) ≤ 0 → v ((W.endNeck k hr).right p) = u p) :
    W.clock f ρ (R + (2 * r + 8)) v =
      ((N k).attached (W.sign_mul_self k)).clock (k := .inr ()) f ρ R u := by
  refine (clock_add ρ R _ _).trans (integral_congr_ae (ae_of_all _ fun t => ?_))
  by_cases ht : ρ ≤ |t - R|
  · dsimp only
    rw [window_eq_zero ht, zero_mul, zero_mul]
  · have h1 := (abs_lt.1 (not_le.1 ht)).1
    refine congrArg (fun x => window ρ (t - R) * f x) (Eq.symm ?_)
    refine ((((N k).attached (W.sign_mul_self k)).toEnd (.inr ())).time_slice_eq
      (c := fun s => (W.toEnd k).time v (s + ε k * (2 * r + 8)))
      (z := fun s => (W.toEnd k).slice v (s + ε k * (2 * r + 8))) fun y => Eq.trans ?_
        ((W.toEnd k).toPath_time_slice v (ε k * t + ε k * (2 * r + 8), y)).symm).2.trans
          (congrArg ((W.toEnd k).slice v) (mul_add (ε k) t _).symm)
    refine (h (ε k * t + ε k + 4 * ε k, y) ?_).symm.trans
      (congrArg (fun t => v (W.map k (t, y))) ?_)
    · refine lateTime_nonpos ?_
      have h2 := W.sign_mul_self k
      change 2 + -ε k * (ε k * t + ε k + 4 * ε k) ≤ 2
      nlinarith
    · change ε k * t + ε k + 4 * ε k + ε k * (2 * r + 3) = ε k * t + ε k * (2 * r + 8)
      ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : S.Family Λ} {C : Λ → (M → PairSpace) → Φ}

/-- Families with regular ends, the end `k` first. -/
private theorem hasRegularEnds_split (h : P.HasRegularEnds W C) :
    P.HasRegularEnds (W.split k) C :=
  h.reorder (bijective_sumElim k) (fun i => by rcases i with i | i <;> rfl) rfl

/-- Families with regular ends, the end `k` last. -/
private theorem hasRegularEnds_swap_split (h : P.HasRegularEnds W C) :
    P.HasRegularEnds (W.split k).swap C :=
  (hasRegularEnds_split k h).reorder (Equiv.sumComm _ _).bijective
    (fun i => by rcases i with i | i <;> rfl) rfl

/-- **The equations on an end** are those on the manifold and on the cylinder, if the end is cut
later and later.  The conditions `c r` see the pairs on the cylinder only. -/
theorem isStretching_endNeck [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Finite κ]
    (hP : P.IsCylindricalAfter W 0) (hC : P.HasRegularEnds W C) (k : κ) {Λ' Φ' : Type*}
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
    {c : Ioi (0 : ℝ) → Λ' → (M → PairSpace) → Φ'}
    {C' : Λ' → (ℝ × (N k).Slice → PairSpace) → Φ'} (hc : ∀ r, S.theory.IsCondition (c r))
    (hC' : (N k).spinc.theory.IsCondition C') (hcC : ∀ (r : Ioi (0 : ℝ)) l v u,
      (∀ p, lateTime (2 + -ε k * p.1) ≤ 0 → v ((W.endNeck k r.2).right p) = u p) →
        c r l v = C' l u)
    {W₁ : Ioi (0 : ℝ) → S.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Unit => N k)
      (Sum.elim (fun j => ε j) fun _ => ε k)}
    (hW₁ : ∀ r, HasOuterEnds (W.endNeck k r.2) (W.split k) ((N k).attached (W.sign_mul_self k))
      (W₁ r)) :
    IsStretching atTop (fun r : Ioi (0 : ℝ) => W.endNeck k r.2) (W.split k)
      ((N k).attached (W.sign_mul_self k)) W₁
      (fun _ => P.comp (f := Prod.fst) (contDiff_fst (E := Λ) (F := Λ'))) P ((N k).family Λ')
      (fun r l v => (C l.1 v, c r l.2 v)) C C' where
  tendsto := (map_val_Ioi_atTop 0).le
  isNeckOf r := W.isNeckOf_endNeck k r.2
  hasOuterEnds := hW₁
  hasRegularEnds r := (isShift_of_hasOuterEnds (hW₁ r)).hasRegularEnds
    (hasRegularEnds_swap_split k (hC.comp contDiff_fst
      ((hC.isCondition.precomp (f := Prod.fst) contDiff_fst).prodMk
        ((hc r).precomp (f := Prod.snd) contDiff_snd))))
  hasRegularEnds_left := hasRegularEnds_split k hC
  hasRegularEnds_right := (hC.isRegular k).hasRegularEnds_attached (W.sign_mul_self k) hC'
  sign_eq_or := .inl fun _ _ => rfl
  exists_isHalf := by
    obtain ⟨r₀, h₀, hr₀⟩ := hC.isCondition.exists_forall_eq_of_lt
      (W.isEndSystem.isNeckTime_lateTimeOn {k}).contMDiff.continuous
    have h1 : 0 < r₀ + 1 := by positivity
    exact ⟨r₀ + 1, fun r => ⟨isHalf_left k hP contDiff_fst r.2 h1,
      isHalf_right k hP contDiff_fst r.2 Prod.snd,
      fun m v u hv hu h => hr₀ m.1 v u hv hu fun x hx => h x (hx.trans (lt_add_one r₀)),
      fun m v u _ _ h => hcC r m.2 v u fun p hp => h p (hp.trans_lt h1)⟩⟩

/-- The equations with a clock of the end. -/
theorem isStretching_clock [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Finite κ]
    (hP : P.IsCylindricalAfter W 0) (hC : P.HasRegularEnds W C) (k : κ)
    {f : MonopoleFloer.Field (N k).Slice → ℝ} (hf : (N k).IsInvariantFunction f) {ρ R : ℝ}
    (hR : ρ < R) (a : ℝ)
    {W₁ : Ioi (0 : ℝ) → S.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Unit => N k)
      (Sum.elim (fun j => ε j) fun _ => ε k)}
    (hW₁ : ∀ r, HasOuterEnds (W.endNeck k r.2) (W.split k) ((N k).attached (W.sign_mul_self k))
      (W₁ r)) :
    IsStretching atTop (fun r : Ioi (0 : ℝ) => W.endNeck k r.2) (W.split k)
      ((N k).attached (W.sign_mul_self k)) W₁
      (fun _ => P.comp (f := Prod.fst) (contDiff_fst (E := Λ) (F := Unit))) P ((N k).family Unit)
      (fun r l v => (C l.1 v, W.clock f ρ (R + (2 * r + 8)) v - a)) C
      fun _ v => ((N k).attached (W.sign_mul_self k)).clock (k := .inr ()) f ρ R v - a :=
  isStretching_endNeck hP hC k
    (c := fun r _ v => W.clock f ρ (R + (2 * r + 8)) v - a)
    (fun r => (W.isCondition_clock hf (by
      have h1 : 0 < (r : ℝ) := r.2
      linarith) Unit).comp (f := fun y => y.2 - a) (by fun_prop))
    ((((N k).attached (W.sign_mul_self k)).isCondition_clock (k := .inr ()) hf hR Unit).comp
      (f := fun y => y.2 - a) (by fun_prop))
    (fun r _ _ _ h => congrArg (· - a) (clock_eq k hR h)) hW₁

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
