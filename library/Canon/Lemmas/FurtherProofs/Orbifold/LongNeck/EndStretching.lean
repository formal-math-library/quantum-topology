/-
The equations on an end of a four-orbifold which is cut later and later.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Boundary
import Canon.Lemmas.FurtherProofs.Orbifold.Count.ConditionMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.AttachedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Stretching

/-!
# Ends as stretched necks

A far part of an end of a four-orbifold is a long neck between the orbifold and the cylinder over
the end.  If the end is cut later and later, the equations on the orbifold are those on longer and
longer necks, and a clock of the end is a condition on the cylinder.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isHalfProblem_endNeck`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.isHalfProblem_swap_endNeck`: the equations on
  the orbifold and on the cylinder.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isStretching_endNeck`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.isStretching_swap_endNeck`: outgoing and
  incoming ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (clock_add window window_eq_zero)
open FurtherProofs.PropertyP (FormSpace lateTime lateTime_lt_iff lateTime_nonpos)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

section Cylindrical

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

omit [J.Boundaryless] [I.Boundaryless] in
/-- Cylindrical families, the end `k` first. -/
theorem Family.IsCylindrical.split {W : F.Ends N ε} (h : P.IsCylindrical W) {k : κ} {σ : ℝ}
    (hσ : ε k = σ) : P.IsCylindrical (W.split k hσ) := by
  subst hσ
  obtain ⟨R, hR⟩ := h.isAdapted
  exact ⟨h.isStraight, ⟨R, Sum.rec (fun _ => hR k) fun j => hR j⟩, h.exists_isLocalOver⟩

omit [J.Boundaryless] [I.Boundaryless] in
/-- Cylindrical families, the two kinds of ends in the other order. -/
theorem Family.IsCylindrical.swap {κ' : Type*} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
    {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} (h : P.IsCylindrical W) :
    P.IsCylindrical W.swap := by
  obtain ⟨R, hR⟩ := h.isAdapted
  exact ⟨h.isStraight, ⟨R, Sum.rec (fun k => hR (.inr k)) fun k => hR (.inl k)⟩,
    h.exists_isLocalOver⟩

/-- **The equation on a cylinder** is cylindrical also for later ends. -/
theorem SliceDatum.isCylindrical_laterCylinder (N : SliceDatum J) (c : ℝ) :
    (N.family Λ).IsCylindrical (N.laterCylinder c) where
  isStraight _ _ := .one
  isAdapted := ⟨0, Sum.rec (fun _ _ _ _ _ _ => one_smul ℝ _) fun _ _ _ _ _ _ => one_smul ℝ _⟩
  exists_isLocalOver := ⟨0, N.isLocalOver_perturbation.mono fun x y hxy => (N.max_time_cylinder
    (y.1 + -c, y.2)).trans ((congrArg (fun t => max 0 (|t + -c| - 1)) hxy).trans
      (N.max_time_cylinder (x.1 + -c, x.2)).symm), Empty.rec⟩

omit [J.Boundaryless] in
/-- **Conditions** only depend on the connection before some time of the end `k`. -/
theorem Theory.IsCondition.exists_forall_eq {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {C : Λ → (M → FormSpace) → Φ} (hC : F.theory.IsCondition C) (W : F.Ends N ε) (k : κ) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ ∀ l A B, F.theory.IsField A → F.theory.IsField B →
      (∀ y, lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} y < r₀ → A y = B y) →
        C l A = C l B :=
  hC.exists_forall_eq_of_lt (W.isEndSystem.isNeckTime_lateTimeOn {k}).contMDiff.continuous

end Cylindrical

namespace QuaternionBundle.Ends

variable {W : F.Ends N ε} (k : κ)

omit [J.Boundaryless] [I.Boundaryless] in
/-- The time on the end `k` is constant on the slices of the ends. -/
private theorem lateTimeOn_eq (j : κ) {t : ℝ} (ht : 0 < ε j * t) (y y' : (N j).Slice) :
    lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} ((W.endAt j).map (t, y)) =
      lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} ((W.endAt j).map (t, y')) := by
  have h1 (y : (N j).Slice) : (t, y) ∈ (W.endAt j).map.source :=
    ((W.endAt j).mem_source_map (t, y)).2 ht
  by_cases hj : j = k
  · subst hj
    exact (W.isEndSystem.lateTimeOn_map (mem_singleton j) (h1 y)).trans
      (W.isEndSystem.lateTimeOn_map (mem_singleton j) (h1 y')).symm
  · have h2 (y : (N j).Slice) : (W.endAt j).map (t, y) ∉
        ⋃ i ∈ ({k} : Set κ), (W.toEnd i).toEnd.map.target := by
      rw [biUnion_singleton]
      exact (W.isEndSystem.disjoint hj).notMem_of_mem_left ((W.endAt j).map.map_source (h1 y))
    rw [lateTimeOn, lateTimeOn, indicator_of_notMem (h2 y), indicator_of_notMem (h2 y')]

omit [J.Boundaryless] [I.Boundaryless] in
/-- The time on the end `k` is not positive off the ends. -/
private theorem lateTimeOn_nonpos {y : M} (hy : W.time y ≤ 0) :
    lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} y ≤ 0 := by
  by_contra! h
  obtain ⟨j, -, p, hp, rfl⟩ := W.isEndSystem.lateTimeOn_pos_iff.1 h
  have h1 : 0 < ε j * p.1 := three_pos.trans hp
  exact hy.not_gt (h1.trans_eq (W.time_map j h1).symm)

omit [J.Boundaryless] [I.Boundaryless] in
variable (W) in
include W in
/-- The right half of the neck is on the end. -/
private theorem pos_of_lateTime_lt {r : ℝ} (hr : 0 < r) {p : ℝ × (N k).Slice}
    (hp : lateTime (2 + -ε k * p.1) < 2 * r) : 0 < ε k * (p.1 + ε k * (2 * r + 3)) := by
  rw [lateTime_lt_iff (by positivity)] at hp
  rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  linarith

section Halves

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  {P : Family F Λ} (hP : P.IsCylindricalAfter W 0) {C : Λ → (M → FormSpace) → Φ}
  {c : Λ' → (M → FormSpace) → Φ'} (π : Λ' →L[ℝ] Λ) {r : ℝ} (hr : 0 < r)
include hP

omit [J.Boundaryless] in
/-- **The manifold as a half of the neck** at the end `k`. -/
theorem isHalfProblem_endNeck {ϖ : Φ' →L[ℝ] Φ} (hϖ : ∀ l A, ϖ (c l A) = C (π l) A)
    (hC : ∀ l A B, F.theory.IsField A → F.theory.IsField B →
      (∀ y, lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} y < r → A y = B y) → C l A = C l B) :
    (W.endNeck k hr).IsHalfProblem ((P.comp π.contDiff).problem c) (P.problem C) π ϖ where
  isIdentification := W.isEndSystem.isIdentification_neck_left k hr _
  metric_eq _ _ _ := rfl
  term_eq l {A A' x} hA hA' hx h := by
    rcases le_or_gt (W.time x) 0 with h0 | h0
    · refine hP.term_eq hA hA' h0 fun y hy => h y ?_
      rw [max_eq_left (lateTimeOn_nonpos k hy), max_eq_left (lateTimeOn_nonpos k h0)]
    · obtain ⟨j, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq h0
      have ht := ((W.endAt j).mem_source_map (t, y)).1 hp
      refine (hP.term_map hA le_rfl ht y).trans (Eq.trans ?_ (hP.term_map hA' le_rfl ht y).symm)
      refine congrArg (fun B => liftForm ((N j).term.toFun B y)) (funext fun y' => ?_)
      refine congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) ?_
      exact h ((W.endAt j).map (t, y')) (congrArg (max 0) (lateTimeOn_eq k j ht y' y))
  condition_eq l {A A'} hA hA' h := (hϖ l A).trans (hC _ _ _ hA hA' h)

/-- **The cylinder as a half of the neck** at the end `k`. -/
theorem isHalfProblem_swap_endNeck {π' : Λ' →L[ℝ] Unit} {ϖ : Φ' →L[ℝ] ℝ}
    {S : SliceTerm (N k).bundle} {ρ R a : ℝ} (hR : ρ < R)
    (hϖ : ∀ l A, ϖ (c l A) = W.clock S ρ (R + (2 * r + 4)) A - a)
    {c' : Unit → (ℝ × (N k).Slice → FormSpace) → ℝ} (hc' : ∀ A, c' () A =
      InstantonKnot.clock ρ R (fun t => S.function fun y =>
        WithLp.toLp 2 fun i : Fin 3 => A (ε k * (t + 1), y) i.succ) - a) :
    (W.endNeck k hr).swap.IsHalfProblem ((P.comp π.contDiff).problem c)
      (((N k).family Unit).problem c') π' ϖ where
  isIdentification := W.isEndSystem.isIdentification_neck_right k hr
    (fun c => (N k).bundle.toMetricBundle.isIdentification_translate c)
      (W.endAt k).isIdentification
  metric_eq l p hp := hP.metric_eq_one (by
    have h1 := W.pos_of_lateTime_lt k hr hp
    exact h1.trans_eq (W.time_map k (p := (p.1 + ε k * (2 * r + 3), p.2)) h1).symm)
  term_eq l {A A' p} hA hA' hp h := by
    have h1 := W.pos_of_lateTime_lt k hr hp
    refine (hP.term_map hA le_rfl h1 p.2).trans (Eq.trans ?_ ((congrFun (congrFun
      ((N k).perturbation.family_term ()) A') p).trans (one_smul ℝ _)).symm)
    refine congrArg (fun B => liftForm ((N k).term.toFun B p.2)) (funext fun y => ?_)
    refine congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) ?_
    exact h (p.1, y) rfl
  condition_eq l {A A'} hA hA' h := by
    refine (hϖ l A).trans ((congrArg (· - a) ?_).trans (hc' A').symm)
    refine (clock_add ρ R _ _).trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    by_cases ht : ρ ≤ |t - R|
    · dsimp only
      rw [window_eq_zero ht, zero_mul, zero_mul]
    · have h1 := (abs_lt.1 (not_le.1 ht)).1
      refine congrArg (fun B => window ρ (t - R) * S.function B) (funext fun y => ?_)
      refine congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) ?_
      refine Eq.trans (congrArg (fun t => A ((W.endAt k).map (t, y))) ?_)
        (h (ε k * (t + 1), y) ?_)
      · change ε k * (t + (2 * r + 4)) = ε k * (t + 1) + ε k * (2 * r + 3)
        ring
      · change lateTime (2 + -ε k * (ε k * (t + 1))) < r
        rw [neg_mul, ← mul_assoc, W.sign_mul_self, one_mul]
        exact (lateTime_nonpos (by linarith)).trans_lt hr

end Halves

section Stretching

variable [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {W : F.Ends N ε}
  {P : Family F Λ} (hP : P.IsCylindricalAfter W 0) {C : Λ → (M → FormSpace) → Φ}
  (hC : F.theory.IsCondition C) {k : κ} (S : SliceTerm (N k).bundle) {ρ R : ℝ} (hR : ρ < R) (a : ℝ)
  {r₀ : ℝ} (h₀ : 0 ≤ r₀) (hr₀ : ∀ l A B, F.theory.IsField A → F.theory.IsField B →
    (∀ y, lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} y < r₀ → A y = B y) → C l A = C l B)
include hP hC hR hr₀

/-- **The equations on an outgoing end** are those on the manifold and on the cylinder, if the end
is cut later and later. -/
theorem isStretching_endNeck (hk : ε k = 1)
    {W₁ : Ioi r₀ → F.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Fin 1 => N k)
      (Sum.elim (fun j => ε j) fun _ => 1)}
    (hW₁ : ∀ r, (W.endNeck k (h₀.trans_lt r.2)).HasOuterEnds (W.split k hk) ((N k).laterCylinder 4)
      (W₁ r)) :
    LongNeck.IsStretching atTop (fun r : Ioi r₀ => W.endNeck k (h₀.trans_lt r.2)) (W.split k hk)
      ((N k).laterCylinder 4) W₁ P ((N k).family Unit)
      (fun _ => P.comp (ContinuousLinearMap.fst ℝ Λ Unit).contDiff) C
      (fun _ A => (N k).cylinder.clock (k := .inr 0) S ρ R A - a)
      fun r l A => (C l.1 A, W.clock S ρ (R + (2 * r + 4)) A - a) where
  tendsto := (map_val_Ioi_atTop r₀).le
  joinsEnds r := W.joinsEnds_endNeck k _ hk
  hasOuterEnds := hW₁
  isGluedProblem r :=
    { left := isHalfProblem_endNeck k hP (.fst ℝ Λ Unit) _ (ϖ := .fst ℝ Φ ℝ) (fun _ _ => rfl)
        fun l A B hA hB h => hr₀ l A B hA hB fun y hy => h y (hy.trans r.2)
      right := isHalfProblem_swap_endNeck k hP (.fst ℝ Λ Unit) _ (π' := .snd ℝ Λ Unit)
        (ϖ := .snd ℝ Φ ℝ) hR (fun _ _ => rfl) fun A => congrArg (· - a) (congrArg
          (InstantonKnot.clock ρ R) (funext fun t => congrArg (fun u => S.function fun y =>
            WithLp.toLp 2 fun i : Fin 3 => A (u, y) i.succ) (by
              change 1 * t + 1 = _
              rw [hk, one_mul, one_mul]))) }
  isCylindrical_left := hP.isCylindrical.split hk
  isCylindrical_right := (N k).isCylindrical_laterCylinder 4
  isCondition_left := hC
  isCondition_right := ((N k).cylinder.isCondition_clock (k := .inr 0) S hR Unit).comp
    (f := fun y => y.2 - a) (by fun_prop)
  isCondition r := (hC.precomp (.fst ℝ Λ Unit)).prodMk ((W.isCondition_clock S (by
    have h1 := h₀.trans_lt r.2
    linarith) (Λ × Unit)).comp (f := fun y => y.2 - a) (by fun_prop))

/-- **The equations on an incoming end** are those on the cylinder and on the manifold, if the end
is cut later and later. -/
theorem isStretching_swap_endNeck (hk : ε k = -1)
    {W₁ : Ioi r₀ → F.Ends (Sum.elim (fun _ : Fin 1 => N k) fun j : {j // j ≠ k} => N j)
      (Sum.elim (fun _ => -1) fun j => ε j)}
    (hW₁ : ∀ r, (W.endNeck k (h₀.trans_lt r.2)).swap.HasOuterEnds ((N k).laterCylinder (-4)).swap
      (W.split k hk) (W₁ r)) :
    LongNeck.IsStretching atTop (fun r : Ioi r₀ => (W.endNeck k (h₀.trans_lt r.2)).swap)
      ((N k).laterCylinder (-4)).swap (W.split k hk) W₁ ((N k).family Unit) P
      (fun _ => P.comp (ContinuousLinearMap.snd ℝ Unit Λ).contDiff)
      (fun _ A => (N k).cylinder.clock (k := .inl 0) S ρ R A - a) C
      fun r l A => (W.clock S ρ (R + (2 * r + 4)) A - a, C l.2 A) where
  tendsto := (map_val_Ioi_atTop r₀).le
  joinsEnds r := W.joinsEnds_swap_endNeck k _ hk
  hasOuterEnds := hW₁
  isGluedProblem r :=
    { left := isHalfProblem_swap_endNeck k hP (.snd ℝ Unit Λ) _ (π' := .fst ℝ Unit Λ)
        (ϖ := .fst ℝ ℝ Φ) hR (fun _ _ => rfl) fun A => congrArg (· - a) (congrArg
          (InstantonKnot.clock ρ R) (funext fun t => congrArg (fun u => S.function fun y =>
            WithLp.toLp 2 fun i : Fin 3 => A (u, y) i.succ) (by
              change -1 * t + -1 = _
              rw [hk]
              ring)))
      right :=
        have h := isHalfProblem_endNeck k hP (.snd ℝ Unit Λ) (h₀.trans_lt r.2) (ϖ := .snd ℝ ℝ Φ)
          (C := C) (c := fun (l : Unit × Λ) A => (W.clock S ρ (R + (2 * r + 4)) A - a, C l.2 A))
          (fun _ _ => rfl) fun l A B hA hB h => hr₀ l A B hA hB fun y hy => h y (hy.trans r.2)
        ⟨h.1, h.2, h.3, h.4⟩ }
  isCylindrical_left := ((N k).isCylindrical_laterCylinder (-4)).swap
  isCylindrical_right := hP.isCylindrical.split hk
  isCondition_left := ((N k).cylinder.isCondition_clock (k := .inl 0) S hR Unit).comp
    (f := fun y => y.2 - a) (by fun_prop)
  isCondition_right := hC
  isCondition r := ((W.isCondition_clock S (by
    have h1 := h₀.trans_lt r.2
    linarith) (Unit × Λ)).comp (f := fun y => y.2 - a) (by fun_prop)).prodMk
      (hC.precomp (.snd ℝ Unit Λ))

end Stretching

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
