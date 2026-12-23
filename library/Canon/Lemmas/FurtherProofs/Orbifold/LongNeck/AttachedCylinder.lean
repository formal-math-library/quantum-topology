/-
A cylinder attached to an end of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Before
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Neck
import Canon.Lemmas.FurtherProofs.Orbifold.Count.EndsIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateNeck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ShiftedEnds

/-!
# Attached cylinders

A far part of an end of a four-orbifold is a long neck, whose halves are the orbifold itself and the
cylinder over the end.  The ends of the orbifold are joined there in the same way as those of two
other orbifolds.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.split W k`: the ends, `k` first.
* `FurtherProofs.Orbifold.SliceDatum.laterCylinder N c`: the cylinder with later ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.endNeck W k`: the neck.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.joinsEnds_endNeck`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.joinsEnds_swap_endNeck`: the ends are joined.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isShift_of_hasOuterEnds`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.isShift_of_hasOuterEnds_swap`: the outer ends
  are those of the orbifold, one of which begins later.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (lateTime lateTime_of_nonpos)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (translate)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The cylinder over a slice, whose ends begin later by the time `c`. -/
def SliceDatum.laterCylinder (N : SliceDatum J) (c : ℝ) :
    N.bundle.cylinder.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N :=
  N.cylinder.carry (N.bundle.toMetricBundle.isIdentification_translate c) rfl rfl

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε) (k : κ) {σ : ℝ} (hσ : ε k = σ) {r : ℝ} (hr : 0 < r)

/-- The ends of a four-orbifold, the end `k` first. -/
def split : F.Ends (Sum.elim (fun _ : Fin 1 => N k) fun j : {j // j ≠ k} => N j)
    (Sum.elim (fun _ => σ) fun j => ε j) where
  endAt
    | .inl _ =>
      { map := (W.endAt k).map
        mem_source_map := hσ ▸ (W.endAt k).mem_source_map
        isIdentification := (W.endAt k).isIdentification }
    | .inr j => W.endAt j
  sign_mul_self
    | .inl _ => hσ ▸ W.sign_mul_self k
    | .inr j => W.sign_mul_self j
  time := W.time
  isEndSystem := by
    subst hσ
    have hb : Function.Bijective
        (Sum.elim (fun _ => k) Subtype.val : Fin 1 ⊕ {j // j ≠ k} → κ) := by
      refine ⟨?_, fun j => ?_⟩
      · rintro (i | i) (j | j) h
        · rw [Subsingleton.elim i j]
        · exact (j.2 h.symm).elim
        · exact (i.2 h).elim
        · exact congrArg _ (Subtype.ext h)
      · by_cases h : j = k
        · exact ⟨.inl 0, h.symm⟩
        · exact ⟨.inr ⟨j, h⟩, rfl⟩
    convert W.isEndSystem.comp hb using 2 with j
    rcases j with j | j <;> rfl

/-- A far part of the end `k` as a neck between the orbifold and the cylinder. -/
def endNeck : LongNeck T (lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k})
    (N k).frame.cylinder (fun p => lateTime (2 + -ε k * p.1)) T r :=
  (W.isEndSystem.neck k hr).late

omit [J.Boundaryless] [I.Boundaryless] in
/-- The time on the end `k`. -/
private theorem isEndTime_split : IsEndTime (fun i => ((W.split k hσ).toEnd (.inl i)).toEnd)
    (lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k}) where
  toIsNeckTime := W.isEndSystem.isNeckTime_lateTimeOn {k}
  apply_map _ p hp := hσ ▸ W.isEndSystem.lateTimeOn_map (mem_singleton k) hp
  eq_neg_one x hx := by
    rw [lateTimeOn, indicator_of_notMem, zero_sub]
    intro h
    obtain ⟨j, rfl, hj⟩ := mem_iUnion₂.1 h
    exact hx (mem_iUnion.2 ⟨0, hj⟩)

omit [J.Boundaryless] in
/-- The time on the cylinder. -/
private theorem lateTime_eq_neg_one {N : SliceDatum J} {ρ c : ℝ} (hρ : ρ * ρ = 1) (hc : ρ * c = -4)
    {p : ℝ × N.Slice} (hp : p ∉ ((N.frame.cylinderEnd ρ hρ).map.trans
      (translate N.Slice c)).target) : lateTime (2 + ρ * p.1) = -1 := by
  refine lateTime_of_nonpos ?_
  by_contra h
  refine hp ⟨trivial, (N.frame.mem_target_cylinderEnd hρ _).2 ?_⟩
  change 1 < ρ * (p.1 + -c)
  linarith

omit [J.Boundaryless] [I.Boundaryless] in
/-- **The orbifold is the left half** if the end is outgoing. -/
theorem joinsEnds_endNeck (hk : ε k = 1) :
    (W.endNeck k hr).JoinsEnds F (W.split k hk) ((N k).laterCylinder 4) where
  isIdentification_left := W.isEndSystem.isIdentification_neck_left k hr _
  isIdentification_right := W.isEndSystem.isIdentification_neck_right k hr
    (fun c => (N k).bundle.toMetricBundle.isIdentification_translate c)
      (W.endAt k).isIdentification
  isEndTime_left := W.isEndTime_split k hk
  isEndTime_right :=
    { toIsNeckTime := (W.endNeck k hr).isNeckTime_right
      apply_map := fun _ p _ => by
        change lateTime (2 + -ε k * (p.1 + -1 + 4)) = lateTime (-1 * p.1 - 1)
        rw [hk]
        congr 1
        ring
      eq_neg_one := fun p hp => by
        rw [hk]
        exact lateTime_eq_neg_one (c := 4) (by norm_num) (by norm_num)
          fun h => hp (mem_iUnion.2 ⟨0, h⟩) }
  apply_neck _ t y _ := by
    refine congrArg (fun t => (W.endAt k).map (t, y)) ?_
    change t = t - (2 * r + 6) + -1 + 4 + ε k * (2 * r + 3)
    rw [hk]
    ring

omit [J.Boundaryless] [I.Boundaryless] in
/-- **The orbifold is the right half** if the end is incoming. -/
theorem joinsEnds_swap_endNeck (hk : ε k = -1) :
    (W.endNeck k hr).swap.JoinsEnds F ((N k).laterCylinder (-4)).swap (W.split k hk) where
  isIdentification_left := W.isEndSystem.isIdentification_neck_right k hr
    (fun c => (N k).bundle.toMetricBundle.isIdentification_translate c)
      (W.endAt k).isIdentification
  isIdentification_right := W.isEndSystem.isIdentification_neck_left k hr _
  isEndTime_left :=
    { toIsNeckTime := (W.endNeck k hr).isNeckTime_right
      apply_map := fun _ p _ => by
        change lateTime (2 + -ε k * (p.1 + 1 + -4)) = lateTime (1 * p.1 - 1)
        rw [hk]
        congr 1
        ring
      eq_neg_one := fun p hp => by
        rw [hk, neg_neg]
        exact lateTime_eq_neg_one (c := -4) (by norm_num) (by norm_num)
          fun h => hp (mem_iUnion.2 ⟨0, h⟩) }
  isEndTime_right := W.isEndTime_split k hk
  apply_neck _ t y _ := by
    refine congrArg (fun t => (W.endAt k).map (t, y)) ?_
    change t + 1 + -4 + ε k * (2 * r + 3) = t - (2 * r + 6)
    rw [hk]
    ring

omit [J.Boundaryless] in
/-- The cylinder over a slice, whose ends begin at another time. -/
theorem _root_.FurtherProofs.Orbifold.SliceDatum.isShift_laterCylinder (N : SliceDatum J)
    (c : ℝ) : N.cylinder.IsShift (N.laterCylinder c) := by
  refine ⟨Sum.elim (fun _ => -c) fun _ => c, 0, Sum.rec (fun _ p _ => ?_) fun _ p _ => ?_⟩
  · refine Prod.ext ?_ rfl
    change p.1 + -1 + c = p.1 + -1 * -c + -1
    ring
  · refine Prod.ext ?_ rfl
    change p.1 + 1 + c = p.1 + 1 * c + 1
    ring

variable {W k}

omit [J.Boundaryless] [I.Boundaryless] in
/-- **The outer ends** of the neck at an outgoing end. -/
theorem isShift_of_hasOuterEnds (hk : ε k = 1)
    {W₁ : F.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Fin 1 => N k)
      (Sum.elim (fun j => ε j) fun _ => 1)}
    (h : (W.endNeck k hr).HasOuterEnds (W.split k hk) ((N k).laterCylinder 4) W₁) :
    (W.split k hk).swap.IsShift W₁ := by
  refine ⟨Sum.elim (fun _ => 0) fun _ => 2 * r + 8, 0,
    Sum.rec (fun j p hp => (h.apply_left j p hp).trans ?_)
      fun i p hp => (h.apply_right i p hp).trans ?_⟩
  · refine congrArg (fun t => (W.endAt j).map (t, p.2)) ?_
    change p.1 = p.1 + ε j * 0
    rw [mul_zero, add_zero]
  · refine congrArg (fun t => (W.endAt k).map (t, p.2)) ?_
    change p.1 + 1 + 4 + ε k * (2 * r + 3) = p.1 + 1 * (2 * r + 8)
    rw [hk]
    ring

omit [J.Boundaryless] [I.Boundaryless] in
/-- **The outer ends** of the neck at an incoming end. -/
theorem isShift_of_hasOuterEnds_swap (hk : ε k = -1)
    {W₁ : F.Ends (Sum.elim (fun _ : Fin 1 => N k) fun j : {j // j ≠ k} => N j)
      (Sum.elim (fun _ => -1) fun j => ε j)}
    (h : (W.endNeck k hr).swap.HasOuterEnds ((N k).laterCylinder (-4)).swap (W.split k hk) W₁) :
    (W.split k hk).IsShift W₁ := by
  refine ⟨Sum.elim (fun _ => 2 * r + 8) fun _ => 0, 0,
    Sum.rec (fun i p hp => (h.apply_left i p hp).trans ?_)
      fun j p hp => (h.apply_right j p hp).trans ?_⟩
  · refine congrArg (fun t => (W.endAt k).map (t, p.2)) ?_
    change p.1 + -1 + -4 + ε k * (2 * r + 3) = p.1 + -1 * (2 * r + 8)
    rw [hk]
    ring
  · refine congrArg (fun t => (W.endAt j).map (t, p.2)) ?_
    change p.1 = p.1 + ε j * 0
    rw [mul_zero, add_zero]

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
