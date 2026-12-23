/-
Cuts of the ends of four-orbifolds which begin at other times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds

/-!
# Cuts of ends which begin at other times

The ends of a four-orbifold may begin at other times.  If they are cut far out, then they are cut at
nearly the same places as before.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsShift.exists_isClose`
-/

open scoped Manifold Topology
open Filter Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot (ImaginaryForm Pieces neckSlope)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W W' : F.Ends N ε}

/-- The triangle inequality for cuts. -/
private theorem isClose_trans {X Y X' Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {P P' P'' : Pieces X Y X' Y'} {η η' : ℝ}
    (h : P.IsClose P' η) (h' : P'.IsClose P'' η') : P.IsClose P'' (η' + η) where
  norm_cut_sub_le u := (norm_sub_le_norm_sub_add_norm_sub _ (P'.cut u) _).trans
    ((add_le_add (h'.norm_cut_sub_le u) (h.norm_cut_sub_le u)).trans_eq (add_mul _ _ _).symm)
  norm_cutF_sub_le u := (norm_sub_le_norm_sub_add_norm_sub _ (P'.cutF u) _).trans
    ((add_le_add (h'.norm_cutF_sub_le u) (h.norm_cutF_sub_le u)).trans_eq (add_mul _ _ _).symm)
  norm_glue_sub_le u := (norm_sub_le_norm_sub_add_norm_sub _ (P'.glue u) _).trans
    ((add_le_add (h'.norm_glue_sub_le u) (h.norm_glue_sub_le u)).trans_eq (add_mul _ _ _).symm)
  norm_glueF_sub_le u := (norm_sub_le_norm_sub_add_norm_sub _ (P'.glueF u) _).trans
    ((add_le_add (h'.norm_glueF_sub_le u) (h.norm_glueF_sub_le u)).trans_eq (add_mul _ _ _).symm)

section Neck

variable (W) (k : κ) (r : Ioi (0 : ℝ))

/-- A far part of an end as a neck between the orbifold and the cylinder over the slice. -/
private def neckAt : LongNeck T (lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k})
    (N k).frame.cylinder (fun p => -ε k * p.1) T r :=
  W.isEndSystem.neck k r.2

private theorem isIdentification_neckAt : (N k).bundle.cylinder.imaginaryForms.IsIdentification
    F.imaginaryForms (neckAt W k r).right :=
  W.isEndSystem.isIdentification_neck_right k r.2
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _)

private theorem neckAt_left_apply (x : M) : (neckAt W k r).left x = x := rfl

private theorem pieces_eq [J.Boundaryless] [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] : W.pieces k r =
      (neckAt W k r).pieces (ImaginaryForm 4)
        (W.isEndSystem.isIdentification_neck_left k r.2 F.imaginaryForms)
          (isIdentification_neckAt W k r) :=
  rfl

end Neck

section SameEnd

variable {k : κ} (h : ∀ p : ℝ × (N k).Slice, 0 < ε k * p.1 →
  (W'.endAt k).map p = (W.endAt k).map p)
include h

/-- The time on an end which two systems of ends share. -/
private theorem lateTimeOn_eq : lateTimeOn W'.time (fun k => (W'.toEnd k).toEnd) {k} =
    lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} := by
  have h0 (W : F.Ends N ε) (p : ℝ × (N k).Slice) : p ∈ (W.endAt k).map.source ↔ 0 < ε k * p.1 :=
    (W.endAt k).mem_source_map p
  have h1 : (W'.endAt k).map.target = (W.endAt k).map.target := by
    rw [← OpenPartialHomeomorph.image_source_eq_target,
      ← OpenPartialHomeomorph.image_source_eq_target]
    have h2 : (W'.endAt k).map.source = (W.endAt k).map.source :=
      ext fun p => (h0 W' p).trans (h0 W p).symm
    rw [h2]
    exact image_congr fun p hp => h p ((h0 W p).1 hp)
  refine funext fun x => ?_
  by_cases hx : x ∈ (W.endAt k).map.target
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (W.endAt k).map.source, (W.endAt k).map p = x :=
      ⟨_, (W.endAt k).map.map_target hx, (W.endAt k).map.right_inv hx⟩
    have h2 := W.isEndSystem.lateTimeOn_map (S := {k}) rfl hp
    have h3 := W'.isEndSystem.lateTimeOn_map (S := {k}) rfl ((h0 W' p).2 ((h0 W p).1 hp))
    refine Eq.trans ?_ (h3.trans h2.symm)
    exact congrArg _ (h p ((h0 W p).1 hp)).symm
  · rw [lateTimeOn, lateTimeOn, biUnion_singleton, biUnion_singleton]
    exact (congrArg (· - 1) (indicator_of_notMem (h1 ▸ hx) _)).trans
      (congrArg (· - 1) (indicator_of_notMem hx _)).symm

variable [J.Boundaryless] [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]

/-- An end which two systems of ends share is cut at the same places. -/
private theorem isClose_of_map_eq (r : Ioi (0 : ℝ)) :
    (W.pieces k r).IsClose (W'.pieces k r) (2 * (2 * 0 + neckSlope / r + neckSlope / r)) := by
  have h1 (y : M) : (neckAt W' k r).time y = (neckAt W k r).time y :=
    congrArg (· - (r : ℝ)) (congrFun (lateTimeOn_eq h) y)
  rw [pieces_eq, pieces_eq]
  refine LongNeck.isClose_pieces (fun x hx => ?_) (fun p hp => ?_) le_rfl (fun y => ?_) fun y => ?_
  · rw [(neckAt W' k r).isNeckHalf_left.source_eq, lateTimeOn_eq h] at hx
    rw [(neckAt W k r).isNeckHalf_left.source_eq, neckAt_left_apply, neckAt_left_apply]
    exact ⟨hx, rfl⟩
  · rw [(neckAt W' k r).isNeckHalf_right.source_eq] at hp
    rw [(neckAt W k r).isNeckHalf_right.source_eq]
    refine ⟨hp, h (p.1 + ε k * (2 * r + 3), p.2) ?_⟩
    have hp : -ε k * p.1 < 2 * r := hp
    change 0 < ε k * (p.1 + ε k * (2 * r + 3))
    rw [mul_add, ← mul_assoc, W.sign_mul_self]
    linarith
  · rw [h1, sub_self, abs_zero]
  · rw [h1, sub_self, abs_zero]

end SameEnd

/-- The place where an end is cut which begins at the time `c`. -/
private def place (c : ℝ) (r : Ioi (0 : ℝ)) : Ioi (0 : ℝ) := ⟨max (r + c) 1, by simp⟩

private theorem tendsto_place (c : ℝ) : Tendsto (place c) atTop atTop := by
  refine tendsto_atTop.2 fun b => (eventually_ge_atTop (place (-c) b)).mono fun r hr => ?_
  have h1 : b + -c ≤ (r : ℝ) := (le_max_left _ _).trans hr
  exact (by linarith : (b : ℝ) ≤ r + c).trans (le_max_left _ _)

private theorem eventually_place_eq (c : ℝ) : ∀ᶠ r in atTop, (place c r : ℝ) = r + c := by
  refine (eventually_ge_atTop (place (-c) ⟨1, mem_Ioi.2 one_pos⟩)).mono fun r hr => max_eq_left ?_
  have h1 : 1 + -c ≤ (r : ℝ) := (le_max_left _ _).trans hr
  linarith

variable [J.Boundaryless] [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]

/-- Later ends are cut at nearly the same places. -/
private theorem eventually_isClose_late (W : F.Ends N ε) (k : κ) {R : ℝ} (hR : 0 ≤ R) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ r' : Ioi (0 : ℝ), (r' : ℝ) = r + R / 2 →
      (W.pieces k r').IsClose ((W.late hR).pieces k r) η :=
  W.isEndSystem.eventually_isClose_later hR
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _)
    (((W.late hR).endAt k).isIdentification.forms.restrict _ _) hη

/-- **Ends which begin at other times** are cut at nearly the same places. -/
theorem IsShift.exists_isClose (h : W.IsShift W') (k : κ) :
    ∃ f : Ioi (0 : ℝ) → Ioi (0 : ℝ), Tendsto f atTop atTop ∧
      ∀ η > 0, ∀ᶠ r in atTop, (W.pieces k (f r)).IsClose (W'.pieces k r) η := by
  obtain ⟨c, R, h⟩ := h
  obtain ⟨a, ha, hac, haR⟩ : ∃ a : ℝ, 0 ≤ a ∧ 0 ≤ a + c k ∧ R ≤ a :=
    ⟨|c k| + |R|, by positivity, by linarith [neg_abs_le (c k), abs_nonneg R],
      by linarith [le_abs_self R, abs_nonneg (c k)]⟩
  have h1 (p : ℝ × (N k).Slice) (hp : 0 < ε k * p.1) :
      ((W'.late ha).endAt k).map p = ((W.late hac).endAt k).map p := by
    have h1 : R < ε k * (p.1 + ε k * a) := by
      rw [mul_add, ← mul_assoc, W.sign_mul_self]
      linarith
    have h2 : p.1 + ε k * a + ε k * c k = p.1 + ε k * (a + c k) := by ring
    exact (h k (p.1 + ε k * a, p.2) h1).trans (congrArg (fun t => (W.endAt k).map (t, p.2)) h2)
  have h4 : Tendsto (fun r : Ioi (0 : ℝ) => 2 * (2 * 0 + neckSlope / r + neckSlope / r)) atTop
      (𝓝 (2 * (2 * 0 + 0 + 0))) := by
    have h5 : Tendsto (fun r : Ioi (0 : ℝ) => neckSlope / r) atTop (𝓝 0) :=
      Tendsto.const_div_atTop (map_val_Ioi_atTop 0).le _
    exact ((tendsto_const_nhds.add h5).add h5).const_mul 2
  refine ⟨fun r => place ((a + c k) / 2) (place (-(a / 2)) r),
    (tendsto_place _).comp (tendsto_place _), fun η hη => ?_⟩
  have h5 : 0 < η / 3 := by positivity
  have h6 := tendsto_place (-(a / 2))
  filter_upwards [h6.eventually (W.eventually_isClose_late k hac h5),
    h6.eventually (W'.eventually_isClose_late k ha h5), eventually_place_eq (-(a / 2)),
    h6.eventually (eventually_place_eq ((a + c k) / 2)),
    h6.eventually (h4.eventually_le_const (u := η / 3) (by simpa using hη))] with r e₁ e₂ e₃ e₄ e₅
  have e₆ := isClose_trans (e₁ _ e₄) ((isClose_of_map_eq h1 _).mono e₅)
  refine (isClose_trans e₆ (e₂ r ?_).symm).mono ?_
  · rw [e₃, neg_add_cancel_right]
  · linarith

end FurtherProofs.Orbifold.QuaternionBundle.Ends
