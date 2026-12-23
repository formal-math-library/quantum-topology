/-
Families whose perturbations only depend on single slices of the ends, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LaterNeck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RestrictedMajorant

/-!
# Majorants on single ends over orbifolds

On the ends of a four-manifold the perturbations of a cylindrical family are those of the slices.
Their estimates may contain averages over the slices of all ends at the same time.  These can be
replaced by averages over one slice.  So the family can be used on long necks which join some of the
ends.

## Main definitions

* `FurtherProofs.Orbifold.Perturbation.DependsOnSlices P W`: on the ends `W` the perturbation
  only depends on the slices.
* `FurtherProofs.Orbifold.Perturbation.endwise`: the same perturbation with such averages.
* `FurtherProofs.Orbifold.Family.IsCylindricalAfter.endwise`: the same family.

## Main results

* `FurtherProofs.Orbifold.Family.IsCylindricalAfter.isLocalOver_endwise`: on any of the ends
  its perturbations are local over the time.
-/

open scoped Manifold ContDiff Topology
open Set Manifold
open FurtherProofs.PropertyP (FormSpace lateTime_pos_iff lateTime_nonpos)

noncomputable section

namespace FurtherProofs.Orbifold

private theorem eq_of_max_eq {t t' : ℝ} (h0 : 0 < t) (h : max 0 t' = max 0 t) : t' = t := by
  rcases max_cases 0 t' with h1 | h1 <;> rcases max_cases 0 t with h2 | h2 <;> linarith

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε)

namespace QuaternionBundle.Ends

/-- The points far out on the end `k`. -/
private def far (k : κ) : Set M := (W.endAt k).map.target ∩ {x | 3 < W.time x}

omit [I.Boundaryless] [J.Boundaryless] in
private theorem isOpen_far (k : κ) : IsOpen (W.far k) :=
  (W.endAt k).map.open_target.inter
    (isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous)

omit [I.Boundaryless] [J.Boundaryless] in
private theorem exists_mem_far {x : M} (hx : 3 < W.time x) : ∃ k, x ∈ W.far k := by
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (three_pos.trans hx)
  exact ⟨k, (W.endAt k).map.map_source hp, hx⟩

/-- The function which cuts off everything but the end `k`. -/
private def cutoff (k : κ) (x : M) : ℝ :=
  Real.smoothTransition (lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} x + 1)

omit [I.Boundaryless] [J.Boundaryless] in
private theorem contMDiff_cutoff (k : κ) : IsSmoothFunction I (W.cutoff k) :=
  Real.smoothTransition.contDiff.comp_contMDiff
    ((W.isEndSystem.isNeckTime_lateTimeOn {k}).contMDiff.add contMDiff_const)

omit [I.Boundaryless] [J.Boundaryless] in
private theorem cutoff_eventuallyEq_one {k : κ} {x : M} (hx : x ∈ W.far k) :
    W.cutoff k =ᶠ[𝓝 x] 1 := by
  filter_upwards [(W.isOpen_far k).mem_nhds hx] with y hy
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : y ∈ ⋃ j ∈ ({k} : Set κ), (W.toEnd j).toEnd.map.target := mem_biUnion rfl hy.1
  have h2 := lateTime_pos_iff.2 (show 2 < W.time y - 1 by linarith [hy.2.out])
  rw [lateTimeOn, indicator_of_mem h1]
  linarith

omit [I.Boundaryless] [J.Boundaryless] in
private theorem cutoff_eventuallyEq_zero {k l : κ} (hkl : l ≠ k) {x : M} (hx : x ∈ W.far l) :
    W.cutoff k =ᶠ[𝓝 x] 0 := by
  filter_upwards [(W.isOpen_far l).mem_nhds hx] with y hy
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : y ∉ ⋃ j ∈ ({k} : Set κ), (W.toEnd j).toEnd.map.target := fun h => by
    rw [biUnion_singleton] at h
    exact disjoint_left.1 (W.isEndSystem.disjoint hkl) hy.1 h
  rw [lateTimeOn, indicator_of_notMem h1]
  norm_num

end QuaternionBundle.Ends

namespace Perturbation

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Perturbation F}

/-- On the ends `W` the perturbation only depends on the slices. -/
def DependsOnSlices (P : Perturbation F) (W : F.Ends N ε) : Prop :=
  ∀ k A B t, F.IsConnection A → F.IsConnection B → 0 < ε k * t →
    (∀ y, A ((W.endAt k).map (t, y)) = B ((W.endAt k).map (t, y))) →
      ∀ y, P.toFun A ((W.endAt k).map (t, y)) = P.toFun B ((W.endAt k).map (t, y))

variable {W} (h : P.IsLocalOver fun x => max 0 (W.time x)) (h' : P.DependsOnSlices W)
include h h'

omit [I.Boundaryless] [J.Boundaryless] in
/-- The perturbation at a point of an end does not depend on the connection on other ends. -/
private theorem isCutAt {k : κ} {x : M} (hx : x ∈ W.far k) :
    P.IsCutAt (W.endAt k).map.target (W.cutoff k) x where
  contMDiff := W.contMDiff_cutoff k
  eventually_eq_one := W.cutoff_eventuallyEq_one hx
  exists_isOpen := by
    refine ⟨W.far k, W.isOpen_far k, hx, fun A hA y hy => ?_⟩
    have hp := (W.endAt k).map.map_target hy.1
    have ht := ((W.endAt k).mem_source_map _).1 hp
    rw [← (W.endAt k).map.right_inv hy.1]
    refine h' k _ A _ (hA.smul (W.contMDiff_cutoff k)) hA ht (fun z => ?_) _
    have h1 : (W.endAt k).map (((W.endAt k).map.symm y).1, z) ∈ W.far k := by
      refine ⟨(W.endAt k).map.map_source (((W.endAt k).mem_source_map _).2 ht), ?_⟩
      have h2 := hy.2.out
      rw [← (W.endAt k).map.right_inv hy.1, W.time_map k ht] at h2
      exact h2.trans_eq (W.time_map k (p := (_, z)) ht).symm
    rw [(W.cutoff_eventuallyEq_one h1).eq_of_nhds, Pi.one_apply, one_smul]
  majorant_le {f g} h1 h0 := by
    refine (h _ _ x fun y hy => ?_).le
    have h2 : 3 < W.time x := hx.2
    have h3 : W.time y = W.time x := eq_of_max_eq (three_pos.trans h2) hy
    obtain ⟨l, hl⟩ := W.exists_mem_far (h2.trans_eq h3.symm)
    by_cases hlk : l = k
    · subst hlk
      rw [indicator_of_mem hl.1, h1 y (W.cutoff_eventuallyEq_one hl)]
    · have h4 : y ∉ (W.endAt k).map.target :=
        fun h4 => disjoint_left.1 (W.isEndSystem.disjoint hlk) hl.1 h4
      rw [indicator_of_notMem h4, h0 y (W.cutoff_eventuallyEq_zero hlk hl)]

omit h h' [I.Boundaryless] in
/-- The perturbation at a point may depend on the whole connection. -/
private theorem isCutAt_univ (x : M) : P.IsCutAt univ 1 x where
  contMDiff := contMDiff_const
  eventually_eq_one := .rfl
  exists_isOpen := ⟨univ, isOpen_univ, mem_univ x, fun A _ y _ => by simp⟩
  majorant_le h1 _ := by
    rw [indicator_univ, funext fun y => h1 y .rfl]

variable [Finite κ] [T2Space M] [SigmaCompactSpace M]

/-- **The same perturbation with averages over single slices** of the ends. -/
def endwise : Perturbation F :=
  P.restrict (c := fun x => {k | x ∈ W.far k}) (V := fun S => ⋂ k ∈ S, (W.endAt k).map.target)
    (fun S => by
      have h1 : (fun x => {k | x ∈ W.far k}) ⁻¹' {S} = ⋂ k, {x | x ∈ W.far k ↔ k ∈ S} := by
        ext x
        simp [Set.ext_iff]
      rw [h1]
      refine .iInter fun k => ?_
      by_cases hk : k ∈ S
      · exact (W.isOpen_far k).measurableSet.congr (ext fun x => by simp [hk])
      · exact (W.isOpen_far k).measurableSet.compl.congr (ext fun x => by simp [hk]))
    (fun S => .biInter S.to_countable fun k _ => (W.endAt k).map.open_target.measurableSet)
    fun x => by
      by_cases hx : ∃ k, x ∈ W.far k
      · obtain ⟨k, hk⟩ := hx
        have h1 : {k | x ∈ W.far k} = {k} := by
          refine eq_singleton_iff_unique_mem.2 ⟨hk, fun l hl => ?_⟩
          by_contra hlk
          exact disjoint_left.1 (W.isEndSystem.disjoint hlk) hl.1 hk.1
        simp only [h1, biInter_singleton]
        exact ⟨_, isCutAt h h' hk⟩
      · have h1 : {k | x ∈ W.far k} = ∅ := eq_empty_of_forall_notMem fun k hk => hx ⟨k, hk⟩
        simp only [h1, biInter_empty]
        exact ⟨1, isCutAt_univ x⟩

omit [SigmaCompactSpace M] [J.Boundaryless] in
/-- **On any of the ends** the perturbation with such averages is local over the time. -/
theorem isLocalOver_endwise {η : Type*} {f : η → κ} {s : M → ℝ}
    (hs : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s) :
    (endwise h h').IsLocalOver fun x => max 0 (s x) := by
  intro u v x huv
  refine h _ _ x fun y hy => ?_
  have h0 {z : M} (hz : W.time z ≤ 3) : max 0 (s z) = 0 := by
    refine max_eq_left ?_
    by_cases h1 : z ∈ ⋃ k, (W.toEnd (f k)).toEnd.map.target
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h1
      exact (hs.eq_of_mem hk).trans_le (lateTime_nonpos (by linarith))
    · exact (hs.eq_neg_one z h1).trans_le (by norm_num)
  have hy : max 0 (W.time y) = max 0 (W.time x) := hy
  by_cases hyV : y ∈ ⋂ k ∈ {k | x ∈ W.far k}, (W.endAt k).map.target
  · rw [indicator_of_mem hyV, indicator_of_mem hyV]
    refine huv y ?_
    rcases le_or_gt (W.time x) 3 with h3 | h3
    · exact (h0 ((le_max_right 0 _).trans (hy.trans_le (max_le three_pos.le h3)))).trans
        (h0 h3).symm
    obtain ⟨k, hk⟩ := W.exists_mem_far h3
    have hyk : y ∈ (W.endAt k).map.target := mem_iInter₂.1 hyV k hk
    refine congrArg (max 0) ?_
    by_cases hkf : k ∈ range f
    · obtain ⟨k, rfl⟩ := hkf
      rw [hs.eq_of_mem hyk, hs.eq_of_mem hk.1, eq_of_max_eq (three_pos.trans h3) hy]
    · have h4 {z : M} (hz : z ∈ (W.endAt k).map.target) : s z = -1 := by
        refine hs.eq_neg_one z fun h => ?_
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (W.isEndSystem.disjoint fun h => hkf ⟨j, h⟩) hj hz
      rw [h4 hyk, h4 hk.1]
  · rw [indicator_of_notMem hyV, indicator_of_notMem hyV]

omit [SigmaCompactSpace M] [J.Boundaryless] in
/-- The perturbation with such averages is local over the time. -/
theorem isLocalOver_endwise_time : (endwise h h').IsLocalOver fun x => max 0 (W.time x) := by
  intro f g x hfg
  exact h _ _ x fun y hy => by simp only [indicator, hfg y hy]

end Perturbation

namespace Family.IsCylindricalAfter

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {W} (h : P.IsCylindricalAfter W 0)
include h

omit [I.Boundaryless] [J.Boundaryless] in
theorem dependsOnSlices_fixedTerm : P.fixedTerm.DependsOnSlices W := by
  intro k A B t hA hB ht hAB y
  refine (h.isSliceTermAfter k A hA t y ht).trans
    (Eq.trans ?_ (h.isSliceTermAfter k B hB t y ht).symm)
  refine congrArg (fun a => liftForm ((N k).term.toFun a y)) (funext fun z => ?_)
  exact congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) (hAB z)

omit [I.Boundaryless] [J.Boundaryless] in
theorem dependsOnSlices_localTerm (m : P.Index) : (P.localTerm m).DependsOnSlices W := by
  intro k A B t _ _ ht _ y
  have h1 : (W.endAt k).map (t, y) ∉ (P.localTerm m).support := fun h1 =>
    (h.time_le (P.support_subset m h1)).not_gt (ht.trans_eq (W.time_map k (p := (t, y)) ht).symm)
  rw [(P.localTerm m).eq_zero h1, (P.localTerm m).eq_zero h1]

variable [Finite κ] [T2Space M] [SigmaCompactSpace M]

/-- **The same family with averages over single slices** of the ends. -/
def endwise : Family F Λ :=
  { P with
    fixedTerm := Perturbation.endwise h.isLocalOver h.dependsOnSlices_fixedTerm
    localTerm := fun m =>
      Perturbation.endwise (h.isLocalOver_localTerm m) (h.dependsOnSlices_localTerm m)
    hasCompactDomain := fun m => by
      obtain ⟨L, hL, h1⟩ := P.hasCompactDomain m
      refine ⟨L, hL, fun f g hfg => funext fun x => congrFun (h1 _ _ fun y hy => ?_) x⟩
      simp only [indicator, hfg hy]
    support_subset := P.support_subset }

omit [SigmaCompactSpace M] [J.Boundaryless] in
theorem isCylindricalAfter_endwise : h.endwise.IsCylindricalAfter W 0 where
  isStraight := h.isStraight
  time_le := h.time_le
  isSliceTermAfter := h.isSliceTermAfter
  isLocalOver := Perturbation.isLocalOver_endwise_time h.isLocalOver h.dependsOnSlices_fixedTerm
  isLocalOver_localTerm m := Perturbation.isLocalOver_endwise_time (h.isLocalOver_localTerm m)
    (h.dependsOnSlices_localTerm m)

omit [SigmaCompactSpace M] [J.Boundaryless] in
/-- **On any of the ends** the perturbations of the family are local over the time. -/
theorem isLocalOver_endwise {η : Type*} {f : η → κ} {s : M → ℝ}
    (hs : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s) :
    h.endwise.IsLocalOver fun x => max 0 (s x) :=
  ⟨Perturbation.isLocalOver_endwise h.isLocalOver h.dependsOnSlices_fixedTerm hs, fun m =>
    Perturbation.isLocalOver_endwise (h.isLocalOver_localTerm m) (h.dependsOnSlices_localTerm m) hs⟩

omit [SigmaCompactSpace M] [J.Boundaryless] in
/-- The family with such averages lies in the same sets. -/
theorem isWithin_endwise {C : Set M} (hC : P.IsWithin C) : h.endwise.IsWithin C where
  fixedTerm := ⟨hC.fixedTerm.support_subset, fun hfg _ hx => hC.fixedTerm.eqOn (fun _ hy => by
    simp only [indicator, hfg hy]) hx⟩
  localTerm m := ⟨(hC.localTerm m).support_subset, fun hfg _ hx => (hC.localTerm m).eqOn
    (fun _ hy => by simp only [indicator, hfg hy]) hx⟩

end Family.IsCylindricalAfter

end FurtherProofs.Orbifold
