/-
Four-orbifolds with ends in the place of the vertices of cones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.CutCones

/-!
# Ends in the place of the vertices of cones

A four-orbifold with ends may be a cone near some other points.  Without these points it has further
ends.  They are compact together with the points, and the old and the new times are parts of one
exhaustion.

## Main definitions

* `FurtherProofs.Orbifold.CutCones.region`: the new ends with the vertices.
* `FurtherProofs.Orbifold.CutCones.newTime`: the exhaustion.
* `FurtherProofs.Orbifold.CutCones.ends`: the old and the new ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Function TopologicalSpace
open FurtherProofs.InstantonKnot (translate)

noncomputable section

namespace FurtherProofs.Orbifold.CutCones

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {ι : Type*} {N : ι → SliceDatum J}
  {q : ι → M} {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M} {r : ι → ℝ}
  {O : Opens M} {K : Set M} (d : CutCones I q c r O K) {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

section One

variable {i : ι} (h : F.IsConeAt (N i) (q i) (c i) (r i))
include h

/-- The ends tend to the vertices. -/
theorem tendsto : Tendsto (fun p => (d.map i p : M)) (comap Prod.fst atTop) (𝓝 (q i)) := by
  have h1 : Tendsto (fun p : ℝ × (N i).Slice => (p.1 + (d.start + Real.log (r i)), p.2))
      (comap Prod.fst atTop) (comap Prod.fst atTop) :=
    tendsto_comap_iff.2 (tendsto_atTop_add_const_right _ _ tendsto_comap)
  refine (h.tendsto.comp h1).congr' ?_
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (-1))] with p hp
  exact (d.apply_eq i p hp).symm

/-- The late times are a neighbourhood of the vertex. -/
theorem mem_nhds {a : ℝ} (ha : -1 ≤ a) :
    insert (q i) ((fun p => (d.map i p : M)) '' {p | a < p.1}) ∈ 𝓝 (q i) := by
  refine mem_of_superset (h.mem_nhds (a + (d.start + Real.log (r i)))) (insert_subset_insert ?_)
  rintro _ ⟨p, hp, rfl⟩
  have h1 : a < p.1 - (d.start + Real.log (r i)) := lt_sub_iff_add_lt.2 hp
  refine ⟨(p.1 - (d.start + Real.log (r i)), p.2), h1, ?_⟩
  show (d.map i _ : M) = _
  rw [d.apply_eq i _ (ha.trans_lt h1), sub_add_cancel]

/-- The ends are compact with the vertices. -/
theorem isCompact_insert :
    IsCompact (insert (q i) ((fun p => (d.map i p : M)) '' {p | 0 ≤ p.1})) :=
  isCompact_insert_image_of_tendsto (continuous_subtype_val.comp_continuousOn
    ((d.map i).continuousOn.mono fun p (hp : 0 ≤ p.1) => by
      rw [d.source_eq]
      exact neg_one_lt_zero.trans_le hp)) (d.tendsto h)

end One

/-- The ends with their vertices. -/
def region : Set M := ⋃ i, insert (q i) ((fun p => (d.map i p : M)) '' {p | 0 ≤ p.1})

/-- The new ends are compact with the vertices. -/
theorem isCompact_region [Finite ι] (h : ∀ i, F.IsConeAt (N i) (q i) (c i) (r i)) :
    IsCompact d.region :=
  isCompact_iUnion fun i => d.isCompact_insert (h i)

/-- The new ends with the vertices are a neighbourhood of these. -/
theorem region_mem_nhds {i : ι} (h : F.IsConeAt (N i) (q i) (c i) (r i)) :
    d.region ∈ 𝓝 (q i) := by
  filter_upwards [d.mem_nhds h (a := 0) (by norm_num)] with x hx
  exact mem_iUnion.2 ⟨i, hx.imp id fun ⟨p, (hp : 0 < p.1), hpx⟩ => ⟨p, hp.le, hpx⟩⟩

/-- The new ends lie in the given set. -/
theorem region_subset (hK : ∀ i, q i ∈ K) : d.region ⊆ K := iUnion_subset fun i =>
  insert_subset (hK i) (image_subset_iff.2 fun p hp => d.mem i p (neg_one_lt_zero.trans_le hp))

/-- The part of the orbifold which belongs to the ends. -/
theorem mem_region_iff (hO : ∀ x, x ∈ O ↔ ∀ i, x ≠ q i) (y : O) :
    (y : M) ∈ d.region ↔ 0 ≤ d.time y := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨i, hi | ⟨p, hp, hpy⟩⟩ := mem_iUnion.1 hy
    · exact absurd hi ((hO y).1 y.2 i)
    · rw [← Subtype.ext hpy, d.time_map i p hp]
      exact hp
  · obtain ⟨i, p, hp, rfl⟩ := d.exists_map_eq y hy
    exact mem_iUnion.2 ⟨i, .inr ⟨p, hp, rfl⟩⟩

variable {κ : Type*} {N' : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N' ε)

/-- The time on the old and on the new ends. -/
def newTime (y : O) : ℝ := (1 - d.cutoff y) * W.time y + d.cutoff y * (d.time y - 1)

variable (hO : ∀ x, x ∈ O ↔ ∀ i, x ≠ q i) (hq : ∀ i, q i ∈ K) (hK : ∀ x ∈ K, W.time x ≤ 0)

include hO hq hK in
/-- On the new ends the old time is not positive. -/
theorem time_nonpos {y : O} (hy : 0 ≤ d.time y) : W.time y ≤ 0 :=
  hK _ (d.region_subset hq ((d.mem_region_iff hO y).2 hy))

include hO hq hK in
/-- Off the new ends the time is the old one. -/
theorem newTime_eq_or (y : O) :
    d.newTime W y = W.time y ∨ W.time y ≤ 0 ∧ d.newTime W y ≤ d.cutoff y * (d.time y - 1) := by
  rcases le_total (d.time y) (1 / 3) with hy | hy
  · rw [newTime, d.cutoff_eq_zero hy, sub_zero, one_mul, zero_mul, add_zero]
    exact .inl rfl
  · have h1 := d.time_nonpos W hO hq hK (y := y) (by linarith)
    exact .inr ⟨h1, add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) h1)⟩

/-- Late on the new ends the new time is that of the cylinder. -/
theorem newTime_eq {y : O} (hy : 2 / 3 ≤ d.time y) : d.newTime W y = d.time y - 1 := by
  rw [newTime, d.cutoff_eq_one hy, sub_self, zero_mul, zero_add, one_mul]

include hO hq hK in
/-- On the old ends the time does not change. -/
theorem newTime_eq_time {y : O} (hy : 0 < W.time y) : d.newTime W y = W.time y :=
  (d.newTime_eq_or W hO hq hK y).resolve_right fun h => hy.not_ge h.1

include hO hq hK in
/-- The new time is positive on the ends. -/
theorem newTime_pos_iff (y : O) : 0 < d.newTime W y ↔ 0 < W.time y ∨ 1 < d.time y := by
  refine ⟨fun hy => ?_, ?_⟩
  · rcases d.newTime_eq_or W hO hq hK y with h | ⟨-, h⟩
    · exact .inl (h ▸ hy)
    · refine .inr (sub_pos.1 ?_)
      exact pos_of_mul_pos_right (hy.trans_le h) (Real.smoothTransition.nonneg _)
  · rintro (hy | hy)
    · rwa [d.newTime_eq_time W hO hq hK hy]
    · rw [d.newTime_eq W (by linarith)]
      exact sub_pos.2 hy

/-- The new time is smooth. -/
theorem isSmoothFunction_newTime {j : OpenPartialHomeomorph O M}
    (hj : ∀ y, j y = y) (hjs : j.source = univ) : IsSmoothFunction I (d.newTime W) := by
  have h1 : IsSmoothFunction I fun y : O => W.time y := isSmoothFunction_iff.2 fun y => by
    have h2 := (F.toMetricBundle.isIdentification_onPart (j := j) fun y _ =>
      hj y).toIsIdentification.isSmoothFunctionAt_comp_iff (f := W.time) (x := y)
        (hjs ▸ mem_univ y)
    refine (h2.2 (W.isEndSystem.contMDiff.isSmoothFunctionAt _)).congr_of_eventuallyEq
      (.of_forall fun z => ?_)
    rw [Function.comp_apply, hj]
  exact ((contMDiff_const.sub d.isSmoothFunction_cutoff).mul h1).add
    (d.isSmoothFunction_cutoff.mul (d.isSmoothFunction_time.sub contMDiff_const))

include hO hq hK in
/-- The new time is an exhaustion. -/
theorem isCompact_newTime_le [Finite ι] {j : OpenPartialHomeomorph O M}
    (hj : ∀ y, j y = y) (hjs : j.source = univ)
    (h : ∀ i, F.IsConeAt (N i) (q i) (c i) (r i)) (R : ℝ) : IsCompact {y | d.newTime W y ≤ R} := by
  set R' := max R 0
  have hR : R ≤ R' := le_max_left _ _
  have hR0 : 0 ≤ R' := le_max_right _ _
  have h1 (i : ι) := d.mem_nhds (h i) (a := R' + 1) (by linarith)
  set V : ι → Set M := fun i => insert (q i) ((fun p => (d.map i p : M)) '' {p | R' + 1 < p.1})
  have h2 : IsCompact ({x | W.time x ≤ R'} \ ⋃ i, interior (V i)) :=
    (W.isEndSystem.isCompact_le R').diff (isOpen_iUnion fun i => isOpen_interior)
  refine ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff fun x hx =>
    ⟨⟨x, (hO x).2 fun i hi => hx.2 (mem_iUnion.2
      ⟨i, hi ▸ mem_interior_iff_mem_nhds.2 (h1 i)⟩)⟩, rfl⟩).2 h2).of_isClosed_subset
        (isClosed_le (d.isSmoothFunction_newTime W hj hjs).continuous continuous_const)
          fun y (hy : d.newTime W y ≤ R) => ⟨?_, fun hyV => ?_⟩
  · show W.time y ≤ R'
    rcases d.newTime_eq_or W hO hq hK y with h3 | ⟨h3, -⟩
    · exact h3 ▸ hy.trans hR
    · exact h3.trans hR0
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hyV
    rcases interior_subset hi with hi | ⟨p, hp, hpy⟩
    · exact (hO y).1 y.2 i hi
    · have hp' : R' + 1 < p.1 := hp
      rw [← Subtype.ext hpy, d.newTime_eq W (by rw [d.time_map i p (by linarith)]; linarith),
        d.time_map i p (by linarith)] at hy
      linarith

variable {T' : MetricFrame I O 4} {F' : QuaternionBundle T'}

/-- A new end. -/
def newEnd {i : ι} {hs : IsOpen {p : ℝ × (N i).Slice | 1 < p.1}}
    (h : (N i).bundle.cylinder.toMetricBundle.IsIdentification F'.toMetricBundle
      ((d.map i).restrOpen _ hs)) : F'.EndAt (N i) 1 where
  map := (translate (N i).Slice 1).trans ((d.map i).restrOpen _ hs)
  mem_source_map p := by
    refine ⟨fun hp => ?_, fun hp => ⟨mem_univ _, ?_, ?_⟩⟩
    · have h1 : 1 < p.1 + 1 := hp.2.2
      linarith
    · rw [d.source_eq]
      show -1 < p.1 + 1
      linarith
    · show 1 < p.1 + 1
      linarith
  isIdentification := ((N i).bundle.toMetricBundle.isIdentification_translate 1).trans h

variable {j : OpenPartialHomeomorph O M} (hj : ∀ y, j y = y) (hjs : j.source = univ)
  (hjt : j.target = O) (hC : IsClosed d.region)
  (h : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.trans (.ofSet _ hC.isOpen_compl)))

include hO hq hK in
/-- The old ends lie in the part of the orbifold. -/
theorem mem_of_time_pos {x : M} (hx : 0 < W.time x) : x ∈ O :=
  (hO x).2 fun i hi => hx.not_ge (hi ▸ hK _ (hq i))

include hO hq hK hjt h in
/-- An old end. -/
def oldEnd (k : κ) : F'.EndAt (N' k) (ε k) where
  map := (W.endAt k).map.trans j.symm
  mem_source_map p := by
    refine ⟨fun hp => ((W.endAt k).mem_source_map p).1 hp.1, fun hp => ?_⟩
    have h1 := ((W.endAt k).mem_source_map p).2 hp
    refine ⟨h1, ?_⟩
    rw [j.symm_source, mem_preimage, hjt]
    exact mem_of_time_pos W hO hq hK (hp.trans_eq (W.isEndSystem.apply_map k p h1).symm)
  isIdentification := by
    refine ((W.endAt k).isIdentification.trans h.symm).of_eqOnSource ⟨ext fun p =>
      ⟨fun hp => ⟨hp.1, ?_⟩, fun hp => ⟨hp.1, hp.2.2⟩⟩, fun _ _ => rfl⟩
    have h1 : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp.1
    have h2 := ((W.endAt k).mem_source_map p).1 hp.1
    exact ⟨fun h3 => (h1 ▸ h2).not_ge (hK _ (d.region_subset hq h3)), hp.2⟩

variable [Finite ι] (hF : ∀ i, F.IsConeAt (N i) (q i) (c i) (r i))
  {hs : ∀ i, IsOpen {p : ℝ × (N i).Slice | 1 < p.1}}
  (hN : ∀ i, (N i).bundle.cylinder.toMetricBundle.IsIdentification F'.toMetricBundle
    ((d.map i).restrOpen _ (hs i)))

/-- **The old and the new ends.** -/
def ends : F'.Ends (Sum.elim N' N) (Sum.elim ε fun _ => 1) where
  endAt
    | .inl k => d.oldEnd W hO hq hK hjt hC h k
    | .inr i => d.newEnd (hN i)
  sign_mul_self
    | .inl k => W.sign_mul_self k
    | .inr _ => one_mul 1
  time := d.newTime W
  isEndSystem := by
    have hjr {x : M} (hx : x ∈ O) : (j.symm x : M) = x :=
      (hj _).symm.trans (j.right_inv (hjt.ge hx))
    have hmap (k : κ) (p : ℝ × (N' k).Slice) (hp : p ∈ (W.endAt k).map.source) :
        W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp
    have hpos (k : κ) (p : ℝ × (N' k).Slice) (hp : p ∈ (W.endAt k).map.source) :
        0 < W.time ((W.endAt k).map p) :=
      hmap k p hp ▸ ((W.endAt k).mem_source_map p).1 hp
    have hold (k : κ) {y : O} (hy : y ∈ (d.oldEnd W hO hq hK hjt hC h k).map.target) :
        (y : M) ∈ (W.endAt k).map.target := by
      obtain ⟨p, hp, rfl⟩ := (d.oldEnd W hO hq hK hjt hC h k).map.image_source_eq_target.ge hy
      have h1 := hjr (mem_of_time_pos W hO hq hK (hpos k p hp.1))
      exact h1.symm ▸ (W.endAt k).map.map_source hp.1
    have hnew (i : ι) {y : O} (hy : y ∈ (d.newEnd (hN i)).map.target) :
        y ∈ (d.map i).target ∧ 1 < d.time y := by
      obtain ⟨p, hp, rfl⟩ := (d.newEnd (hN i)).map.image_source_eq_target.ge hy
      have hp' : 1 < p.1 + 1 := hp.2.2
      refine ⟨(d.map i).map_source hp.2.1, ?_⟩
      show 1 < d.time (d.map i (p.1 + 1, p.2))
      rwa [d.time_map i (p.1 + 1, p.2) (by linarith)]
    have hW (k : κ) {x : M} (hx : x ∈ (W.endAt k).map.target) : 0 < W.time x := by
      obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.ge hx
      exact hpos k p hp
    refine ⟨d.isSmoothFunction_newTime W hj hjs, d.isCompact_newTime_le W hO hq hK hj hjs hF, ?_,
      ?_, ?_⟩
    · rintro (k | i) p hp
      · have hp' : p ∈ (W.endAt k).map.source := hp.1
        have h1 := hpos k p hp'
        have h2 := hjr (mem_of_time_pos W hO hq hK h1)
        show d.newTime W (j.symm ((W.endAt k).map p)) = ε k * p.1
        rw [d.newTime_eq_time W hO hq hK (by rwa [h2]), h2, hmap k p hp']
      · have hp' : 1 < p.1 + 1 := hp.2.2
        show d.newTime W (d.map i (p.1 + 1, p.2)) = 1 * p.1
        have h1 := d.time_map i (p.1 + 1, p.2) (by linarith)
        rw [d.newTime_eq W (by rw [h1]; linarith), h1, one_mul, add_sub_cancel_right]
    · ext y
      rw [mem_ofPred_eq, d.newTime_pos_iff W hO hq hK, mem_iUnion]
      refine ⟨fun ⟨k, hy⟩ => ?_, fun hy => ?_⟩
      · rcases k with k | i
        · exact .inl (hW k (hold k hy))
        · exact .inr (hnew i hy).2
      · rcases hy with hy | hy
        · obtain ⟨k, p, hp, hpy⟩ := W.isEndSystem.exists_map_eq hy
          refine ⟨.inl k, ?_⟩
          have h1 := (d.oldEnd W hO hq hK hjt hC h k).map.map_source
            (((d.oldEnd W hO hq hK hjt hC h k).mem_source_map p).2
              (((W.endAt k).mem_source_map p).1 hp))
          have h2 : (d.oldEnd W hO hq hK hjt hC h k).map p = y := by
            show j.symm ((W.endAt k).map p) = y
            rw [show (W.endAt k).map p = y from hpy, ← hj, j.left_inv (hjs ▸ mem_univ y)]
          exact h2 ▸ h1
        · obtain ⟨i, p, hp, rfl⟩ := d.exists_map_eq y (by linarith)
          rw [d.time_map i p hp] at hy
          refine ⟨.inr i, ?_⟩
          have h1 := (d.newEnd (hN i)).map.map_source
            (((d.newEnd (hN i)).mem_source_map (p.1 - 1, p.2)).2 (by simpa using hy))
          have h2 : (d.newEnd (hN i)).map (p.1 - 1, p.2) = d.map i p := by
            show d.map i (p.1 - 1 + 1, p.2) = d.map i p
            rw [sub_add_cancel]
          exact h2 ▸ h1
    · rintro (k | i) (l | m) hkl
      · exact disjoint_left.2 fun y hy hy' => disjoint_left.1
          (W.isEndSystem.disjoint fun h => hkl (congrArg _ h)) (hold k hy) (hold l hy')
      · exact disjoint_left.2 fun y hy hy' => (hW k (hold k hy)).not_ge
          (d.time_nonpos W hO hq hK (zero_le_one.trans (hnew m hy').2.le))
      · exact disjoint_left.2 fun y hy hy' => (hW l (hold l hy')).not_ge
          (d.time_nonpos W hO hq hK (zero_le_one.trans (hnew i hy).2.le))
      · exact disjoint_left.2 fun y hy hy' => disjoint_left.1
          (d.disjoint fun h => hkl (congrArg _ h)) (hnew i hy).1 (hnew m hy').1

end FurtherProofs.Orbifold.CutCones
