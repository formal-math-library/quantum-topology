/-
Connections on pieces of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndNeck

/-!
# Connections on pieces of a manifold

A connection may have a bounded transform on a set, where the gauge transformation need not extend
to the manifold.  A slab is a piece of a four-manifold which is a piece of a cylinder, so that the
manifold can be cut there.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBoundedOn F S A K`: bounded transforms on `S`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSlab F F' σ j`: slabs.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.piece W k s`: the times `s` of an end.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.slabTime W k t`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.slabMap W k t`: the slab at the time `t`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBoundedOn.mono`: smaller sets.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isOpen_piece`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isClosed_piece`: open and closed pieces.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isSlab`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.setOf_slabTime`: slabs on the ends.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (lateTime_of_ge lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Bounded

variable {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {S S' : Set M}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

variable (F) in
/-- On the set `S` the connection `A` has a transform which is bounded by `K`. -/
def IsBoundedOn (S : Set M) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (K : ℝ) : Prop :=
  ∃ u : M → ℍ[ℝ], ∀ x ∈ S, (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ ‖F.gaugeTransform u A x‖ ≤ K

/-- Smaller sets and larger bounds. -/
theorem IsBoundedOn.mono {K K' : ℝ} (h : F.IsBoundedOn S A K) (hS : S' ⊆ S) (hK : K ≤ K') :
    F.IsBoundedOn S' A K' :=
  h.imp fun _ hu x hx => (hu x (hS hx)).imp_right fun h => h.trans hK

end Bounded

variable {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- Where the function `σ` is between `-1` and `3` it is the time of a piece of the cylinder. -/
structure IsSlab (F : QuaternionBundle T) {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] {T' : MetricFrame J N 3} (F' : QuaternionBundle T') (σ : M → ℝ)
    (j : OpenPartialHomeomorph (ℝ × N) M) : Prop where
  isNeckTime : T.IsNeckTime σ
  isIdentification : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j
  apply_eq {p : ℝ × N} : p.1 ∈ Ioo (-1) 3 → p ∈ j.source ∧ σ (j p) = p.1
  exists_eq {x : M} : σ x ∈ Ioo (-1) 3 → ∃ p ∈ j.source, p.1 = σ x ∧ j p = x

namespace Ends

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) (k : κ)

/-- The end `k` at the times in `s`. -/
def piece (s : Set ℝ) : Set M := (W.endAt k).map.target ∩ W.time ⁻¹' s

theorem isOpen_piece {s : Set ℝ} (hs : IsOpen s) : IsOpen (W.piece k s) :=
  (W.endAt k).map.open_target.inter (hs.preimage W.isEndSystem.contMDiff.continuous)

/-- The function whose values between `-1` and `3` are the times on the end `k` between `t - 2` and
`t + 2`, up to the sign. -/
def slabTime (t : ℝ) (x : M) : ℝ :=
  ε k * (lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} x + 3 - t) + 1

/-- The cylinder as the end `k`, where the time `1` is the time `t` of the end. -/
def slabMap (t : ℝ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M :=
  (translate (N k).Slice (ε k * t - 1)).trans (W.endAt k).map

variable {W k} {t : ℝ}

private theorem time_map {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
    W.time ((W.endAt k).map p) = ε k * p.1 :=
  W.isEndSystem.apply_map k p (((W.endAt k).mem_source_map p).2 hp)

/-- The points of a piece. -/
theorem mem_piece_iff {s : Set ℝ} (hs : s ⊆ Ioi 0) {x : M} :
    x ∈ W.piece k s ↔ ∃ p : ℝ × (N k).Slice, ε k * p.1 ∈ s ∧ (W.endAt k).map p = x := by
  constructor
  · rintro ⟨hx, hx'⟩
    refine ⟨(W.endAt k).map.symm x, ?_, (W.endAt k).map.right_inv hx⟩
    rwa [← (W.endAt k).map.right_inv hx, mem_preimage,
      time_map (((W.endAt k).mem_source_map _).1 ((W.endAt k).map.map_target hx))] at hx'
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(W.endAt k).map.map_source (((W.endAt k).mem_source_map p).2 (hs hp)),
      by rwa [mem_preimage, time_map (hs hp)]⟩

/-- The time on an end, started later. -/
theorem lateTimeOn_map {p : ℝ × (N k).Slice} (hp : 3 < ε k * p.1) :
    lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} ((W.endAt k).map p) = ε k * p.1 - 3 :=
  (W.isEndSystem.lateTimeOn_map (S := {k}) rfl
    (((W.endAt k).mem_source_map p).2 (by linarith))).trans
      ((lateTime_of_ge (show 2 ≤ ε k * p.1 - 1 by linarith)).trans (by ring))

/-- The late part of an end. -/
theorem lt_lateTimeOn_iff {c : ℝ} (hc : 0 ≤ c) {x : M} :
    c < lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} x ↔ x ∈ W.piece k (Ioi (c + 3)) := by
  rw [mem_piece_iff fun r hr => (show (0 : ℝ) < r by linarith [mem_Ioi.1 hr])]
  constructor
  · intro hx
    obtain ⟨l, rfl, p, hp, rfl⟩ := W.isEndSystem.lateTimeOn_pos_iff.1 (hc.trans_lt hx)
    have h1 : c < ε l * p.1 - 3 := hx.trans_eq (lateTimeOn_map hp)
    exact ⟨p, by rw [mem_Ioi]; linarith, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    rw [lateTimeOn_map (by linarith [mem_Ioi.1 hp])]
    linarith [mem_Ioi.1 hp]

/-- The late part of an end, with its first time. -/
theorem le_lateTimeOn_iff {c : ℝ} (hc : 0 < c) {x : M} :
    c ≤ lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} x ↔ x ∈ W.piece k (Ici (c + 3)) := by
  rw [mem_piece_iff fun r hr => (show (0 : ℝ) < r by linarith [mem_Ici.1 hr])]
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := (mem_piece_iff fun r hr => (show 0 < r by linarith [mem_Ioi.1 hr])).1
      ((lt_lateTimeOn_iff le_rfl).1 (hc.trans_le hx))
    rw [lateTimeOn_map (by linarith [mem_Ioi.1 hp])] at hx
    exact ⟨p, by rw [mem_Ici]; linarith, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    rw [lateTimeOn_map (by linarith [mem_Ici.1 hp])]
    linarith [mem_Ici.1 hp]

/-- The late part of an end is closed. -/
theorem isClosed_piece {s : ℝ} (hs : 3 < s) : IsClosed (W.piece k (Ici s)) := by
  have h : W.piece k (Ici s) =
      {x | s - 3 ≤ lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} x} := ext fun x => by
    rw [mem_ofPred_eq, le_lateTimeOn_iff (by linarith), sub_add_cancel]
  exact h ▸ isClosed_le continuous_const
    (W.isEndSystem.isNeckTime_lateTimeOn {k}).contMDiff.continuous

/-- The time of a slab on the end. -/
theorem slabTime_map {p : ℝ × (N k).Slice} (hp : 3 < ε k * p.1) :
    W.slabTime k t ((W.endAt k).map p) = p.1 - (ε k * t - 1) := by
  rw [slabTime, lateTimeOn_map hp]
  linear_combination p.1 * W.sign_mul_self k

private theorem mul_mem_iff {ε r : ℝ} (hε : ε * ε = 1) :
    r - (ε * t - 1) ∈ Ioo (-1) 3 ↔ ε * r ∈ Ioo (t - 2) (t + 2) := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;>
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The points of a slab. -/
theorem slabTime_mem_iff (ht : 6 ≤ t) {x : M} :
    W.slabTime k t x ∈ Ioo (-1) 3 ↔ x ∈ W.piece k (Ioo (t - 2) (t + 2)) := by
  have h0 : Ioo (t - 2) (t + 2) ⊆ Ioi 0 := fun r hr => (show 0 < r by linarith [hr.1])
  have h1 {p : ℝ × (N k).Slice} (hp : 3 < ε k * p.1) :
      W.slabTime k t ((W.endAt k).map p) ∈ Ioo (-1) 3 ↔ ε k * p.1 ∈ Ioo (t - 2) (t + 2) := by
    rw [slabTime_map hp, mul_mem_iff (W.sign_mul_self k)]
  rw [mem_piece_iff h0]
  constructor
  · intro h
    have h2 : t - 5 < lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} x := by
      rw [slabTime] at h
      rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hε | hε <;> rw [hε] at h <;>
        linarith [h.1, h.2]
    rw [lt_lateTimeOn_iff (by linarith), mem_piece_iff fun r hr =>
      (show 0 < r by linarith [mem_Ioi.1 hr])] at h2
    obtain ⟨p, hp, rfl⟩ := h2
    exact ⟨p, (h1 (by linarith [mem_Ioi.1 hp])).1 h, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (h1 (by linarith [hp.1])).2 hp

/-- The points before and after a slab. -/
theorem setOf_slabTime (ht : 6 ≤ t) :
    ({x | W.slabTime k t x < 3} = (W.piece k (Ici (t + 2)))ᶜ ∧
      {x | -1 < W.slabTime k t x} = W.piece k (Ioi (t - 2))) ∨
    ({x | -1 < W.slabTime k t x} = (W.piece k (Ici (t + 2)))ᶜ ∧
      {x | W.slabTime k t x < 3} = W.piece k (Ioi (t - 2))) := by
  have h1 (x : M) : lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} x < t - 1 ↔
      x ∈ (W.piece k (Ici (t + 2)))ᶜ := by
    rw [mem_compl_iff, show t + 2 = t - 1 + 3 by ring, ← le_lateTimeOn_iff (by linarith), not_le]
  have h2 (x : M) : t - 5 < lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} x ↔
      x ∈ W.piece k (Ioi (t - 2)) := by
    rw [lt_lateTimeOn_iff (show 0 ≤ t - 5 by linarith), show t - 5 + 3 = t - 2 by ring]
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hε | hε
  · refine .inl ⟨ext fun x => .trans ?_ (h1 x), ext fun x => .trans ?_ (h2 x)⟩ <;>
      rw [mem_ofPred_eq, slabTime, hε] <;> constructor <;> intro h <;> linarith
  · refine .inr ⟨ext fun x => .trans ?_ (h1 x), ext fun x => .trans ?_ (h2 x)⟩ <;>
      rw [mem_ofPred_eq, slabTime, hε] <;> constructor <;> intro h <;> linarith

/-- **Slabs on the ends.** -/
theorem isSlab (ht : 6 ≤ t) : F.IsSlab (N k).bundle (W.slabTime k t) (W.slabMap k t) where
  isNeckTime := by
    have h := W.isEndSystem.isNeckTime_lateTimeOn {k}
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hε | hε
    · convert h.sub_const (t - 4) using 2 with x
      rw [slabTime, hε]
      simp only [toEnd]
      ring
    · convert (h.sub_const (t - 2)).neg using 2 with x
      rw [slabTime, hε]
      simp only [toEnd]
      ring
  isIdentification := ((N k).bundle.isIdentification_translate _).trans (W.endAt k).isIdentification
  apply_eq {p} hp := by
    have h1 : ε k * (p.1 + (ε k * t - 1)) ∈ Ioo (t - 2) (t + 2) :=
      (mul_mem_iff (W.sign_mul_self k)).1 (by rwa [add_sub_cancel_right])
    exact ⟨⟨mem_univ _, ((W.endAt k).mem_source_map _).2
      (show 0 < ε k * (p.1 + (ε k * t - 1)) by linarith [h1.1])⟩,
      (slabTime_map (p := (p.1 + (ε k * t - 1), p.2)) (by linarith [h1.1])).trans
        (add_sub_cancel_right _ _)⟩
  exists_eq {x} hx := by
    obtain ⟨p, hp, rfl⟩ := (mem_piece_iff fun r hr => (show 0 < r by linarith [hr.1])).1
      ((slabTime_mem_iff ht).1 hx)
    have h1 : (p.1 - (ε k * t - 1) + (ε k * t - 1), p.2) = p := by rw [sub_add_cancel]
    refine ⟨(p.1 - (ε k * t - 1), p.2), ⟨mem_univ _, ?_⟩,
      (slabTime_map (by linarith [hp.1])).symm, congrArg (W.endAt k).map h1⟩
    exact ((W.endAt k).mem_source_map _).2
      (show 0 < ε k * (p.1 - (ε k * t - 1) + (ε k * t - 1)) by linarith [hp.1])

end Ends

end FurtherProofs.InstantonKnot.QuaternionBundle
