/-
The far parts of cylindrical ends as parts of cylinders.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndNeck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Joined

/-!
# The far parts of ends

A cylindrical end of a manifold is a part of the whole cylinder.  Let some of the ends run into a
neck, as in `FurtherProofs.Orbifold.LongNeck`.  If the times on the cylinders begin in the
middle of the neck, these are ends in the sense of `FurtherProofs.Orbifold.IsEndFamily`.

## Main definition

* `FurtherProofs.Orbifold.IsEndSystem.farPart`: an end as a part of the cylinder.

## Main result

* `FurtherProofs.Orbifold.IsEndSystem.isEndFamily`: the ends which run into a neck.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold.IsEndSystem

open FurtherProofs.InstantonKnot (translate)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {κ : Type*}
  {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ) (k : κ) {r : ℝ} (hr : 0 < r)

/-- The part of an end after the time `3` as a part of the cylinder, after the time `-r`. -/
def farPart : OpenPartialHomeomorph (ℝ × (Φ k).Slice) M :=
  (translate (Φ k).Slice (-(Φ k).sign * r)).trans (h.neck k hr).right

omit [I.Boundaryless] [J.Boundaryless] in
theorem farPart_apply (p : ℝ × (Φ k).Slice) :
    h.farPart k hr p = (Φ k).map (p.1 + (Φ k).sign * (r + 3), p.2) := by
  show (Φ k).map (p.1 + -(Φ k).sign * r + (Φ k).sign * (2 * r + 3), p.2) = _
  congr 2
  ring

omit [I.Boundaryless] [J.Boundaryless] in
/-- The times on the end and on the cylinder. -/
theorem isNeckHalf_farPart : (Φ k).frame.cylinder.IsNeckHalf T (h.farPart k hr)
    (fun p => r - (Φ k).sign * p.1) (fun x => r - lateTimeOn τ Φ {k} x) r := by
  have h1 := (h.neck k hr).isNeckHalf_right
  have h2 (p : ℝ × (Φ k).Slice) : -(Φ k).sign * (p.1 + -(Φ k).sign * r) =
      r - (Φ k).sign * p.1 := by
    linear_combination r * (Φ k).sign_mul_self
  have h3 (p : ℝ × (Φ k).Slice) : translate (Φ k).Slice (-(Φ k).sign * r) p ∈
      (h.neck k hr).right.source ↔ r - (Φ k).sign * p.1 < 2 * r := by
    rw [h1.source_eq, ← h2]
    rfl
  refine ⟨((((Φ k).frame.isIdentification_translate _).trivial (V := ℝ)).trans
    h1.toIsIdentification.trivial).toIsIdentification, ext fun p => ?_, ext fun x => ?_,
      fun p hp => ?_⟩
  · exact (and_iff_right trivial).trans (h3 p)
  · refine (and_iff_left trivial).trans ?_
    rw [h1.target_eq]
    show -(lateTimeOn τ Φ {k} x - r) < r ↔ r - lateTimeOn τ Φ {k} x < r
    rw [neg_sub]
  · have h4 : -(lateTimeOn τ Φ {k} (h.farPart k hr p) - r) =
      -(Φ k).sign * (p.1 + -(Φ k).sign * r) - r := h1.apply_eq _ ((h2 p).trans_lt hp)
    rw [← neg_sub, h4, h2]

omit [I.Boundaryless] [J.Boundaryless] in
/-- **The ends which run into a neck** are parts of cylinders. -/
theorem isEndFamily {ι : Type*} {a : ι → κ} (ha : Function.Injective a) {s : M → ℝ}
    (hs : IsEndTime (fun i => Φ (a i)) s) :
    IsEndFamily T s (fun i => (Φ (a i)).frame.cylinder) (fun i p => (Φ (a i)).sign * p.1)
      (fun i => h.farPart (a i) hr) (fun i => lateTimeOn τ Φ {a i}) r where
  isNeckHalf i := h.isNeckHalf_farPart (a i) hr
  isNeckTime i := by
    simpa only [neg_sub] using ((h.isNeckTime_lateTimeOn {a i}).sub_const r).neg
  isNeckTime_height i := by
    simpa only [neg_sub] using (((Φ (a i)).frame.isNeckTime_cylinder
      (Φ (a i)).sign_mul_self).sub_const r).neg
  eq_of_pos i x hx := by
    obtain ⟨k, rfl, p, hp, rfl⟩ := h.lateTimeOn_pos_iff.1 hx
    have hp' := ((Φ (a i)).mem_source_map p).2 (by linarith)
    rw [hs.apply_map i p hp', h.lateTimeOn_map (mem_singleton _) hp']
  nonpos_of_pos i j x hij hx := by
    by_contra hx'
    obtain ⟨k, rfl, p, hp, rfl⟩ := h.lateTimeOn_pos_iff.1 hx
    obtain ⟨l, rfl, q, hq, hpq⟩ := h.lateTimeOn_pos_iff.1 (not_le.1 hx')
    refine disjoint_left.1 (h.disjoint (ha.ne hij)) ((Φ (a i)).map.map_source
      (((Φ (a i)).mem_source_map p).2 (by linarith))) ?_
    rw [← hpq]
    exact (Φ (a j)).map.map_source (((Φ (a j)).mem_source_map q).2 (by linarith))
  exists_pos x hx := by
    by_cases hx' : x ∈ ⋃ i, (Φ (a i)).map.target
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
      have hp := (Φ (a i)).map.map_target hi
      refine ⟨i, ?_⟩
      rw [← (Φ (a i)).map.right_inv hi] at hx ⊢
      rwa [h.lateTimeOn_map (mem_singleton _) hp, ← hs.apply_map i _ hp]
    · rw [hs.eq_neg_one x hx'] at hx
      linarith

end FurtherProofs.Orbifold.IsEndSystem
