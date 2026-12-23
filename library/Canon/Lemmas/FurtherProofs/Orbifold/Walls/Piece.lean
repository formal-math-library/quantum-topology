/-
The parts of a four-orbifold between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Open
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.EndPlace

/-!
# Pieces between walls

The part of a four-orbifold between disjoint walls has metrics for which the walls are its ends.

## Main definition

* `FurtherProofs.Orbifold.IsPiece w W`: the part between walls, which are its ends.

## Main result

* `FurtherProofs.Orbifold.IsPiece.exists_map_eq`: the points near a wall are points of the end.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {r : ℝ}

/-- The bundle `F₁` on the open part `O` of a four-orbifold with the bundle `F` has the disjoint
walls `w k` as its ends.  The part lies on the side of the wall which the sign `ε k` of the times
tells.  Off the ends it is the given bundle with the metrics of the walls. -/
structure IsPiece (w : ∀ k, Wall F (N k) r) {O : Opens M} {T₁ : MetricFrame I O 4}
    {F₁ : QuaternionBundle T₁} (W : F₁.Ends N ε) : Prop where
  mem_iff {x : M} : x ∈ O ↔ ∀ k, ε k * (w k).place x < r + 3
  disjoint_core : Pairwise (onFun Disjoint fun k => (w k).core)
  /-- Each wall lies on the inner side of the others. -/
  place_le {k l : κ} {x : M} : k ≠ l → x ∈ (w k).core → ε l * (w l).place x ≤ -(r + 4)
  coe_map (k : κ) (p : ℝ × (N k).Slice) : 0 < ε k * p.1 →
    ((W.endAt k).map p : M) = (w k).map (ε k * endPlace r (ε k * p.1), p.2)
  exists_isIdentification : ∃ (G : T.Stretch) (j : OpenPartialHomeomorph O M),
    (∀ k, ∀ x ∈ (w k).core, G.toFun x = (w k).metric.toFun x) ∧
      (∀ x, (∀ k, x ∉ (w k).core) → G.toFun x = 1) ∧
        j.source = {x : O | ∀ k, ε k * (w k).place x < r + 1} ∧ (∀ x ∈ j.source, j x = x) ∧
          F₁.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle j

/-- The points near a wall, at the times of an end. -/
theorem Wall.sign_mul_mem_source {N : SliceDatum J} (w : Wall F N r) (hr : 0 ≤ r) {ε : ℝ}
    (hε : ε * ε = 1) {t : ℝ} (ht : 0 < t) (y : N.Slice) :
    (ε * endPlace r t, y) ∈ w.map.source := by
  have h1 := neg_lt_endPlace hr ht
  have h2 := endPlace_mem hr (show -1 < t by linarith)
  rw [w.source_eq]
  refine ⟨?_, mem_univ _⟩
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> constructor <;> linarith [h2.2]

namespace IsPiece

variable {w : ∀ k, Wall F (N k) r} {O : Opens M} {T₁ : MetricFrame I O 4} {F₁ : QuaternionBundle T₁}
  {W : F₁.Ends N ε} (h : IsPiece w W) (k : κ)
include h

/-- The points of the end. -/
theorem coe_map_sign_mul {t : ℝ} (ht : 0 < t) (y : (N k).Slice) :
    ((W.endAt k).map (ε k * t, y) : M) = (w k).map (ε k * endPlace r t, y) := by
  have h1 : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  rw [h.coe_map k _ (by rwa [h1]), h1]

variable (hr : 0 ≤ r)
include hr

/-- The places of the points of the end. -/
theorem place_map {t : ℝ} (ht : 0 < t) (y : (N k).Slice) :
    ε k * (w k).place ((W.endAt k).map (ε k * t, y)) = endPlace r t := by
  rw [h.coe_map_sign_mul k ht, (w k).place_map ((w k).sign_mul_mem_source hr (W.sign_mul_self k)
    ht y), ← mul_assoc, W.sign_mul_self, one_mul]

/-- The points of the end lie in the core of the wall. -/
theorem mem_core {x : O} (hx : x ∈ (W.endAt k).map.target) : (x : M) ∈ (w k).core := by
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (W.endAt k).map.source, (W.endAt k).map p = x :=
    ⟨_, (W.endAt k).map.map_target hx, (W.endAt k).map.right_inv hx⟩
  rw [(W.endAt k).mem_source_map] at hp
  exact (w k).target_subset (h.coe_map k p hp ▸ (w k).map.map_source
    ((w k).sign_mul_mem_source hr (W.sign_mul_self k) hp p.2))

/-- **The points near a wall** are points of the end. -/
theorem exists_map_eq {x : O} (hx : -(r + 3) < ε k * (w k).place x) :
    ∃ t, 0 < t ∧ ∃ y, (W.endAt k).map (ε k * t, y) = x := by
  have h1 := h.mem_iff.1 x.2 k
  obtain ⟨t, ht, h2⟩ := exists_endPlace_eq hr hx h1
  have h3 : (x : M) ∈ (w k).map.target := (w k).mem_target_iff.2 <| by
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h3 | h3 <;> rw [h3] at hx h1 <;>
      rw [abs_lt] <;> constructor <;> linarith
  obtain ⟨p, hp, h4⟩ : ∃ p ∈ (w k).map.source, (w k).map p = x :=
    ⟨_, (w k).map.map_target h3, (w k).map.right_inv h3⟩
  refine ⟨t, ht, p.2, Subtype.ext ?_⟩
  rw [h.coe_map_sign_mul k ht, h2, ← mul_assoc, W.sign_mul_self, one_mul, ← h4,
    (w k).place_map hp]

/-- The part which the end takes. -/
theorem mem_target_iff {x : O} :
    x ∈ (W.endAt k).map.target ↔ -(r + 3) < ε k * (w k).place x := by
  have h1 (t : ℝ) (y : (N k).Slice) : (ε k * t, y) ∈ (W.endAt k).map.source ↔ 0 < t := by
    rw [(W.endAt k).mem_source_map, ← mul_assoc, W.sign_mul_self, one_mul]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (W.endAt k).map.source, (W.endAt k).map p = x :=
      ⟨_, (W.endAt k).map.map_target hx, (W.endAt k).map.right_inv hx⟩
    have h2 : p = (ε k * (ε k * p.1), p.2) := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    rw [h2, h1] at hp
    rw [h2, h.place_map k hr hp]
    exact neg_lt_endPlace hr hp
  · obtain ⟨t, ht, y, rfl⟩ := h.exists_map_eq k hr hx
    exact (W.endAt k).map.map_source ((h1 t y).2 ht)

end IsPiece

end FurtherProofs.Orbifold
