/-
Moves on the ends of the manifold over an orbifold, and the connections which they carry.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Ends

/-!
# Moves on ends

The moves of the manifold over an orbifold with cylindrical ends keep the time on the ends, and they
carry the gauge transforms of a connection to those of the connection which they carry.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.gaugeTransform_along_eq`: transforms of connections.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBelow.exists_move_map`: points of the ends.
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {m : Move I M}

/-- **Moves carry transforms of connections to transforms** at matched points. -/
theorem gaugeTransform_along_eq [I.Boundaryless] {n : ℕ} {T : MetricFrame I M n}
    {F : QuaternionBundle T} {A B : Cover I M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {h : Cover I M → ℍ[ℝ]} {y : Cover I M} (hy : IsMatched m y)
    (hh : F.cover.IsDiffAt h (move m y)) (hB : B y = A (move m y)) :
    F.onCover.gaugeTransform (F.along m h) B y = F.onCover.gaugeTransform h A (move m y) := by
  ext i : 1
  have h1 : F.onCover.deriv i (F.along m h) y = F.onCover.deriv i h (move m y) :=
    F.deriv_along hy hh i
  simp only [InstantonKnot.QuaternionBundle.gaugeTransform_apply, F.along_eq hy, h1, hB]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} [∀ k, CompactSpace (Cover J (N k).Slice)] {ε : κ → ℝ} {W : F.Ends N ε}
  {W' : F.onCover.Ends (fun k => (N k).onCover) ε} {k : κ} {p : ℝ × Cover J (N k).Slice}

/-- **Moves keep the time on the ends** and the point of the quotient of the slice. -/
theorem Ends.IsBelow.exists_move_map (h : W.IsBelow W') (hp : 0 < ε k * p.1)
    (hm : (W'.endAt k).map p ∈ (move m).source) :
    ∃ z, proj z = proj p.2 ∧ move m ((W'.endAt k).map p) = (W'.endAt k).map (p.1, z) := by
  have h1 := proj_move m hm
  have hp' := ((W'.endAt k).mem_source_map p).2 hp
  obtain ⟨k', q, hq, hqy⟩ := W'.isEndSystem.exists_map_eq (x := move m ((W'.endAt k).map p)) (by
    rw [← h.time_proj, h1, h.time_proj]
    exact hp.trans_eq (W'.isEndSystem.apply_map k p hp').symm)
  have hq0 : 0 < ε k' * q.1 := ((W'.endAt k').mem_source_map q).1 hq
  have h2 : (W.endAt k').map (q.1, proj q.2) = (W.endAt k).map (p.1, proj p.2) := by
    rw [← h.proj_map k' hq0, ← h.proj_map k hp]
    exact (congrArg proj hqy).trans h1
  have hq1 := ((W.endAt k').mem_source_map (q.1, proj q.2)).2 hq0
  have hp1 := ((W.endAt k).mem_source_map (p.1, proj p.2)).2 hp
  obtain rfl : k' = k := by
    by_contra hne
    exact disjoint_left.1 (W.isEndSystem.disjoint hne) ((W.endAt k').map.map_source hq1)
      (h2 ▸ (W.endAt k).map.map_source hp1)
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 ((W.endAt k').map.injOn hq1 hp1 h2)
  have h3 : q.1 = p.1 := h3
  exact ⟨q.2, h4, by rw [← h3]; exact hqy.symm⟩

end FurtherProofs.Orbifold.QuaternionBundle
