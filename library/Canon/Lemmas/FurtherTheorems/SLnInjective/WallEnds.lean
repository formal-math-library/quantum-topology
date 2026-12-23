/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowPosition
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallPicture

/-!
# The ends of a web in the half-ball of a strip

Neighbouring ends of a web in standard position at a boundary edge are the only ones in the
half-ball of their strip, and the other ends on this wall have other heights.

## Main results

* `FurtherTheorems.SLnInjective.HasBoundaryPorts.height_notMem`: the other ends.
* `FurtherTheorems.SLnInjective.HasBoundaryPorts.states_inter`: the ends in the half-ball.
-/

open scoped Manifold ContDiff
open Set Skein Skein.FramedWeb Skein.WebPicture Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The standard ends are in the half-ball. -/
theorem halfPoint_mem_standardHalfBall {m : ℕ} (i : Fin m) {e : ℝ} (he : |e| = 1) :
    (halfPoint 0 (strandPos m i), e * strandPos m i) ∈ standardHalfBall := by
  have hi := abs_strandPos_lt_one i
  refine ⟨fun l => ?_, abs_le.1 (by rw [abs_mul, he, one_mul]; exact hi.le.trans (by norm_num))⟩
  simp only [coe_halfPoint le_rfl]
  fin_cases l
  · simp
  · exact hi.le.trans (by norm_num)

/-- The ends of the strands of a strip, in its coordinates. -/
theorem Strip.map_end {S : Type*} {N j m : ℕ} (T : Strip N j m) (k : Fin 3) {e r : ℝ}
    (he : |e| = 1) (c : EuclideanSpace ℝ (Fin 2) → S) {i : Fin m} {l : Fin N}
    (hl : (l : ℕ) = j + i) :
    Prod.map (T.disc k r c) (T.height e) (halfPoint 0 (strandPos m i), e * strandPos m i) =
      (c !₂[0, portPlace k + strandPos N l / 4], e * (strandPos N l / 4)) := by
  have hi := (abs_strandPos_lt_one i).le
  have hp := T.strand i l hl
  have hs : T.squeeze (strandPos m i) = strandPos m i := T.squeeze_eq _ (abs_le.1 hi)
  have hh : T.squeeze (e * strandPos m i) = e * strandPos m i :=
    T.squeeze_eq _ (abs_le.1 (by rwa [abs_mul, he, one_mul]))
  refine Prod.ext ?_ ?_
  · show c !₂[r * (halfPoint 0 (strandPos m i)).1 0, T.place k ((halfPoint 0 _).1 1)] = _
    rw [coe_halfPoint le_rfl, place]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero]
    rw [hs, ← hp]
  · show e * T.mid + T.scale * T.squeeze (e * strandPos m i) = _
    rw [hh, hp]
    ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ}
  {w : F → Fin 3 → List Bool} {W : FramedWeb (𝓡∂ 2) S n} {f : F} {k : Fin 3}

/-- The other ends at a wall have other heights than those of the strip. -/
theorem HasBoundaryPorts.height_notMem (hk : IsFaceCharts o lam κ) {δ : ℝ}
    (hW : HasBoundaryPorts lam κ ε w δ W) (hδ : 0 < δ) (hb : lam.IsBoundaryEdge (lam.side f k))
    {r : ℝ} {j m : ℕ} (T : Strip (w f k).length j m) (he : |ε f k| = 1) {p : S × ℝ}
    (hp : p ∈ W.carrier)
    (hB : p ∉ Prod.map (T.disc k r (κ f)) (T.height (ε f k)) '' standardHalfBall)
    (hpb : p.1 ∈ (𝓡∂ 2).boundary S) (hc : connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (T.disc k r (κ f) 0)) :
    p.2 ∉ range (T.height (ε f k)) := by
  have h2 : T.disc k r (κ f) 0 ∈ lam.edgeSet (lam.side f k) := hk.mem_edgeSet (mul_zero r)
    ((T.abs_place_sub_lt k _).trans (by norm_num))
  rw [IdealTriangulation.connectedComponentIn_boundary_eq hb h2] at hc
  obtain ⟨l, rfl⟩ := (hW.mem_side_iff hk hδ hb).1 ⟨hp, hc ▸ mem_connectedComponentIn hpb⟩
  rintro ⟨h, hh⟩
  by_cases hi : ∃ i : Fin m, (l : ℕ) = j + i
  · obtain ⟨i, hi⟩ := hi
    exact hB ⟨_, halfPoint_mem_standardHalfBall i he, T.map_end k he (κ f) hi⟩
  · push Not at hi
    have h1 : ε f k * T.mid + T.scale * T.squeeze h = ε f k * (strandPos _ l / 4) := hh
    rcases (abs_eq zero_le_one).1 he with h3 | h3 <;> rw [h3] at h1
    · exact (T.other l hi h).1 (by linarith)
    · exact (T.other l hi h).2 (by linarith)

/-- The ends at a strip of a web with highest states. -/
theorem HasBoundaryPorts.states_inter (hk : IsFaceCharts o lam κ) {δ : ℝ}
    (hW : HasBoundaryPorts lam κ ε w δ W) (hδ : 0 < δ) (hst : HasHighestStates W)
    (hb : lam.IsBoundaryEdge (lam.side f k)) {r : ℝ} (hr : 0 < r) {j m : ℕ}
    (hj : j + m ≤ (w f k).length) (T : Strip (w f k).length j m) (he : |ε f k| = 1) (l : Fin n) :
    W.states l ∩ Prod.map (T.disc k r (κ f)) (T.height (ε f k)) '' standardHalfBall =
      Prod.map (T.disc k r (κ f)) (T.height (ε f k)) '' ({p | (l : ℕ) + 1 = n ∧
        ∃ i : Fin m, p = (halfPoint 0 (strandPos m i), ε f k * strandPos m i)} ∩
          standardHalfBall) := by
  obtain ⟨hdisc, hinj⟩ := T.isOrientedHalfDisc_disc hk hb hr
  have hP : Function.Injective (Prod.map (T.disc k r (κ f)) (T.height (ε f k))) :=
    hinj.prodMap (strictMono_of_deriv_pos (T.isHeightChange_height (ε f k)).2).injective
  have hl : ∀ {l : Fin n} {p}, p ∈ W.states l → (l : ℕ) + 1 = n := fun {l p} hp => by
    by_contra h
    rw [hst l h] at hp
    exact hp
  ext q
  constructor
  · rintro ⟨hq, p, hpB, rfl⟩
    obtain ⟨hqW, hqb⟩ := W.states_subset hq
    have h0 : p.1.1 0 = 0 := (hdisc.2.2.2 _).1 hqb
    have hpe : T.disc k r (κ f) p.1 ∈ lam.edgeSet (lam.side f k) :=
      hk.mem_edgeSet (by simp [h0]) ((T.abs_place_sub_lt k _).trans (by norm_num))
    obtain ⟨l', hl'⟩ := (hW.mem_side_iff hk hδ hb).1 ⟨hqW, hpe⟩
    have h1 : strandPos _ l' / 4 = T.mid + T.scale * T.squeeze (p.1.1 1) := by
      have h2 := hk.eq_of_apply_eq_port hb (p := !₂[0, portPlace k + strandPos _ l' / 4])
        (q := !₂[r * p.1.1 0, T.place k (p.1.1 1)]) le_rfl (mul_nonneg hr.le p.1.2)
        ((abs_strandPlace_sub_lt k l').trans (by norm_num))
        ((T.abs_place_sub_lt k _).trans (by norm_num)) (congrArg Prod.fst hl')
      exact add_left_cancel (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h2)
    obtain ⟨i, hi⟩ : ∃ i : Fin m, (l' : ℕ) = j + i := by
      by_contra h
      push Not at h
      exact (T.other l' h _).1 h1
    have h2 := hP ((T.map_end k he (κ f) hi).trans hl')
    exact ⟨p, ⟨⟨hl hq, i, h2.symm⟩, hpB⟩, rfl⟩
  · rintro ⟨_, ⟨⟨hln, i, rfl⟩, hpB⟩, rfl⟩
    refine ⟨?_, _, hpB, rfl⟩
    have h1 := (hW.mem_side_iff hk hδ hb).2 ⟨⟨j + i, by omega⟩, rfl⟩
    rw [← T.map_end k (r := r) he (κ f) (i := i) rfl] at h1
    obtain ⟨l', hl', -⟩ := W.existsUnique_states h1.1 ((hdisc.2.2.2 _).2 (by
      rw [coe_halfPoint le_rfl]; rfl))
    obtain rfl : l' = l := Fin.ext (by have := hl hl'; omega)
    exact hl'

end FurtherTheorems.SLnInjective
