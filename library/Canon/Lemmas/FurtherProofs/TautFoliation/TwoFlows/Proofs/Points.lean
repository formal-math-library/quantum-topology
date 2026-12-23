/-
Finitely many lines between discs in general position.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Thin

/-!
# Lines in general position

A flow on a closed three-manifold has discs across it that every orbit soon meets, and no orbit is
soon back at its disc.  Finitely many points of the rims are given.  Then there are finitely many
points on different orbits, or far apart on one orbit, such that the given ones are among them and
some of them start lines from disc to disc, one for each pair of discs joined by a line.

## Main results

* `RimField.FlowDiscs.exists_points`: the points.
-/

noncomputable section

open Set Filter Topology
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField.FlowDiscs

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  {D : FlowDiscs M N} {i j : Fin N} {τ τ₀ : ℝ}

/-- An orbit is inside a disc at finitely many times of a short interval only. -/
theorem finite_setOf_flow_mem_openDisc
    (hret : ∀ i, ∀ x ∈ (D.chart i).source, ∀ t, |t| ≤ τ₀ → D.flow t x ∈ (D.chart i).source →
      D.chart i (D.flow t x) 2 = D.chart i x 2 + t) (x : M) (i : Fin N) :
    {t | |t| ≤ τ₀ ∧ D.flow t x ∈ D.openDisc i}.Finite := by
  have h {s t : ℝ} (hs : D.flow s x ∈ D.openDisc i) (ht : D.flow t x ∈ D.openDisc i)
      (hst : |t - s| ≤ τ₀) : s = t := by
    have h1 : D.flow (t - s) (D.flow s x) = D.flow t x := by
      rw [← D.isFlow.map_add, sub_add_cancel]
    have h2 := hret i _ hs.1 _ hst (h1 ▸ ht.1)
    rw [h1, ht.2.2, hs.2.2] at h2
    linarith
  refine ((Set.Subsingleton.finite (s := {t | t ∈ Icc 0 τ₀ ∧ D.flow t x ∈ D.openDisc i})
    fun s hs t ht => h hs.2 ht.2 (abs_le.2 ?_)).union (Set.Subsingleton.finite
      (s := {t | t ∈ Icc (-τ₀) 0 ∧ D.flow t x ∈ D.openDisc i})
        fun s hs t ht => h hs.2 ht.2 (abs_le.2 ?_))).subset fun t ht => ?_
  · constructor <;> linarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
  · constructor <;> linarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
  · have h1 := abs_le.1 ht.1
    exact (le_total 0 t).imp (fun h0 => ⟨⟨h0, h1.2⟩, ht.2⟩) fun h0 => ⟨⟨h1.1, h0⟩, ht.2⟩

/-- A line is not longer than the time in which every orbit comes to a disc. -/
theorem IsLine.le {x : M} {t : ℝ} (h : D.IsLine i j x t) (hτ : D.halfHeight ≤ τ)
    (hit : ∀ x, ∃ t ∈ Icc 0 τ, ∃ i, D.flow t x ∈ D.openDisc i) : t ≤ 2 * τ := by
  obtain ⟨s, hs, k, hk⟩ := hit (D.flow D.halfHeight x)
  rw [← D.isFlow.map_add] at hk
  by_contra! h1
  exact h.2.2.2 _ ⟨by linarith [hs.1, D.halfHeight_pos], by linarith [hs.2]⟩ k (openDisc_subset hk)

variable [T2Space M]

/-- A point of a disc has only one coordinate. -/
theorem eq_of_planePoint_eq {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : D.planePoint i z = D.planePoint i w) : z = w :=
  D.eq_of_flow_planePoint (t := 0) (by linarith) (by linarith) (by simpa using D.halfHeight_pos.le)
    ((D.isFlow.map_zero _).trans h)

variable [CompactSpace M]

/-- The start of a line may be moved off a finite set. -/
theorem IsLine.exists_notMem {x : M} {t : ℝ} (h : D.IsLine i j x t) {B : Set M} (hB : B.Finite) :
    ∃ y ∉ B, ∃ t, D.IsLine i j y t := by
  obtain ⟨z, hz, rfl⟩ := mem_openDisc_iff.1 h.1
  have h1 : ∀ᶠ w in 𝓝 z, ‖w‖ < 1 ∧ ∃ t, D.IsLine i j (D.planePoint i w) t := by
    have h2 := (D.continuousOn_planePoint i).continuousAt
      (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (hz.trans one_lt_two)))
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz,
      h2.eventually h.eventually_isLine] with w hw h3
    exact ⟨hw, h3 (mem_openDisc_iff.2 ⟨w, hw, rfl⟩)⟩
  have h2 : InjOn (D.planePoint i) {w | ‖w‖ < 1 ∧ ∃ t, D.IsLine i j (D.planePoint i w) t} :=
    fun v hv w hw => eq_of_planePoint_eq hv.1.le hw.1.le
  obtain ⟨_, ⟨w, hw, rfl⟩, hwB⟩ := ((infinite_of_mem_nhds z h1).image h2).exists_notMem_finite hB
  exact ⟨_, hwB, hw.2⟩

/-- **Lines in general position**: there are finitely many points, the given ones of the rims and
one on a line from disc to disc whenever there is one, such that no two of them are on one orbit for
some time. -/
theorem exists_points (hτ : D.halfHeight ≤ τ)
    (hit : ∀ x, ∃ t ∈ Icc 0 τ, ∃ i, D.flow t x ∈ D.openDisc i)
    (hret : ∀ i, ∀ x ∈ (D.chart i).source, ∀ t, |t| ≤ τ₀ → D.flow t x ∈ (D.chart i).source →
      D.chart i (D.flow t x) 2 = D.chart i x 2 + t) {W : Set ℂ} (hW : W.Finite)
    (hW1 : ∀ w ∈ W, ‖w‖ = 1) (hgen : ∀ i, ∀ w ∈ W, ∀ t, |t| ≤ τ₀ → ∀ j,
      D.flow t (D.planePoint i w) ∈ D.disc j → t = 0 ∨ D.flow t (D.planePoint i w) ∈ D.openDisc j) :
    ∃ Z : Set M, Z.Finite ∧ (∀ x ∈ Z, ∀ y ∈ Z, ∀ t, |t| ≤ τ₀ → D.flow t x = y → t = 0) ∧
      (∀ i, ∀ w ∈ W, D.planePoint i w ∈ Z) ∧
      ∀ i j x t, D.IsLine i j x t → ∃ y ∈ Z, ∃ t ≤ 2 * τ, D.IsLine i j y t := by
  suffices h : ∀ s : Finset (Fin N × Fin N), ∃ Z : Set M, Z.Finite ∧
      (∀ x ∈ Z, ∀ y ∈ Z, ∀ t, |t| ≤ τ₀ → D.flow t x = y → t = 0) ∧
      (∀ i, ∀ w ∈ W, D.planePoint i w ∈ Z) ∧
      ∀ p ∈ s, ∀ x t, D.IsLine p.1 p.2 x t → ∃ y ∈ Z, ∃ t ≤ 2 * τ, D.IsLine p.1 p.2 y t by
    obtain ⟨Z, hZ, h1, h2, h3⟩ := h Finset.univ
    exact ⟨Z, hZ, h1, h2, fun i j => h3 (i, j) (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⋃ i, D.planePoint i '' W, finite_iUnion fun i => hW.image _, fun x hx y hy t ht h => ?_,
      fun i w hw => mem_iUnion.2 ⟨i, w, hw, rfl⟩, by simp⟩
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 hy
    have hv1 := hW1 v hv
    refine (hgen i w hw t ht j (h ▸ planePoint_mem_disc hv1.le)).resolve_right fun h1 => ?_
    obtain ⟨z, hz, h2⟩ := mem_openDisc_iff.1 (h ▸ h1)
    exact hz.ne (eq_of_planePoint_eq hz.le hv1.le h2 ▸ hv1)
  | insert p s hp ih =>
    obtain ⟨Z, hZ, h1, h2, h3⟩ := ih
    by_cases h : ∃ x t, D.IsLine p.1 p.2 x t
    swap
    · refine ⟨Z, hZ, h1, h2, Finset.forall_mem_insert .. |>.2 ⟨fun x t hx => ?_, h3⟩⟩
      exact absurd ⟨x, t, hx⟩ h
    obtain ⟨x, t, hx⟩ := h
    obtain ⟨y, hy, t, ht⟩ := hx.exists_notMem (B := ⋃ z ∈ Z, (fun t => D.flow t z) ''
      {t | |t| ≤ τ₀ ∧ D.flow t z ∈ D.openDisc p.1}) (hZ.biUnion fun z _ =>
        (finite_setOf_flow_mem_openDisc hret z p.1).image _)
    refine ⟨insert y Z, hZ.insert y, ?_, fun i w hw => .inr (h2 i w hw),
      Finset.forall_mem_insert .. |>.2 ⟨fun _ _ _ => ⟨y, .inl rfl, t, ht.le hτ hit, ht⟩,
        fun q hq x t hx => ?_⟩⟩
    · have hno {z : M} (hz : z ∈ Z) {s : ℝ} (hs : |s| ≤ τ₀) (h : D.flow s z = y) : False :=
        hy (mem_biUnion hz ⟨s, ⟨hs, h ▸ ht.1⟩, h⟩)
      rintro a (rfl | ha) b (rfl | hb) s hs hab
      · have h4 := hret p.1 _ ht.1.1 s hs (hab.symm ▸ ht.1.1)
        rw [hab] at h4
        linarith
      · refine (hno hb (abs_neg s ▸ hs) ?_).elim
        rw [← hab, ← D.isFlow.map_add, neg_add_cancel, D.isFlow.map_zero]
      · exact (hno ha hs hab).elim
      · exact h1 a ha b hb s hs hab
    · obtain ⟨z, hz, h4⟩ := h3 q hq x t hx
      exact ⟨z, .inr hz, h4⟩

end FurtherProofs.TautFoliation.RimField.FlowDiscs

end
