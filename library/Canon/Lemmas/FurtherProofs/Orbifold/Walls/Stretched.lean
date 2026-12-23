/-
Walls of bundles with another metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Blended
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Graph

/-!
# Walls of bundles with another metric

Near a closed three-orbifold in a four-orbifold the bundle may be a cylinder for another metric.
Then this three-orbifold is a wall.

## Main result

* `FurtherProofs.Orbifold.exists_wall_of_stretch`.
-/

open scoped Manifold Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {F : QuaternionBundle T}

/-- **Walls of a bundle with another metric.**  Near the hypersurface `c (0, y)` the bundle with the
metric `A` is a cylinder. -/
theorem exists_wall_of_stretch {N : SliceDatum J} {δ : ℝ} (hδ : 0 < δ)
    {c : OpenPartialHomeomorph (ℝ × N.Slice) M} (hc : c.source = Ioo (-δ) δ ×ˢ univ) {A : T.Stretch}
    (hA : N.bundle.cylinder.toMetricBundle.IsIdentification (F.stretch A).toMetricBundle c)
    (hs : ∀ p ∈ c.source, ∀ k > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, IsStraight
      ((1 + (k - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • A.toFun (c p))))
    {f : M → ℝ} (hf : Continuous f) (hfc : ∀ p ∈ c.source, f (c p) = p.1)
    (hft : ∀ x, |f x| < δ → x ∈ c.target) {r : ℝ} (hr : -4 < r) :
    ∃ w : Wall F N r, (∀ x, w.place x = 8 * (r + 4) / δ * f x) ∧ (∀ x ∈ w.core, |f x| < δ / 2) ∧
      ∀ p, w.map p = c (δ / (8 * (r + 4)) * p.1, p.2) := by
  have hfa : Continuous fun x => |f x| := hf.abs
  -- the metric
  obtain ⟨φ, hφ, h0, h1, h01⟩ := exists_isSmoothFunction_zero_one_nhds I
    (isClosed_le continuous_const hfa : IsClosed {x | 7 / 16 * δ ≤ |f x|})
    (isClosed_le hfa continuous_const : IsClosed {x | |f x| ≤ δ / 4})
    (disjoint_left.2 fun x hx hx' => by
      have h1 : 7 / 16 * δ ≤ |f x| := hx
      have h2 : |f x| ≤ δ / 4 := hx'
      linarith)
  have hφ0 {x : M} (hx : 7 / 16 * δ ≤ |f x|) : φ x = 0 := h0.self_of_nhdsSet x hx
  have hφ1 {x : M} (hx : |f x| ≤ δ / 4) : φ x = 1 := h1.self_of_nhdsSet x hx
  have h2 {x : M} (hx : x ∈ c.target) {k : ℝ} (hk : 0 < k) : IsStraight
      ((1 + (k - 1) • Matrix.single 0 0 1) * ((1 - φ x) • 1 + φ x • A.toFun x)) := by
    have h3 := hs _ (c.map_target hx) k hk (φ x) (h01 x)
    rwa [c.right_inv hx] at h3
  have h3 (x : M) : IsStraight ((1 - φ x) • 1 + φ x • A.toFun x) := by
    by_cases hx : x ∈ c.target
    · simpa using h2 hx one_pos
    · rw [hφ0 (by linarith [not_lt.1 fun h => hx (hft x h)]), sub_zero, one_smul, zero_smul,
        add_zero]
      exact .one
  obtain ⟨G, hG⟩ := MetricFrame.Stretch.exists_blended (G := A) hφ fun x => (h3 x).det_pos
  have hG1 {x : M} (hx : |f x| ≤ δ / 4) : G.toFun x = A.toFun x := by
    rw [hG, hφ1 hx, sub_self, zero_smul, one_smul, zero_add]
  have hG0 {x : M} (hx : 7 / 16 * δ ≤ |f x|) : G.toFun x = 1 := by
    rw [hG, hφ0 hx, sub_zero, one_smul, zero_smul, add_zero]
  -- the metric is the given one off a compact set
  have hI : Icc (-(7 / 16 * δ)) (7 / 16 * δ) ×ˢ univ ⊆ c.source := fun p hp => by
    rw [hc]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  have hK : IsCompact {x | |f x| ≤ 7 / 16 * δ} := by
    refine ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
      (c.continuousOn.mono hI)).of_isClosed_subset (isClosed_le hfa continuous_const) ?_
    intro x (hx : |f x| ≤ 7 / 16 * δ)
    have hx' := hft x (hx.trans_lt (by linarith))
    have h4 := hfc _ (c.map_target hx')
    rw [c.right_inv hx'] at h4
    exact ⟨_, ⟨h4 ▸ abs_le.1 hx, mem_univ _⟩, c.right_inv hx'⟩
  -- the cylinder for the metric
  have hU : IsOpen {x | |f x| < δ / 4} := isOpen_lt hfa continuous_const
  have hj := hA.trans (((F.stretch A).toMetricBundle.isIdentification_stretch (G := A.relative G)
    hU fun x hx => A.relative_toFun_eq_one G (hG1 (le_of_lt hx))).trans
      (F.toMetricBundle.isIdentification_relative A G))
  have hjs (p : ℝ × N.Slice) (hp : |p.1 - 0| < 2 * (δ / 8)) : p ∈ c.source ∧ |f (c p)| < δ / 4 := by
    rw [sub_zero] at hp
    have h4 : p ∈ c.source := by
      rw [hc]
      exact ⟨abs_lt.1 (hp.trans (by linarith)), mem_univ _⟩
    rw [hfc p h4]
    exact ⟨h4, by linarith⟩
  obtain ⟨w, hw, hw', hm⟩ := exists_wall_graph (h := 0) hj contMDiff_const hf
    (fun p hp => (hfc p hp.1).trans (sub_zero _).symm) (a := δ / 8) (by linarith)
    (fun p hp => ⟨(hjs p hp).1, (hjs p hp).2, mem_univ _⟩)
    (fun x hx => ⟨⟨mem_univ _, show |f x| < δ / 4 by linarith⟩, hft x (by linarith)⟩) hK
    (fun x hx => hG0 (not_le.1 hx).le) (fun x hx => hx.trans (by linarith)) hr
    (fun x => hG x ▸ h3 x) fun p hp b _ k hk => by
      rw [vecMulVec_frameDeriv_zero, hG]
      exact h2 (c.map_source hp.1) hk
  refine ⟨w, fun x => (hw' x).trans ?_, fun x hx => ?_, fun p => (hm p).trans ?_⟩
  · field_simp
  · rw [hw] at hx
    exact lt_of_le_of_lt hx (by linarith)
  · show c (0 + δ / 8 / (r + 4) * p.1, p.2) = _
    rw [zero_add, div_div]

end FurtherProofs.Orbifold
