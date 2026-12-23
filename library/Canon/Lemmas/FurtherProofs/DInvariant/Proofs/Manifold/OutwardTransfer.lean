import Canon.Manifold.SpinBoundary

/-!
# Outward vectors and boundary orientations, for any model with corners

The model domain is convex with interior points, so there are outward vectors at every boundary
point, none of them is a velocity of a manifold without boundary, and a map with bijective
differential carries outward vectors to outward vectors when it carries the point to the
boundary.  So a map of boundaries covered by an orientation preserving map preserves the boundary
orientations.

## Main results

* `FurtherProofs.DInvariant.Manifold.IsOutwardPointing.map_mfderiv`
-/

open scoped Manifold Topology

open Module Set Filter Function

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

/-- If `f t` lies in the convex set `s` and `t⁻¹ (f t - y)` tends to `z` as `t → 0⁺`, then
`z + δ (a - y)` points into the interior at `y`, for an interior point `a` and `δ > 0`. -/
theorem exists_pos_add_smul_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {y z a : E} {f : ℝ → E}
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ s)
    (hlim : Tendsto (fun t => t⁻¹ • (f t - y)) (𝓝[>] 0) (𝓝 z))
    (ha : a ∈ interior s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ y + τ • (z + δ • (a - y)) ∈ interior s := by
  have ha' : ∀ᶠ t in 𝓝[>] (0 : ℝ), a + δ⁻¹ • (z - t⁻¹ • (f t - y)) ∈ interior s := by
    refine Tendsto.eventually_mem ?_ (isOpen_interior.mem_nhds ha)
    simpa using ((hlim.const_sub z).const_smul δ⁻¹).const_add a
  obtain ⟨t, hft, hat, ht⟩ := (hf.and (ha'.and eventually_mem_nhdsWithin)).exists
  rw [mem_Ioi] at ht
  have hpos : 0 < t⁻¹ + δ := by positivity
  refine ⟨(t⁻¹ + δ)⁻¹, by positivity, ?_⟩
  convert hs.combo_interior_self_mem_interior hat hft (a := δ * (t⁻¹ + δ)⁻¹)
    (b := t⁻¹ * (t⁻¹ + δ)⁻¹) (by positivity) (by positivity) (by field_simp; ring) using 1
  have h1 : y = ((δ * (t⁻¹ + δ)⁻¹) + (t⁻¹ * (t⁻¹ + δ)⁻¹)) • y := by
    rw [← add_mul, add_comm, mul_inv_cancel₀ hpos.ne', one_smul]
  nth_rw 1 [h1]
  match_scalars <;> field_simp <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]

/-- The chart at an image point of the image of a line is in the model domain, and its velocity
is given by the differential. -/
theorem tendsto_slope_writtenInExtChartAt {f : M → W} {p : M} (hf : MDifferentiableAt I J f p)
    (u : E) (hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I p p + t • u ∈ range I) :
    (∀ t : ℝ, writtenInExtChartAt I J p f (extChartAt I p p + t • u) ∈ range J) ∧
      Tendsto (fun t : ℝ => t⁻¹ • (writtenInExtChartAt I J p f (extChartAt I p p + t • u) -
          extChartAt J (f p) (f p))) (𝓝[>] 0)
        (𝓝 (mfderiv I J f p u : E')) := by
  refine ⟨fun t => mem_range_self _, ?_⟩
  obtain ⟨D, hD, hd⟩ : ∃ D : E →L[ℝ] E', D u = (mfderiv I J f p u : E') ∧
      HasFDerivWithinAt (writtenInExtChartAt I J p f) D (range I) (extChartAt I p p) :=
    ⟨_, rfl, hf.hasMFDerivAt.2⟩
  have h0 : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 ((0 : ℝ) • u)) :=
    (continuous_id.smul continuous_const).tendsto 0
  rw [zero_smul] at h0
  have hc : Tendsto (fun t : ℝ => t⁻¹ • (t • u)) (𝓝[>] 0) (𝓝 u) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht => by
      simp [smul_smul, inv_mul_cancel₀ (ne_of_gt (mem_Ioi.1 ht))])
  have h := hd.lim (h0.mono_left nhdsWithin_le_nhds) hu hc
  have hy : writtenInExtChartAt I J p f (extChartAt I p p) = extChartAt J (f p) (f p) := by
    simp [writtenInExtChartAt]
  rw [hy, hD] at h
  exact h

/-- A map with bijective differential that carries a boundary point to the boundary carries
outward vectors there to outward vectors. -/
theorem IsOutwardPointing.map_mfderiv [FiniteDimensional ℝ E] {f : M → W} {p : M}
    (hf : MDifferentiableAt I J f p) (hbij : Bijective (mfderiv I J f p))
    (hb : J.IsBoundaryPoint (f p)) {v : TangentSpace I p} (hv : IsOutwardPointing I p v) :
    IsOutwardPointing J (f p) (mfderiv I J f p v) := by
  obtain ⟨-, ε, hε, hin⟩ := hv
  obtain ⟨a, ha⟩ := J.nonempty_interior
  set y₀ := extChartAt I p p
  set y := extChartAt J (f p) (f p)
  set D : E →L[ℝ] E' := mfderiv I J f p with hDdef
  obtain ⟨b, hD⟩ : ∃ b : E, D b = a - y := hbij.2 (a - y)
  -- move the inward vector a little against the one that goes to `a - y`
  have hε2 : 0 < ε / 2 := by positivity
  have hcont : Tendsto (fun δ : ℝ => y₀ + (ε / 2) • (-(@id E v) - δ • @id E b)) (𝓝[>] 0)
      (𝓝 (y₀ - (ε / 2) • @id E v)) := by
    have h0 : Tendsto (fun δ : ℝ => y₀ + (ε / 2) • (-(@id E v) - δ • @id E b)) (𝓝 0)
        (𝓝 (y₀ + (ε / 2) • (-(@id E v) - (0 : ℝ) • @id E b))) :=
      (continuous_const.add ((continuous_const.sub
        (continuous_id.smul continuous_const)).const_smul _)).tendsto 0
    rw [zero_smul, sub_zero, smul_neg, ← sub_eq_add_neg] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδin, hδ⟩ := ((hcont.eventually_mem (isOpen_interior.mem_nhds
    (hin _ hε2 (by linarith)))).and eventually_mem_nhdsWithin).exists
  rw [mem_Ioi] at hδ
  set u : E := -(@id E v) - δ • @id E b with hu
  have hline : ∀ᶠ t in 𝓝[>] (0 : ℝ), y₀ + t • u ∈ range I := by
    filter_upwards [Ioo_mem_nhdsGT hε2] with t ht
    refine interior_subset ?_
    have h := I.convex_range.add_smul_mem_interior (x := y₀) (mem_range_self _) hδin
      (t := t / (ε / 2)) ⟨by have := ht.1; positivity, (div_le_one hε2).2 ht.2.le⟩
    rwa [smul_smul, div_mul_cancel₀ _ hε2.ne'] at h
  obtain ⟨hmem, hlim⟩ := tendsto_slope_writtenInExtChartAt hf u hline
  obtain ⟨τ, hτ0, hτ⟩ :=
    exists_pos_add_smul_mem_interior J.convex_range (.of_forall hmem) hlim ha hδ
  refine ⟨hb, τ, hτ0, fun t h0 h1 => ?_⟩
  have h := J.convex_range.add_smul_mem_interior (x := y) (mem_range_self _) hτ (t := t / τ)
    ⟨by positivity, (div_le_one hτ0).2 h1.le⟩
  rw [smul_smul, div_mul_cancel₀ _ hτ0.ne'] at h
  convert h using 1
  have e : D u = -D v - δ • (a - y) := by
    rw [← hD, hu]
    simp only [map_sub, map_neg, map_smul]
    rfl
  show y - t • D v = y + t • (D u + δ • (a - y))
  rw [e]
  module

end FurtherProofs.DInvariant.Manifold

end
