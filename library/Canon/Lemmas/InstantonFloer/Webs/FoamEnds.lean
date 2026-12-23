/-
The ends of a foam.
-/
import Canon.InstantonFloer.Webs.Foam

/-!
# The ends of a foam

Near an end a foam is a web times an interval, which is closed at that end, so no point of the end
has a neighbourhood in the foam that is a smooth surface: at such a point the time would be
stationary along the surface, which contains a segment in the direction of time.

## Main result

* `InstantonWeb.Foam.time_mem_Ioo_of_facet`: points of facets are inner points.
-/

open Set Filter Topology
open scoped ContDiff

namespace InstantonWeb

/-- **A foam is no surface at its ends:** a point at which a foam is a smooth surface is an inner
point. -/
theorem Foam.time_mem_Ioo_of_facet {K₀ K₁ : Web} {D : Set SpaceTime} (F : Foam K₀ K₁ D)
    {q : SpaceTime} (h : HasLocalModel F.carrier q facetModel) : q.1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨φ, hq, h0, hs, ht, hm⟩ := h
  have hqF : q ∈ F.carrier := (hm q hq).2 (by simp [h0, facetModel])
  have h0t : (0 : SpaceTime) ∈ φ.target := h0 ▸ φ.map_source hq
  have hs' : HasFDerivAt φ (fderiv ℝ φ q) q :=
    ((hs.contDiffAt (φ.open_source.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have ht' : HasFDerivAt φ.symm (fderiv ℝ φ.symm 0) 0 :=
    ((ht.contDiffAt (φ.open_target.mem_nhds h0t)).differentiableAt (by simp)).hasFDerivAt
  have e0 : φ.symm 0 = q := by rw [← h0, φ.left_inv hq]
  have hinv : ∀ v, fderiv ℝ φ.symm 0 (fderiv ℝ φ q v) = v := fun v => by
    have h1 : HasFDerivAt (φ.symm ∘ φ) ((fderiv ℝ φ.symm 0).comp (fderiv ℝ φ q)) q :=
      HasFDerivAt.comp q (h0.symm ▸ ht') hs'
    have h2 : HasFDerivAt (φ.symm ∘ φ) (ContinuousLinearMap.id ℝ SpaceTime) q :=
      (hasFDerivAt_id q).congr_of_eventuallyEq
        ((φ.open_source.eventually_mem hq).mono fun x hx => φ.left_inv hx)
    exact congrArg (fun L : SpaceTime →L[ℝ] SpaceTime => L v) (h1.unique h2)
  -- the time is stationary along the surface
  have key : ∀ v ∈ facetModel, (q.1 = 0 ∨ q.1 = 1) → (fderiv ℝ φ.symm 0 v).1 = 0 := by
    intro v hv hq1
    have hd : HasDerivAt (fun s : ℝ => (φ.symm (s • v)).1) (fderiv ℝ φ.symm 0 v).1 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have h2 : HasFDerivAt φ.symm (fderiv ℝ φ.symm 0) ((0 : ℝ) • v) := by rwa [zero_smul]
      exact (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) (h2.comp_hasDerivAt (0 : ℝ) h1))
    have hF : ∀ᶠ s : ℝ in 𝓝 0, (φ.symm (s • v)).1 ∈ Icc (0 : ℝ) 1 := by
      have hc : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := by
        have : Continuous fun s : ℝ => s • v := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [hc.eventually (φ.open_target.eventually_mem h0t)] with s hs
      refine (F.subset_slab ((hm _ (φ.map_target hs)).2 ?_)).1
      rw [φ.right_inv hs]
      exact ⟨by simp [hv.1], by simp [hv.2]⟩
    have e : (φ.symm ((0 : ℝ) • v)).1 = q.1 := by rw [zero_smul, e0]
    rcases hq1 with hq1 | hq1
    · exact IsLocalMin.hasDerivAt_eq_zero (hF.mono fun s hs => by
        change (φ.symm ((0 : ℝ) • v)).1 ≤ (φ.symm (s • v)).1
        rw [e, hq1]; exact hs.1) hd
    · exact IsLocalMax.hasDerivAt_eq_zero (hF.mono fun s hs => by
        change (φ.symm (s • v)).1 ≤ (φ.symm ((0 : ℝ) • v)).1
        rw [e, hq1]; exact hs.2) hd
  obtain ⟨h1, h2⟩ := (F.subset_slab hqF).1
  by_contra hn
  have hq1 : q.1 = 0 ∨ q.1 = 1 := by
    by_contra! h
    exact hn ⟨h1.lt_of_ne h.1.symm, h2.lt_of_ne h.2⟩
  -- near an end the foam contains a segment in the direction of time
  set T : Set ℝ := Icc (-q.1) (1 - q.1)
  have h0T : (0 : ℝ) ∈ T := ⟨by linarith, by linarith⟩
  have hT : ∀ᶠ s in 𝓝[T] (0 : ℝ), q + s • ((1 : ℝ), (0 : Space)) ∈ F.carrier := by
    obtain ⟨ε, hε, hc⟩ := F.exists_collar
    have e (s : ℝ) : q + s • ((1 : ℝ), (0 : Space)) = (q.1 + s, q.2) := by ext <;> simp
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)]
      with s hs hsε
    rw [e]
    rcases hq1 with hq1 | hq1
    · refine ((hc _ _).1 (by linarith [hs.1]) (by linarith [hsε.2])).2 ?_
      exact ((hc q.1 q.2).1 h1 (by linarith)).1 hqF
    · refine ((hc _ _).2 (by linarith [hsε.1]) (by linarith [hs.2])).2 ?_
      exact ((hc q.1 q.2).2 (by linarith) h2).1 hqF
  have hd : HasDerivWithinAt (fun s : ℝ => φ (q + s • ((1 : ℝ), (0 : Space))))
      (fderiv ℝ φ q (1, 0)) T 0 := by
    have h3 : HasDerivAt (fun s : ℝ => q + s • ((1 : ℝ), (0 : Space))) (1, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : Space))).const_add q
    have h4 : HasFDerivAt φ (fderiv ℝ φ q) (q + (0 : ℝ) • ((1 : ℝ), (0 : Space))) := by simpa
    exact (h4.comp_hasDerivAt (0 : ℝ) h3).hasDerivWithinAt
  have hφ : ∀ᶠ s in 𝓝[T] (0 : ℝ), φ (q + s • ((1 : ℝ), (0 : Space))) ∈ facetModel := by
    have hc : Tendsto (fun s : ℝ => q + s • ((1 : ℝ), (0 : Space))) (𝓝 0) (𝓝 q) := by
      have : Continuous fun s : ℝ => q + s • ((1 : ℝ), (0 : Space)) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hT, nhdsWithin_le_nhds (hc.eventually (φ.open_source.eventually_mem hq))]
      with s hs hs'
    exact (hm _ hs').1 hs
  have hw (i : Fin 3) (hi : ∀ v ∈ facetModel, v.2 i = 0) : (fderiv ℝ φ q (1, 0)).2 i = 0 := by
    let π : SpaceTime →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ Space)
    have h5 := (π.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hd)
    have h6 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (π (fderiv ℝ φ q (1, 0))) T 0 :=
      h5.congr_of_eventuallyEq (hφ.mono fun s hs => (hi _ hs).symm)
        (hi _ (hφ.self_of_nhdsWithin h0T)).symm
    exact (uniqueDiffOn_Icc (by linarith) 0 h0T).eq_deriv _ h6 (hasDerivWithinAt_const _ _ _)
  have := key _ ⟨hw 1 fun v hv => hv.1, hw 2 fun v hv => hv.2⟩ hq1
  rw [hinv] at this
  exact one_ne_zero this

end InstantonWeb
