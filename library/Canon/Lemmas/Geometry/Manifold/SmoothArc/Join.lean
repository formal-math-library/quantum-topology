import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Geometry.Manifold.SmoothArc.Local
import Canon.Lemmas.Geometry.Manifold.SmoothArc.Regular

/-!
# Joining regular edges

An edge is a curve parametrised by the unit interval. Two regular edges which leave a point of a
smooth curve on its two sides are joined to one regular edge after a change of parameter near the
point, and an edge which leaves the point on one side and comes back on the other is closed to a
regular loop.

## Main results

* `Manifold.exists_joined_edge`: two edges joined to one.
* `Manifold.exists_loop_of_edge`: an edge closed to a loop.
-/

open Set Topology Filter
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold

variable {α γ : ℝ → M}

/-- A smooth increasing function with small values is continued, from a short initial interval,
to an increasing function of the unit interval onto itself which is `t ↦ (1 + t) / 2` near `1`. -/
theorem exists_reparam_of_germ {k : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc : ContinuousWithinAt k (Icc 0 δ) 0) (hlt : ∀ t ∈ Ioo 0 δ, k t < 1 / 2)
    (hk : ∀ t ∈ Ioo 0 δ, ContDiffAt ℝ ∞ k t ∧ 0 < deriv k t) :
    ∃ u : ℝ → ℝ, ∃ η ∈ Ioo (0 : ℝ) (1 / 2), (∀ t ∈ Icc 0 η, u t = k t) ∧
      (∀ t, 1 - η ≤ t → u t = (1 + t) / 2) ∧ StrictMonoOn u (Icc 0 1) ∧
      ContinuousOn u (Icc 0 1) ∧ ∀ t, 0 < t → ContDiffAt ℝ ∞ u t ∧ 0 < deriv u t := by
  set ρ := SmoothReparam.step (δ / 4) (δ / 2) with hρ
  have hab : δ / 4 < δ / 2 := by linarith
  set u : ℝ → ℝ := fun t => (1 - ρ t) * k t + ρ t * ((1 + t) / 2) with hu
  have hu0 : ∀ t ≤ δ / 4, u t = k t := fun t ht => by
    simp only [hu, hρ, SmoothReparam.step_of_le hab ht]
    ring
  have hu1 : ∀ t, δ / 2 ≤ t → u t = (1 + t) / 2 := fun t ht => by
    simp only [hu, hρ, SmoothReparam.step_of_ge hab ht]
    ring
  have hreg : ∀ t, 0 < t → ContDiffAt ℝ ∞ u t ∧ 0 < deriv u t := by
    intro t ht
    rcases lt_or_ge t δ with htδ | htδ
    · obtain ⟨h1, h2⟩ := hk t ⟨ht, htδ⟩
      have hρs : ContDiffAt ℝ ∞ ρ t := (SmoothReparam.contDiff_step _ _).contDiffAt
      refine ⟨((contDiffAt_const.sub hρs).mul h1).add (hρs.mul (by fun_prop)), ?_⟩
      have hρd : HasDerivAt ρ (deriv ρ t) t := SmoothReparam.hasDerivAt_step _ _ _
      have hkd : HasDerivAt k (deriv k t) t := (h1.differentiableAt (by simp)).hasDerivAt
      have had : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) t :=
        ((hasDerivAt_id t).const_add 1).div_const 2
      have hd := ((hρd.const_sub 1).mul hkd).add (hρd.mul had)
      have hud : deriv u t = _ := hd.deriv
      rw [hud]
      have e1 : 0 ≤ deriv ρ t := SmoothReparam.deriv_step_nonneg hab t
      have e2 : 0 ≤ ρ t := SmoothReparam.step_nonneg _ _ _
      have e3 : ρ t ≤ 1 := SmoothReparam.step_le_one _ _ _
      have e4 := hlt t ⟨ht, htδ⟩
      have e5 : 0 ≤ deriv ρ t * ((1 + t) / 2 - k t) := mul_nonneg e1 (by linarith)
      rcases eq_or_lt_of_le e3 with h | h
      · rw [h] at *
        nlinarith
      · have : 0 < (1 - ρ t) * deriv k t := mul_pos (by linarith) h2
        nlinarith
    · have hev : u =ᶠ[𝓝 t] fun t => (1 + t) / 2 := by
        filter_upwards [lt_mem_nhds (show δ / 2 < t by linarith)] with s hs using hu1 s hs.le
      have had : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) t :=
        ((hasDerivAt_id t).const_add 1).div_const 2
      refine ⟨ContDiffAt.congr_of_eventuallyEq (by fun_prop) hev, ?_⟩
      rw [hev.deriv_eq, had.deriv]
      norm_num
  have hcont : ContinuousOn u (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      have hc' : ContinuousWithinAt k (Icc 0 1) 0 :=
        hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio δ, isOpen_Iio, hδ, fun s hs =>
          ⟨hs.2.1, le_of_lt hs.1⟩⟩)
      refine hc'.congr_of_eventuallyEq ?_ (hu0 0 (by linarith))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < δ / 4 by linarith))]
        with s hs using hu0 s hs.le
    · exact (hreg t h).1.continuousAt.continuousWithinAt
  refine ⟨u, δ / 4, ⟨by linarith, by linarith⟩, fun t ht => hu0 t ht.2, fun t ht =>
    hu1 t (by linarith), ?_, hcont, hreg⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont fun t ht => ?_
  rw [interior_Icc] at ht
  exact (hreg t ht.1).2

/-- An arc `e` which starts at the point `γ 0` and runs inside the arc `γ` runs along one half of
`γ`: a change of parameter `k` takes an initial piece of that half to `e`. -/
theorem exists_reparam_end [IsManifold I ∞ M] (hγ : IsSmoothArcOn I γ (Ioo (-1) 1)) {ε : ℝ}
    (hε : 0 < ε) (hα : IsSmoothArcOn I α (Icc 0 ε)) (h0 : α 0 = γ 0)
    (hsub : α '' Icc 0 ε ⊆ γ '' Ioo (-1) 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ k : ℝ → ℝ, k 0 = 0 ∧
      ContinuousOn k (Icc 0 δ) ∧ StrictMonoOn k (Icc 0 δ) ∧ MapsTo k (Icc 0 δ) (Icc 0 ε) ∧
      (∀ s ∈ Icc 0 δ, α (k s) = γ (σ * s)) ∧
      ∀ s ∈ Ioo 0 δ, ContDiffAt ℝ ∞ k s ∧ 0 < deriv k s := by
  have hz : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  have h0ε : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.le⟩
  have hεε : ε ∈ Icc 0 ε := ⟨hε.le, le_rfl⟩
  -- the parameters of `γ` on the arc `α` form an interval
  set A : Set ℝ := {r | r ∈ Ioo (-1 : ℝ) 1 ∧ γ r ∈ α '' Icc 0 ε} with hA
  have hApc : A.OrdConnected := by
    have hpc : IsPreconnected (α '' Icc 0 ε) := isPreconnected_Icc.image _ hα.continuousOn
    have hpre : IsPreconnected ((Ioo (-1 : ℝ) 1).domRestrict γ ⁻¹' (α '' Icc 0 ε)) := by
      rw [← hγ.2.2.isInducing.isPreconnected_image]
      have : (Ioo (-1 : ℝ) 1).domRestrict γ '' ((Ioo (-1 : ℝ) 1).domRestrict γ ⁻¹' (α '' Icc 0 ε)) =
          α '' Icc 0 ε := by
        rw [image_preimage_eq_iff]
        intro x hx
        obtain ⟨r, hr, rfl⟩ := hsub hx
        exact ⟨⟨r, hr⟩, rfl⟩
      rwa [this]
    have : A = Subtype.val '' ((Ioo (-1 : ℝ) 1).domRestrict γ ⁻¹' (α '' Icc 0 ε)) := by
      ext s
      constructor
      · rintro ⟨hs, hs'⟩
        exact ⟨⟨s, hs⟩, hs', rfl⟩
      · rintro ⟨⟨s', hs'⟩, h, rfl⟩
        exact ⟨hs', h⟩
    rw [this]
    exact (hpre.image _ continuous_subtype_val.continuousOn).ordConnected
  have h0A : (0 : ℝ) ∈ A := ⟨hz, 0, h0ε, h0⟩
  obtain ⟨r, hr, hrε⟩ := hsub (mem_image_of_mem α hεε)
  have hrA : r ∈ A := ⟨hr, ε, hεε, hrε.symm⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hε.ne' (hα.injOn hεε h0ε (hrε.symm.trans h0.symm))
  obtain ⟨σ, hσ, hσr⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * |r| = r := by
    rcases lt_or_gt_of_ne hr0 with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hσA : ∀ s ∈ Icc 0 |r|, σ * s ∈ A := by
    intro s hs
    rcases hσ with rfl | rfl
    · rw [one_mul] at hσr ⊢
      exact hApc.out h0A hrA ⟨hs.1, hσr ▸ hs.2⟩
    · exact hApc.out hrA h0A ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hσ0 : σ ≠ 0 := by
    rcases hσ with rfl | rfl <;> norm_num
  have hδ : 0 < |r| := abs_pos.2 hr0
  have hδ1 : |r| < 1 := abs_lt.2 ⟨hr.1, hr.2⟩
  -- the change of parameter
  have hex : ∀ s ∈ Icc 0 |r|, ∃ t ∈ Icc 0 ε, α t = γ (σ * s) := fun s hs => (hσA s hs).2
  choose! k hk hkγ using hex
  have hk0 : k 0 = 0 := by
    refine hα.injOn (hk 0 ⟨le_rfl, hδ.le⟩) h0ε ?_
    rw [hkγ 0 ⟨le_rfl, hδ.le⟩, mul_zero, h0]
  have hkc : ContinuousOn k (Icc 0 |r|) := by
    have h1 : Continuous fun s : Icc 0 |r| => (⟨k s, hk s s.2⟩ : Icc 0 ε) := by
      rw [hα.2.2.isInducing.continuous_iff]
      have h2 : (Icc 0 ε).domRestrict α ∘ (fun s : Icc 0 |r| => (⟨k s, hk s s.2⟩ : Icc 0 ε)) =
          fun s : Icc 0 |r| => γ (σ * s) := by
        funext s
        exact hkγ s s.2
      rw [h2]
      exact hγ.continuousOn.comp_continuous (by fun_prop) fun s => (hσA s s.2).1
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp h1
  have hki : InjOn k (Icc 0 |r|) := fun s hs s' hs' h => by
    have h1 := hγ.injOn (hσA s hs).1 (hσA s' hs').1
      ((hkγ s hs).symm.trans ((congrArg α h).trans (hkγ s' hs')))
    exact mul_left_cancel₀ hσ0 h1
  have hkm : StrictMonoOn k (Icc 0 |r|) := hkc.strictMonoOn_of_injOn_Icc hδ.le
    (hk0.le.trans (hk _ ⟨hδ.le, le_rfl⟩).1) hki
  refine ⟨σ, hσ, |r|, ⟨hδ, hδ1⟩, k, hk0, hkc, hkm, hk, hkγ, fun s hs => ?_⟩
  have hsI : s ∈ Icc 0 |r| := ⟨hs.1.le, hs.2.le⟩
  have hnhds : Icc 0 |r| ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hks : k s ∈ Ioo 0 ε := by
    have h1 := hkm ⟨le_rfl, hδ.le⟩ hsI hs.1
    have h2 := hkm hsI ⟨hδ.le, le_rfl⟩ hs.2
    exact ⟨hk0 ▸ h1, h2.trans_le (hk _ ⟨hδ.le, le_rfl⟩).2⟩
  have hαs : IsRegularCurveAt I α univ (k s) := IsRegularCurveAt.congr_set (J := Icc 0 ε)
    ⟨hα.1 _ (hk s hsI), hα.2.1 _ (hk s hsI)⟩ (eventuallyEq_univ.2 (Icc_mem_nhds hks.1 hks.2))
  have hγs : IsRegularCurveAt I γ univ (σ * s) := IsRegularCurveAt.congr_set (J := Ioo (-1) 1)
    ⟨hγ.1 _ (hσA s hsI).1, hγ.2.1 _ (hσA s hsI).1⟩
    (eventuallyEq_univ.2 (isOpen_Ioo.mem_nhds (hσA s hsI).1))
  have hγσ : IsRegularCurveAt I (fun s => γ (σ * s)) univ s := by
    refine hγs.comp (φ := fun s => σ * s) (by fun_prop) ?_ (mapsTo_univ _ _) uniqueDiffWithinAt_univ
    simpa [derivWithin_univ] using hσ0
  have hev : α ∘ k =ᶠ[𝓝[univ] s] fun s => γ (σ * s) := by
    rw [nhdsWithin_univ]
    filter_upwards [hnhds] with s' hs' using hkγ s' hs'
  obtain ⟨h1, h2⟩ := hαs.of_comp (hkc.continuousAt hnhds) (hγσ.congr hev (hkγ s hsI))
  refine ⟨h1, lt_of_le_of_ne ?_ h2.symm⟩
  have := hkm.monotoneOn.derivWithin_nonneg (x := s)
  rwa [derivWithin_of_mem_nhds hnhds] at this

/-- A regular edge `α` which starts at the point `γ 0` of a curve `S`, inside `S`, has a change of
parameter after which it starts like one half of the local parametrisation `γ` of `S`. -/
theorem exists_reparam_start [IsManifold I ∞ M] [T2Space M] {S U : Set M} (hU : IsOpen U)
    (hγ : IsSmoothArcOn I γ (Ioo (-1) 1)) (hSU : S ∩ U = γ '' Ioo (-1) 1)
    (hα : ∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt I α (Icc 0 1) t) (hi : InjOn α (Ico 0 1))
    (h0 : α 0 = γ 0) (hS : α '' Ico 0 1 ⊆ S) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ u : ℝ → ℝ, ∃ η ∈ Ioo (0 : ℝ) (1 / 2), u 0 = 0 ∧ u 1 = 1 ∧
      StrictMonoOn u (Icc 0 1) ∧ ContinuousOn u (Icc 0 1) ∧
      (∀ t, 0 < t → ContDiffAt ℝ ∞ u t ∧ 0 < deriv u t) ∧
      (∀ t ∈ Icc 0 η, α (u t) = γ (σ * t)) ∧ ∀ t, 1 - η ≤ t → u t = (1 + t) / 2 := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hαc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ α (Icc 0 1) := fun t ht => (hα t ht).1
  have hpU : α 0 ∈ U := by
    have : γ 0 ∈ γ '' Ioo (-1) 1 := ⟨0, ⟨by norm_num, one_pos⟩, rfl⟩
    rw [← hSU] at this
    exact h0 ▸ this.2
  obtain ⟨ε', hε', hball⟩ := Metric.mem_nhdsWithin_iff.1 (hαc.continuousOn 0 hz (hU.mem_nhds hpU))
  set ε := min (ε' / 2) (1 / 4) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 4 := min_le_right _ _
  have hε2 : ε ≤ ε' / 2 := min_le_left _ _
  have hsubI : Icc 0 ε ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by linarith)
  have hsubI' : Icc 0 ε ⊆ Ico (0 : ℝ) 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hαarc : IsSmoothArcOn I α (Icc 0 ε) :=
    isSmoothArcOn_Icc_of_injOn hαc (fun t ht => (hα t ht).2) hε0 hsubI (hi.mono hsubI')
  obtain ⟨σ, hσ, δ, hδ, k, hk0, hkc, hkm, hkI, hkγ, hkd⟩ := exists_reparam_end hγ hε0 hαarc h0 (by
    rw [← hSU]
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hS (mem_image_of_mem α (hsubI' ht)), hball ⟨?_, hsubI ht⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2])
  obtain ⟨u, η, hη, hu0, hu1, hum, huc, hud⟩ := exists_reparam_of_germ hδ.1 hδ.2.le
    (hkc 0 ⟨le_rfl, hδ.1.le⟩) (fun t ht => by linarith [(hkI ⟨ht.1.le, ht.2.le⟩).2]) hkd
  refine ⟨σ, hσ, u, min η δ, ⟨lt_min hη.1 hδ.1, (min_le_left _ _).trans_lt hη.2⟩, ?_, ?_, hum, huc,
    hud, fun t ht => ?_, fun t ht => hu1 t (by linarith [min_le_left η δ])⟩
  · rw [hu0 0 ⟨le_rfl, hη.1.le⟩, hk0]
  · rw [hu1 1 (by linarith [hη.1])]
    norm_num
  · rw [hu0 t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩, hkγ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩]

/-- Two regular edges which start at a point `p` inside a smooth curve `S`, run inside `S` and do
not meet again can be joined at `p` to a regular edge, which near its ends has the parameter of the
given edges. -/
theorem exists_joined_edge [IsManifold I ∞ M] [T2Space M] {S : Set M} {p : M}
    (hS : IsCurveAt I S p (Ioo (-1) 1)) {β : ℝ → M}
    (hα : ∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt I α (Icc 0 1) t)
    (hβ : ∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt I β (Icc 0 1) t)
    (hαi : InjOn α (Ico 0 1)) (hβi : InjOn β (Ico 0 1)) (hα0 : α 0 = p) (hβ0 : β 0 = p)
    (hαS : α '' Ico 0 1 ⊆ S) (hβS : β '' Ico 0 1 ⊆ S)
    (hdisj : Disjoint (α '' Ioo 0 1) (β '' Ioo 0 1)) :
    ∃ f : ℝ → M, (∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt I f (Icc 0 1) t) ∧ InjOn f (Ioo 0 1) ∧
      f '' Ioo 0 1 = insert p (α '' Ioo 0 1 ∪ β '' Ioo 0 1) ∧
      ∃ η ∈ Ioo (0 : ℝ) (1 / 2), (∀ t ∈ Icc 0 η, f t = α (1 - t)) ∧
        ∀ t ∈ Icc (1 - η) 1, f t = β t := by
  obtain ⟨U, hU, γ, hγ0, hγ, hSU⟩ := hS
  obtain ⟨σ, hσ, u, η₁, hη₁, hu0, hu1, hum, huc, hud, huγ, hue⟩ :=
    exists_reparam_start hU hγ hSU hα hαi (hα0.trans hγ0.symm) hαS
  obtain ⟨τ, hτ, v, η₂, hη₂, hv0, hv1, hvm, hvc, hvd, hvγ, hve⟩ :=
    exists_reparam_start hU hγ hSU hβ hβi (hβ0.trans hγ0.symm) hβS
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have huI : MapsTo u (Ioo 0 1) (Ioo 0 1) := fun t ht =>
    ⟨hu0 ▸ hum hz ⟨ht.1.le, ht.2.le⟩ ht.1, hu1 ▸ hum ⟨ht.1.le, ht.2.le⟩ ho ht.2⟩
  have hvI : MapsTo v (Ioo 0 1) (Ioo 0 1) := fun t ht =>
    ⟨hv0 ▸ hvm hz ⟨ht.1.le, ht.2.le⟩ ht.1, hv1 ▸ hvm ⟨ht.1.le, ht.2.le⟩ ho ht.2⟩
  have huI' : MapsTo u (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨hu0 ▸ hum.monotoneOn hz ht ht.1, hu1 ▸ hum.monotoneOn ht ho ht.2⟩
  have hvI' : MapsTo v (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨hv0 ▸ hvm.monotoneOn hz ht ht.1, hv1 ▸ hvm.monotoneOn ht ho ht.2⟩
  set η := min η₁ η₂ with hη
  have hη0 : 0 < η := lt_min hη₁.1 hη₂.1
  have hη1 : η < 1 / 2 := (min_le_left _ _).trans_lt hη₁.2
  have hηa : η ≤ η₁ := min_le_left _ _
  have hηb : η ≤ η₂ := min_le_right _ _
  -- the two edges start along different halves of the curve
  have hστ : σ = -τ := by
    by_contra hne
    have hst : σ = τ := by
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
      · rfl
      · norm_num at hne
      · exact absurd rfl hne
      · rfl
    refine Set.disjoint_left.1 hdisj (mem_image_of_mem α (huI ⟨hη0, by linarith⟩)) ?_
    rw [huγ η ⟨hη0.le, hηa⟩, hst, ← hvγ η ⟨hη0.le, hηb⟩]
    exact mem_image_of_mem β (hvI ⟨hη0, by linarith⟩)
  set f : ℝ → M := fun t => if 1 / 2 ≤ t then β (v (2 * t - 1)) else α (u (1 - 2 * t)) with hf
  have hfβ : ∀ t, 1 / 2 ≤ t → f t = β (v (2 * t - 1)) := fun t ht => if_pos ht
  have hfα : ∀ t, t ≤ 1 / 2 → f t = α (u (1 - 2 * t)) := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | h
    · rw [hfβ _ le_rfl]
      norm_num [hu0, hv0, hα0, hβ0]
    · exact if_neg (not_le.2 h)
  have hfp : f (1 / 2) = p := by
    rw [hfβ _ le_rfl]
    norm_num [hv0, hβ0]
  have hlow : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), f t ∈ α '' Ioo 0 1 := fun t ht => by
    rw [hfα t ht.2.le]
    exact mem_image_of_mem α (huI ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hupp : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, f t ∈ β '' Ioo 0 1 := fun t ht => by
    rw [hfβ t ht.1.le]
    exact mem_image_of_mem β (hvI ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hpα : p ∉ α '' Ioo 0 1 := by
    rintro ⟨t, ht, h⟩
    exact ht.1.ne (hαi ⟨le_rfl, one_pos⟩ ⟨ht.1.le, ht.2⟩ (hα0.trans h.symm))
  have hpβ : p ∉ β '' Ioo 0 1 := by
    rintro ⟨t, ht, h⟩
    exact ht.1.ne (hβi ⟨le_rfl, one_pos⟩ ⟨ht.1.le, ht.2⟩ (hβ0.trans h.symm))
  have hreg : ∀ (δ : ℝ → M) (w : ℝ → ℝ), (∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt I δ (Icc 0 1) t) →
      MapsTo w (Icc 0 1) (Icc 0 1) → (∀ t, 0 < t → ContDiffAt ℝ ∞ w t ∧ 0 < deriv w t) →
      ∀ t ∈ Ioc (0 : ℝ) 1, IsRegularCurveAt I (fun s => δ (w s)) (Icc 0 1) t := by
    intro δ w hδ hwI hw t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hut := uniqueDiffOn_Icc zero_lt_one t htI
    refine (hδ _ (hwI htI)).comp (hw t ht.1).1.contDiffWithinAt ?_ hwI hut
    rw [((hw t ht.1).1.differentiableAt (by simp)).derivWithin hut]
    exact (hw t ht.1).2.ne'
  refine ⟨f, fun t ht => ?_, ?_, ?_, η / 2, ⟨by linarith, by linarith⟩, fun t ht => ?_,
    fun t ht => ?_⟩
  · rcases lt_trichotomy t (1 / 2) with h | h | h
    · have h1 := (hreg α u hα huI' hud (-2 * t + 1) ⟨by linarith, by linarith [ht.1]⟩).comp_affine
        (J := Icc 0 (1 / 2)) (by norm_num)
        (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        (uniqueDiffOn_Icc (by norm_num) t ⟨ht.1, h.le⟩)
      have h2 : Icc (0 : ℝ) (1 / 2) =ᶠ[𝓝 t] Icc 0 1 := by
        filter_upwards [gt_mem_nhds h] with s hs
        exact propext ⟨fun h => ⟨h.1, by linarith [h.2]⟩, fun h => ⟨h.1, hs.le⟩⟩
      have h3 : ∀ s ≤ (1 / 2 : ℝ), f s = α (u (-2 * s + 1)) := fun s hs => by
        rw [hfα s hs]
        congr 2
        ring
      refine (h1.congr_set h2).congr ?_ (h3 t h.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with s hs using h3 s hs.le
    · subst h
      have hτ0 : τ ≠ 0 := by
        rcases hτ with rfl | rfl <;> norm_num
      have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
      have h1 : IsRegularCurveAt I γ univ (2 * τ * (1 / 2 - 1 / 2)) := by
        rw [sub_self, mul_zero]
        exact IsRegularCurveAt.congr_set (J := Ioo (-1) 1) ⟨hγ.1 0 h0, hγ.2.1 0 h0⟩
          (eventuallyEq_univ.2 (isOpen_Ioo.mem_nhds h0))
      have h2 : IsRegularCurveAt I (fun t => γ (2 * τ * (t - 1 / 2))) univ (1 / 2) := by
        refine h1.comp (φ := fun t => 2 * τ * (t - 1 / 2)) (by fun_prop) ?_ (mapsTo_univ _ _)
          uniqueDiffWithinAt_univ
        simpa [derivWithin_univ] using hτ0
      refine (h2.congr_set (eventuallyEq_univ.2 (Icc_mem_nhds (by norm_num)
        (by norm_num))).symm).congr (mem_nhdsWithin_of_mem_nhds ?_) (by norm_num [hfp, hγ0])
      filter_upwards [Icc_mem_nhds (show 1 / 2 - η / 2 < (1 / 2 : ℝ) by linarith)
        (show (1 / 2 : ℝ) < 1 / 2 + η / 2 by linarith)] with s hs
      rcases le_total s (1 / 2) with h | h
      · rw [hfα s h, huγ _ ⟨by linarith, by linarith [hs.1]⟩, hστ]
        congr 1
        ring
      · rw [hfβ s h, hvγ _ ⟨by linarith, by linarith [hs.2]⟩]
        congr 1
        ring
    · have h1 := (hreg β v hβ hvI' hvd (2 * t + -1) ⟨by linarith, by linarith [ht.2]⟩).comp_affine
        (J := Icc (1 / 2) 1) (by norm_num)
        (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (uniqueDiffOn_Icc (by norm_num) t ⟨h.le, ht.2⟩)
      have h2 : Icc (1 / 2 : ℝ) 1 =ᶠ[𝓝 t] Icc 0 1 := by
        filter_upwards [lt_mem_nhds h] with s hs
        exact propext ⟨fun h => ⟨by linarith [h.1], h.2⟩, fun h => ⟨hs.le, h.2⟩⟩
      have h3 : ∀ s, (1 / 2 : ℝ) ≤ s → f s = β (v (2 * s + -1)) := fun s hs => by
        rw [hfβ s hs]
        congr 2
      refine (h1.congr_set h2).congr ?_ (h3 t h.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with s hs using h3 s hs.le
  · intro s hs t ht hst
    rcases lt_trichotomy s (1 / 2) with h | rfl | h <;>
      rcases lt_trichotomy t (1 / 2) with h' | rfl | h'
    · rw [hfα s h.le, hfα t h'.le] at hst
      have h1 := huI (x := 1 - 2 * s) ⟨by linarith, by linarith [hs.1]⟩
      have h2 := huI (x := 1 - 2 * t) ⟨by linarith, by linarith [ht.1]⟩
      have h3 := hum.injOn ⟨by linarith, by linarith [hs.1]⟩ ⟨by linarith, by linarith [ht.1]⟩
        (hαi ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩ hst)
      linarith
    · exact absurd (hfp ▸ hst ▸ hlow s ⟨hs.1, h⟩) hpα
    · exact absurd (hst ▸ hlow s ⟨hs.1, h⟩) (Set.disjoint_right.1 hdisj (hupp t ⟨h', ht.2⟩))
    · exact absurd (hfp ▸ hst ▸ hlow t ⟨ht.1, h'⟩) hpα
    · rfl
    · exact absurd (hfp ▸ hst ▸ hupp t ⟨h', ht.2⟩) hpβ
    · exact absurd (hst ▸ hupp s ⟨h, hs.2⟩) (Set.disjoint_left.1 hdisj (hlow t ⟨ht.1, h'⟩))
    · exact absurd (hfp ▸ hst ▸ hupp s ⟨h, hs.2⟩) hpβ
    · rw [hfβ s h.le, hfβ t h'.le] at hst
      have h1 := hvI (x := 2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
      have h2 := hvI (x := 2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
      have h3 := hvm.injOn ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩
        (hβi ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩ hst)
      linarith
  · refine Subset.antisymm ?_ (insert_subset ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hfp⟩
      (union_subset ?_ ?_))
    · rintro _ ⟨t, ht, rfl⟩
      rcases lt_trichotomy t (1 / 2) with h | rfl | h
      · exact Or.inr (Or.inl (hlow t ⟨ht.1, h⟩))
      · exact Or.inl hfp
      · exact Or.inr (Or.inr (hupp t ⟨h, ht.2⟩))
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo zero_le_one huc (by rwa [hu0, hu1])
      refine ⟨(1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      rw [hfα _ (by linarith [hs.1])]
      congr 2
      ring
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo zero_le_one hvc (by rwa [hv0, hv1])
      refine ⟨(1 + s) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [hfβ _ (by linarith [hs.1])]
      congr 2
      ring
  · rw [hfα t (by linarith [ht.2]), hue _ (by linarith [ht.2])]
    congr 1
    ring
  · rw [hfβ t (by linarith [ht.1]), hve _ (by linarith [ht.1])]
    congr 1
    ring

/-- A regular edge inside a smooth curve `S` which comes back to its starting point, and only
there, can be closed to a regular loop. -/
theorem exists_loop_of_edge [IsManifold I ∞ M] [T2Space M] {S : Set M}
    (hS : IsCurveAt I S (α 0) (Ioo (-1) 1))
    (hα : ∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt I α (Icc 0 1) t) (hi : InjOn α (Ico 0 1))
    (h01 : α 1 = α 0) (hαS : α '' Icc 0 1 ⊆ S) :
    ∃ l : ℝ → M, Function.Periodic l 1 ∧ (∀ t, IsRegularCurveAt I l univ t) ∧ InjOn l (Ico 0 1) ∧
      range l = α '' Ico 0 1 := by
  have hi' : InjOn α (Ioc 0 1) := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hs.2 with rfl | h <;> rcases eq_or_lt_of_le ht.2 with rfl | h'
    · rfl
    · exact absurd (hi ⟨le_rfl, one_pos⟩ ⟨ht.1.le, h'⟩ (h01.symm.trans hst)) ht.1.ne
    · exact absurd (hi ⟨hs.1.le, h⟩ ⟨le_rfl, one_pos⟩ (hst.trans h01)) hs.1.ne'
    · exact hi ⟨hs.1.le, h⟩ ⟨ht.1.le, h'⟩ hst
  obtain ⟨f, hf, hfi, hfim, η, hη, hf0, hf1⟩ := exists_joined_edge
    (α := fun t => α (-(1 / 2) * t + 1)) (β := fun t => α (1 / 2 * t + 0)) hS
    (fun t ht => (hα _ ⟨by linarith [ht.2],
      by linarith [ht.1]⟩).comp_affine (by norm_num)
        (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩) (uniqueDiffOn_Icc one_pos t ht))
    (fun t ht => (hα _ ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_affine (by norm_num)
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) (uniqueDiffOn_Icc one_pos t ht))
    (fun s hs t ht h => by
      have := hi' ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ h
      linarith)
    (fun s hs t ht h => by
      have := hi ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ h
      linarith)
    (by simpa using h01) (by simp)
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact hαS (mem_image_of_mem α ⟨by linarith [ht.2], by linarith [ht.1]⟩))
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact hαS (mem_image_of_mem α ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    (by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, h⟩
      have := hi ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩ h
      linarith [ht.2, hs.2])
  have hf0' : ∀ t ∈ Icc 0 η, f t = α (1 / 2 * t + 1 / 2) := fun t ht => by
    rw [hf0 t ht]
    congr 1
    ring
  have hIco : ∀ t ∈ Ico (0 : ℝ) 1, Int.fract t = t := fun t ht => Int.fract_eq_self.2 ht
  have h2 : f 0 = α (1 / 2) := by
    rw [hf0' 0 ⟨le_rfl, hη.1.le⟩]
    norm_num
  have h2n : f 0 ∉ f '' Ioo 0 1 := by
    rw [h2, hfim]
    rintro (h | ⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · have := hi ⟨by norm_num, by norm_num⟩ ⟨le_rfl, one_pos⟩ h
      norm_num at this
    · have := hi ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by norm_num, by norm_num⟩ h
      linarith [ht.2]
    · have := hi ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩ h
      linarith [ht.2]
  refine ⟨fun t => f (Int.fract t), fun t => by simp, fun t => ?_, ?_, ?_⟩
  · have hfl := Int.floor_le t
    have hlt := Int.lt_floor_add_one t
    rcases eq_or_lt_of_le hfl with h | h
    · have h1 : IsRegularCurveAt I α univ (1 / 2 * t + (1 / 2 - 1 / 2 * t)) := by
        rw [add_sub_cancel]
        exact (hα (1 / 2) ⟨by norm_num, by norm_num⟩).congr_set
          (eventuallyEq_univ.2 (Icc_mem_nhds (by norm_num) (by norm_num)))
      refine (h1.comp_affine (by norm_num) (mapsTo_univ _ _) uniqueDiffWithinAt_univ).congr ?_ ?_
      · rw [nhdsWithin_univ]
        filter_upwards [Ioo_mem_nhds (show t - η < t by linarith [hη.1])
          (show t < t + η by linarith [hη.1])] with s hs
        rcases le_or_gt t s with hst | hst
        · have : Int.fract s = s - t := by
            rw [Int.fract, Int.floor_eq_iff.2 ⟨h.le.trans hst, by linarith [hs.2, hη.2]⟩, h]
          rw [this, hf0' _ ⟨by linarith, by linarith [hs.2]⟩]
          congr 1
          ring
        · have : Int.fract s = s - t + 1 := by
            rw [Int.fract, (Int.floor_eq_iff (z := ⌊t⌋ - 1)).2
              ⟨by push_cast; linarith [hs.1, hη.2], by push_cast; linarith⟩]
            push_cast
            linarith
          rw [this, hf1 _ ⟨by linarith [hs.1], by linarith⟩]
          congr 1
          ring
      · have : Int.fract t = 0 := by
          rw [Int.fract]
          linarith
        rw [this, h2]
        congr 1
        ring
    · have h1 : IsRegularCurveAt I f univ (1 * t + -⌊t⌋) :=
        (hf _ ⟨by linarith, by linarith⟩).congr_set
          (eventuallyEq_univ.2 (Icc_mem_nhds (by linarith) (by linarith)))
      have h3 : ∀ s ∈ Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1), f (Int.fract s) = f (1 * s + -⌊t⌋) := fun s hs => by
        rw [Int.fract, Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩]
        congr 1
        ring
      refine (h1.comp_affine one_ne_zero (mapsTo_univ _ _) uniqueDiffWithinAt_univ).congr ?_
        (h3 t ⟨h, hlt⟩)
      rw [nhdsWithin_univ]
      filter_upwards [Ioo_mem_nhds h hlt] with s hs using h3 s hs
  · intro s hs t ht hst
    simp only [hIco s hs, hIco t ht] at hst
    rcases eq_or_lt_of_le hs.1 with rfl | h <;> rcases eq_or_lt_of_le ht.1 with rfl | h'
    · rfl
    · exact absurd (hst ▸ mem_image_of_mem f ⟨h', ht.2⟩) h2n
    · exact absurd (hst ▸ mem_image_of_mem f ⟨h, hs.2⟩) h2n
    · exact hfi ⟨h, hs.2⟩ ⟨h', ht.2⟩ hst
  · have h1 : range (fun t => f (Int.fract t)) = f '' Ico 0 1 := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact mem_image_of_mem f ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, by simp only [hIco t ht]⟩
    have h3 : Ico (0 : ℝ) 1 = insert 0 (Ioo 0 1) := (Ioo_insert_left one_pos).symm
    rw [h1, h3, image_insert_eq, image_insert_eq, hfim, h2]
    ext x
    simp only [mem_insert_iff, mem_union]
    constructor
    · rintro (rfl | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact Or.inr (mem_image_of_mem α ⟨by norm_num, by norm_num⟩)
      · exact Or.inl rfl
      · exact Or.inr (mem_image_of_mem α ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      · exact Or.inr (mem_image_of_mem α ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · rcases lt_trichotomy t (1 / 2) with h | rfl | h
        · exact Or.inr (Or.inr (Or.inr ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, by ring_nf⟩))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl ⟨2 - 2 * t, ⟨by linarith [ht.2], by linarith⟩, by ring_nf⟩))

end Manifold
