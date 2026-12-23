/-
Legendrian curves are moved off the skeleton of a page.
-/
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.ContactIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.GrayFixed
import Canon.Lemmas.FurtherProofs.ContactClass.SkeletonPages

/-!
# Curves off the skeleton of a page

In a slab the flow of a contact field of the constant function `1` moves the heights only.  So after
a short time, outside a null set, it has carried a Legendrian curve off the skeleton of a page.

## Main results

* `ContactClass.eq_of_forall_hasMFDerivAt_zero`: a curve with velocity zero is constant.
* `ContactClass.BandedPlane.IsSlabChart.exists_isContactIsotopy_resting`: finitely many Legendrian
  curves are moved off the skeleton of a page, by as little as one likes.
-/

open Set Filter Manifold3 MeasureTheory GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

/-- A curve on an interval whose velocity is zero is constant. -/
theorem eq_of_forall_hasMFDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {c : ℝ → N} {a b : ℝ}
    (hc : ∀ t ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) I c t 0) {s t : ℝ} (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) : c s = c t := by
  have h1 : IsLocallyConstant fun r : Ioo a b => c r := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun r => ?_
    have hU : IsOpen (Ioo a b ∩ c ⁻¹' (extChartAt I (c r)).source) :=
      ContinuousOn.isOpen_inter_preimage (fun t ht => (hc t ht).continuousAt.continuousWithinAt)
        isOpen_Ioo (isOpen_extChartAt_source (c r))
    have h1 : ∀ u ∈ Ioo a b ∩ c ⁻¹' (extChartAt I (c r)).source,
        HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (extChartAt I (c r) ∘ c) u 0 := fun u hu => by
      have h2 := (mdifferentiableAt_extChartAt (I := I) (x := c r) (y := c u) (by
        rw [← extChartAt_source I]
        exact hu.2)).hasMFDerivAt.comp u (hc u hu.1)
      rwa [ContinuousLinearMap.comp_zero] at h2
    have h2 := Manifold.eventually_eq_of_mfderiv_eq_zero hU
      (fun u hu => (h1 u hu).mdifferentiableAt) (fun u hu => (h1 u hu).mfderiv)
      ⟨r.2, mem_extChartAt_source (c r)⟩
    have h3 := continuous_subtype_val.continuousAt.eventually (h2.and (hU.mem_nhds
      ⟨r.2, mem_extChartAt_source (c r)⟩))
    filter_upwards [h3] with u hu
    exact (extChartAt I (c r)).injOn hu.2.2 (mem_extChartAt_source (c r)) hu.1
  have : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  exact h1.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {W : Set M} {τ : M → ℝ} {q : M → Y}

omit [T2Space M] [CompactSpace M] in
/-- Where the function is `1` its contact field moves the height only. -/
theorem BandedPlane.IsSlabChart.mfderiv_contactField_one (hW : B.IsSlabChart lam α C W τ q)
    (hlam : Manifold.IsSmoothForm (𝓡 2) lam) (hα : IsContactForm o α) {f m : M → ℝ}
    {v : (x : M) → TangentSpace (𝓡 3) x} (hv : IsContactField α f m v) {x : M} (hx : x ∈ W)
    (hf : ∀ᶠ y in 𝓝 x, f y = 1) :
    C * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x (v x)) = 1 ∧
      mfderiv (𝓡 3) (𝓡 2) q x (v x) = 0 := by
  obtain ⟨r, hr⟩ := (hW.bijective hα hlam hx).2 ((C⁻¹ : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  have r1 : C * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x r) = 1 :=
    (congrArg (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => C * p.1) hr).trans
      (mul_inv_cancel₀ hW.pos.ne')
  have r2 : mfderiv (𝓡 3) (𝓡 2) q x r = 0 := congrArg Prod.snd hr
  have h1 : v x = r := by
    refine hv.eq_of_apply_eq hα ?_ fun u => ?_
    · rw [hf.self_of_nhds]
      refine (hW.apply_eq x hx r).trans ?_
      rw [r1, r2]
      exact add_eq_left.2 ((lam (q x)).map_coord_zero 0 rfl)
    · rw [CechDeRham.differential_congr hf, CechDeRham.differential_const]
      refine (add_zero _).trans ((hW.extDeriv_apply hlam hx r u).trans ?_)
      exact (Manifold.extDeriv (𝓡 2) lam (q x)).map_coord_zero (0 : Fin 2) r2
  rw [h1]
  exact ⟨r1, r2⟩

/-- **Legendrian curves are moved off the skeleton of a page** by a contact isotopy that rests near
a given closed set `N` off this page and moves no point far. -/
theorem BandedPlane.IsSlabChart.exists_isContactIsotopy_resting
    (hW : B.IsSlabChart lam α C W τ q) (hlam : B.IsLiouville lam) (hα : IsContactForm o α)
    {P : Set M} (hP : IsCompact P) (hPW : P ⊆ W) {c : ℝ} (hc : ∀ x ∈ P, τ x = c) {N : Set M}
    (hN : IsClosed N) (hNP : Disjoint N P) {O : Set (M × M)} (hO : IsOpen O) (hd : ∀ x, (x, x) ∈ O)
    {κ : Type*} [Finite κ] {γ : κ → ℝ → M} (hγ : ∀ k, IsLegendrianCurve α (γ k)) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧ (∀ᶠ x in 𝓝ˢ N, ∀ t, Φ t x = x) ∧
      (∀ x, (x, Φ 1 x) ∈ O) ∧ ∀ k s, Φ 1 (γ k s) ∈ P → q (Φ 1 (γ k s)) ∉ B.skeleton := by
  have hC := hW.pos
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hN hP.isClosed hNP
  obtain ⟨m, v, hv⟩ := exists_isContactField hα f.contMDiff
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, hΘr⟩ := hv.exists_flow hα.1
  -- points near the closed set are fixed
  have hfix : ∀ᶠ x in 𝓝ˢ N, ∀ t, Θ t x = x := by
    obtain ⟨U, hU, hNU, h0⟩ := eventually_nhdsSet_iff_exists.1 hf0
    refine eventually_nhdsSet_iff_exists.2 ⟨U, hU, hNU, fun x hx t => ?_⟩
    have h0 : ∀ᶠ y in 𝓝 x, f y = 0 := eventually_of_mem (hU.mem_nhds hx) h0
    have hvx : v x = 0 := by
      refine hv.eq_of_apply_eq hα ?_ fun u => ?_
      · exact ((α x).map_coord_zero (0 : Fin 1) rfl).trans h0.self_of_nhds.symm
      · rw [CechDeRham.differential_congr h0, CechDeRham.differential_const]
        exact (add_zero _).trans ((Manifold.extDeriv (𝓡 3) α x).map_coord_zero (0 : Fin 2) rfl)
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hv.contMDiff_field.of_le (by simp)) (hΘc x) (isMIntegralCurve_const hvx) (hΘ0 x)) t
  -- for a short time the page moves in the slab
  set V : Set M := {x | ∀ᶠ y in 𝓝 x, f y = 1} ∩ W with hV
  have hVo : IsOpen V := isOpen_setOfPred_eventually_nhds.inter hW.isOpen
  obtain ⟨U, U', hU, -, hU0, hPU, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hP (hVo.preimage hΘ.continuous) (by
      rintro ⟨_, x⟩ ⟨rfl, hx⟩
      rw [mem_preimage, hΘ0]
      exact ⟨eventually_nhdsSet_iff_forall.1 hf1 x hx, hPW hx⟩)
  obtain ⟨U₁, U₁', hU₁, -, hU₁0, hU₁M, hUO⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_univ (X := M))
      (hO.preimage (continuous_snd.prodMk hΘ.continuous)) (by
        rintro ⟨_, x⟩ ⟨rfl, -⟩
        rw [mem_preimage, hΘ0]
        exact hd x)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (hU.inter hU₁) 0 ⟨hU0 rfl, hU₁0 rfl⟩
  have hmem : ∀ y ∈ P, ∀ r ∈ Ioo (-ε) ε, Θ r y ∈ V := fun y hy r hr =>
    hUV (show (r, y) ∈ U ×ˢ U' from
      ⟨(hεU (by rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt])).1, hPU hy⟩)
  have hval : ∀ y ∈ P, ∀ r ∈ Ioo (-ε) ε,
      q (Θ r y) = q y ∧ C * τ (Θ r y) - r = C * c := fun y hy r hr => by
    have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    have key := fun s hs => hW.mfderiv_contactField_one hlam.isSmoothForm hα hv
      (hmem y hy s hs).2 (hmem y hy s hs).1
    constructor
    · have h1 := eq_of_forall_hasMFDerivAt_zero (I := 𝓡 2) (c := fun s => q (Θ s y)) (a := -ε)
        (b := ε) (fun s hs => ?_) hr h0
      · simpa only [hΘ0] using h1
      · have h2 := HasMFDerivAt.comp s ((hW.contMDiffOn_snd.contMDiffAt (hW.isOpen.mem_nhds
          (hmem y hy s hs).2)).mdifferentiableAt (by simp)).hasMFDerivAt (hΘc y s)
        refine h2.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
        exact (congrArg (mfderiv (𝓡 3) (𝓡 2) q (Θ s y)) (one_smul ℝ (v (Θ s y)))).trans (key s hs).2
    · have h1 := eq_of_forall_hasMFDerivAt_zero (I := 𝓘(ℝ, ℝ)) (c := fun s => C * τ (Θ s y) - s)
        (a := -ε) (b := ε) (fun s hs => ?_) hr h0
      · simpa only [hΘ0, hc y hy, sub_zero] using h1
      · let A : Space3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ (Θ s y)
        let z : Space3 := v (Θ s y)
        have h2 : HasFDerivAt (fun s => τ (Θ s y)) (A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight z)) s :=
          hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp s ((hW.contMDiffOn_fst.contMDiffAt
            (hW.isOpen.mem_nhds (hmem y hy s hs).2)).mdifferentiableAt (by simp)).hasMFDerivAt
              (hΘc y s))
        have h3 : C * A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight z) 1 - 1 = 0 :=
          sub_eq_zero.2 ((congrArg (fun z => C * A z) (one_smul ℝ z)).trans (key s hs).1)
        have h4 := ((h2.hasDerivAt.const_mul C).sub (hasDerivAt_id s)).hasFDerivAt
        rw [h3, ContinuousLinearMap.toSpanSingleton_zero] at h4
        exact h4.hasMFDerivAt
  -- a height that no curve has over the skeleton
  obtain ⟨c', hc', hcc⟩ : ∃ c' ∈ Ioo (c - ε / C) c,
      c' ∉ ⋃ k, (τ ∘ γ k) '' {u | γ k u ∈ W ∧ q (γ k u) ∈ B.skeleton} := by
    by_contra! h
    refine (measure_mono_null h (measure_iUnion_null fun k =>
      hW.volume_image_skeleton hlam (hγ k).contMDiff (hγ k).apply_eq_zero)).not_gt ?_
    simpa using div_pos hε hC
  have hs0 := mul_pos hC (sub_pos.2 hc'.2)
  have hsε : C * (c - c') < ε := by
    have := hc'.1
    rw [sub_lt_comm, lt_div_iff₀ hC] at this
    linarith
  refine ⟨_, (⟨hΘ, hΘ0, hΘr⟩ : IsContactIsotopy α Θ).comp_mul (C * (c - c')),
    hfix.mono fun x hx t => hx _, fun x => ?_, fun k u hu hs => hcc (mem_iUnion.2 ⟨k, u, ?_⟩)⟩
  · refine hUO (show (C * (c - c') * 1, x) ∈ U₁ ×ˢ U₁' from ⟨(hεU ?_).2, hU₁M (mem_univ x)⟩)
    rwa [mem_ball_zero_iff, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
  have h1 : Θ (-(C * (c - c'))) (Θ (C * (c - c') * 1) (γ k u)) = γ k u := by
    rw [← hΘadd, mul_one, neg_add_cancel, hΘ0]
  have hr : -(C * (c - c')) ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have h2 := hmem _ hu _ hr
  obtain ⟨h3, h4⟩ := hval _ hu _ hr
  rw [h1] at h2 h3 h4
  exact ⟨⟨h2.2, h3 ▸ hs⟩, mul_left_cancel₀ hC.ne' (show C * τ (γ k u) = _ by linarith)⟩

end ContactClass
