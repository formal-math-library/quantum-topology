/-
Equations of a submanifold with the same metric on their branched double covers.
-/
import Canon.Lemmas.Analysis.IsometryExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.CoverRoots
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootEquation

/-!
# Metrics on branched double covers

A metric off a submanifold of codimension two may become smooth on the double cover which is
branched along the zeros of an equation of the submanifold.  It then determines the equation up to a
factor and complex conjugation, because an isometry off the branch points is smooth there.

## Main definitions

* `FurtherProofs.Orbifold.IsCoverChart`: branched double covers in coordinates.
* `FurtherProofs.Orbifold.IsCoverMetricAt`: metrics on them.

## Main result

* `FurtherProofs.Orbifold.isConformalAt_of_isCoverMetricAt`: two equations with the same metric.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M] {f g : M → ℂ}
  {x : M} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {t : M → T} {P : ℂ × T → M}

/-- The map `P` is the double cover which is branched along the zeros of `f`, in coordinates: the
first one is the root of `f`, and the others are the coordinates `t` of `M`. -/
structure IsCoverChart (J : ModelWithCorners ℝ F K) (f : M → ℂ) (t : M → T) (P : ℂ × T → M)
    (x : M) : Prop where
  contMDiffAt : ∀ᶠ q in 𝓝 (0, t x), ContMDiffAt 𝓘(ℝ, ℂ × T) J ∞ P q
  eq : ∀ᶠ q in 𝓝 (0, t x), f (P q) = q.1 ^ 2 ∧ t (P q) = q.2
  apply_eq : ∀ᶠ z in 𝓝 x, ∀ v, v ^ 2 = f z → P (v, t z) = z

/-- Branched double covers in coordinates. -/
theorem exists_isCoverChart [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ M]
    [FiniteDimensional ℝ T] (hT : finrank ℝ F = finrank ℝ T + 2)
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f z) (h0 : f x = 0)
    (ht : ∀ᶠ z in 𝓝 x, ContMDiffAt J 𝓘(ℝ, T) ∞ t z)
    (h : ∀ v : TangentSpace J x, mfderiv J 𝓘(ℝ, ℂ) f x v = 0 → mfderiv J 𝓘(ℝ, T) t x v = 0 →
      v = 0) : ∃ P, IsCoverChart J f t P x := by
  obtain ⟨Φ, hx, hΦ⟩ := isLocalDiffeomorphAt_prodMk hT hf ht h
  have h1 : Φ x = (0, t x) := (hΦ hx).symm.trans (Prod.ext h0 rfl)
  have h2 : ∀ᶠ q : ℂ × T in 𝓝 (0, t x), (q.1 ^ 2, q.2) ∈ Φ.target := by
    have hc : Continuous fun q : ℂ × T => (q.1 ^ 2, q.2) := by fun_prop
    refine hc.continuousAt.eventually (Φ.open_target.mem_nhds ?_)
    simpa [← h1] using Φ.map_source hx
  refine ⟨fun q => Φ.symm (q.1 ^ 2, q.2), ?_, ?_, ?_⟩
  · filter_upwards [h2] with q hq
    exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hq)).comp q
      ((contDiff_fst.pow 2).contMDiff.prodMk contDiff_snd.contMDiff).contMDiffAt
  · filter_upwards [h2] with q hq
    exact Prod.ext_iff.1 ((hΦ (Φ.map_target hq)).trans (Φ.right_inv hq))
  · filter_upwards [Φ.open_source.mem_nhds hx] with z hz v hv
    exact (congrArg (fun c => Φ.symm (c, t z)) hv).trans
      ((congrArg Φ.symm (hΦ hz)).trans (Φ.left_inv hz))

theorem IsCoverChart.apply_zero (hP : IsCoverChart J f t P x) (h0 : f x = 0) : P (0, t x) = x :=
  hP.apply_eq.self_of_nhds 0 (by rw [h0, zero_pow two_ne_zero])

/-- The derivative of the double cover is injective along the coordinates `t`. -/
theorem IsCoverChart.eventually_eq_zero (hP : IsCoverChart J f t P x) (h0 : f x = 0)
    (ht : ∀ᶠ z in 𝓝 x, ContMDiffAt J 𝓘(ℝ, T) ∞ t z) :
    ∀ᶠ q in 𝓝 (0, t x), ∀ u : ℂ × T, mfderiv 𝓘(ℝ, ℂ × T) J P q u = 0 → u.2 = 0 := by
  have h1 := hP.contMDiffAt.self_of_nhds.continuousAt.eventually ((hP.apply_zero h0).symm ▸ ht)
  filter_upwards [h1, hP.contMDiffAt, hP.eq.eventually_nhds] with q h1 h2 h3 u hu
  have h4 : t ∘ P =ᶠ[𝓝 q] Prod.snd := h3.mono fun q hq => hq.2
  have h5 := mfderiv_comp q (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))
  rw [h4.mfderiv_eq, mfderiv_eq_fderiv, fderiv_snd] at h5
  refine (congrArg (fun L : ℂ × T →L[ℝ] T => L u) h5).trans ?_
  exact (congrArg (mfderiv J 𝓘(ℝ, T) t _) hu).trans (map_zero _)

/-- The scalar products `h` are smooth at `q`.  Where the first coordinate is not zero they are
those of the metric with the squares of lengths `l`, pulled back by `P`. -/
structure IsCoverMetricAt (J : ModelWithCorners ℝ F K) (l : (z : M) → TangentSpace J z → ℝ)
    (P : ℂ × T → M) (h : ℂ × T → ℂ × T →L[ℝ] ℂ × T →L[ℝ] ℝ) (q : ℂ × T) : Prop where
  contDiffAt : ContDiffAt ℝ ∞ h q
  symm (u v : ℂ × T) : h q u v = h q v u
  pos {u : ℂ × T} : u ≠ 0 → 0 < h q u u
  eq (u : ℂ × T) : q.1 ≠ 0 → h q u u = l (P q) (mfderiv 𝓘(ℝ, ℂ × T) J P q u)

variable [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ M] [FiniteDimensional ℝ T]

/-- **Equations with the same metric on their branched double covers** agree up to a factor and
conjugation. -/
theorem isConformalAt_of_isCoverMetricAt (hT : finrank ℝ F = finrank ℝ T + 2)
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f z) (hfx : f x = 0)
    (hfs : Surjective (mfderiv J 𝓘(ℝ, ℂ) f x))
    (hg : ∀ᶠ z in 𝓝 x, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ g z) (hgx : g x = 0)
    (hgs : Surjective (mfderiv J 𝓘(ℝ, ℂ) g x)) (h0 : ∀ᶠ z in 𝓝 x, f z = 0 ↔ g z = 0)
    (ht : ∀ᶠ z in 𝓝 x, ContMDiffAt J 𝓘(ℝ, T) ∞ t z) {P' : ℂ × T → M} (hP : IsCoverChart J f t P x)
    (hP' : IsCoverChart J g t P' x) {l : (z : M) → TangentSpace J z → ℝ}
    {h h' : ℂ × T → ℂ × T →L[ℝ] ℂ × T →L[ℝ] ℝ}
    (hh : ∀ᶠ q in 𝓝 (0, t x), IsCoverMetricAt J l P h q)
    (hh' : ∀ᶠ q in 𝓝 (0, t x), IsCoverMetricAt J l P' h' q) : IsConformalAt J g f x := by
  have hx := hP.apply_zero hfx
  have hP0 := (hP.eventually_eq_zero hfx ht).self_of_nhds
  have h1 : IsRootAt 𝓘(ℝ, ℂ × T) J P f Prod.fst (0, t x) :=
    ⟨hP.contMDiffAt, .of_forall fun q => contDiff_fst.contMDiff.contMDiffAt,
      hP.eq.mono fun q hq => hq.1.symm, fun v hv hv' => by
        rw [mfderiv_eq_fderiv, fderiv_fst] at hv'
        exact Prod.ext hv' (hP0 v hv)⟩
  have hPe := hP.eq
  have hPm := hP.contMDiffAt
  have hPe' := hP'.apply_eq
  have hPm' := hP'.contMDiffAt
  generalize t x = s at *
  subst hx
  obtain ⟨v, hv⟩ := h1.exists_root hf hfx hfs hg hgs (h0.mono fun z hz => hz.1)
  have hv0 : v (0, s) = 0 := (pow_eq_zero_iff two_ne_zero).1 (hv.self_of_nhds.1.trans hgx)
  set φ : ℂ × T → ℂ × T := fun q => (v q, q.2) with hφ
  have hφ0 : φ (0, s) = (0, s) := Prod.ext hv0 rfl
  have hφc : ContinuousAt φ (0, s) := hv.self_of_nhds.2.1.prodMk continuousAt_snd
  have hPc : ContinuousAt P (0, s) := hPm.self_of_nhds.continuousAt
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (hh'.and hPm')
  have h2 : ∀ᶠ q in 𝓝 (0, s), φ q ∈ V ∧ P' (φ q) = P q := by
    have h2 := hφc.eventually_mem (hVo.mem_nhds (hφ0.symm ▸ hxV))
    filter_upwards [h2, hPc.eventually hPe', hv, hPe] with q h3 h4 h5 h6
    exact ⟨h3, (congrArg (fun s => P' (v q, s)) h6.2.symm).trans (h4 _ h5.1)⟩
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
    (((hh.and h2).and (hv.and hPm)).and (hPe.and (hPc.eventually h0)))
  have h3 {q : ℂ × T} (hq : q ∈ U) (hq0 : q.1 ≠ 0) : ContDiffAt ℝ ∞ φ q :=
    ((hU q hq).1.2.1.2.2 hq0).contDiffAt.prodMk contDiffAt_snd
  have h4 {q : ℂ × T} (hq : q ∈ U) (hq0 : q.1 ≠ 0) (u : ℂ × T) :
      h' (φ q) (fderiv ℝ φ q u) (fderiv ℝ φ q u) = h q u u := by
    have h5 : (φ q).1 ≠ 0 := fun h5 => by
      have h6 := (hU q hq).1.2.1.1.symm
      rw [show v q = 0 from h5, zero_pow two_ne_zero, ← (hU q hq).2.2, (hU q hq).2.1.1] at h6
      exact hq0 ((pow_eq_zero_iff two_ne_zero).1 h6)
    rw [(hV _ (hU q hq).1.1.2.1).1.eq _ h5, (hU q hq).1.1.1.eq u hq0]
    have h6 : P' ∘ φ =ᶠ[𝓝 q] P := by
      filter_upwards [hUo.mem_nhds hq] with r hr using (hU r hr).1.1.2.2
    have h7 := mfderiv_comp q ((hV _ (hU q hq).1.1.2.1).2.mdifferentiableAt (by simp))
      ((h3 hq hq0).contMDiffAt.mdifferentiableAt (by simp))
    rw [h6.mfderiv_eq, mfderiv_eq_fderiv] at h7
    have h8 {z : M} (hz : z = P q) (u : F) : l z u = l (P q) u := by
      subst hz
      rfl
    exact (h8 (hU q hq).1.1.2.2 _).trans (congrArg (l (P q)) (DFunLike.congr_fun h7 u).symm)
  have h5 : ContDiffOn ℝ ∞ φ U := by
    refine contDiffOn_of_isometry_off_plane rfl hUo hVo (g := h) (h := h')
      (fun q hq => (hU q hq).1.1.1.contDiffAt.contDiffWithinAt)
      (fun q hq u => (hU q hq).1.1.1.pos) (fun q hq => (hV q hq).1.contDiffAt.contDiffWithinAt)
      (fun q hq => (hV q hq).1.symm) (fun q hq u => (hV q hq).1.pos)
      (l := ContinuousLinearMap.fst ℝ ℂ T) Prod.fst_surjective
      (fun q hq => ((hU q hq).1.2.1.2.1.prodMk continuousAt_snd).continuousWithinAt)
      (fun q hq => (hU q hq).1.1.2.1) (fun q hq => (h3 hq.1 hq.2).contDiffWithinAt)
      fun q hq hq0 u u' => ?_
    have h5 := h4 hq hq0 (u + u')
    simp only [map_add, add_apply, h4 hq hq0 u, h4 hq hq0 u'] at h5
    have h6 := (hV _ (hU q hq).1.1.2.1).1.symm (fderiv ℝ φ q u) (fderiv ℝ φ q u')
    have h7 := (hU q hq).1.1.1.symm u u'
    linarith
  have h6 {u : ℂ × T} (hu : fderiv ℝ φ (0, s) u = 0) : u = 0 := by
    by_contra hu0
    have h7 : ContinuousAt (fun q => fderiv ℝ φ q u) (0, s) :=
      ((h5.contDiffAt (hUo.mem_nhds hxU)).fderiv_right (m := ∞) le_rfl).continuousAt.clm_apply
        continuousAt_const
    have h8 := ((hφ0 ▸ hh'.self_of_nhds.contDiffAt.continuousAt).comp hφc).clm_apply h7
    have h9 : ContinuousAt (fun q => h q u u) (0, s) :=
      (hh.self_of_nhds.contDiffAt.continuousAt.clm_apply continuousAt_const).clm_apply
        continuousAt_const
    have h10 : Tendsto (fun c : ℂ => (c, s)) (𝓝[≠] 0) (𝓝 (0, s)) :=
      (Continuous.prodMk_left s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h11 := tendsto_nhds_unique_of_eventuallyEq ((h8.clm_apply h7).tendsto.comp h10)
      (h9.tendsto.comp h10) (by
        filter_upwards [h10.eventually (hUo.mem_nhds hxU), self_mem_nhdsWithin] with c hc hc0
        exact h4 hc hc0 u)
    rw [hu, map_zero] at h11
    exact (hh.self_of_nhds.pos hu0).ne h11
  have h7 : ∀ᶠ q in 𝓝 (0, s), ContMDiffAt 𝓘(ℝ, ℂ × T) 𝓘(ℝ, ℂ) ∞ v q := by
    filter_upwards [hUo.mem_nhds hxU] with q hq
    exact (contDiffAt_fst.comp q (h5.contDiffAt (hUo.mem_nhds hq))).contMDiffAt
  refine h1.isConformalAt (w := Prod.fst) (v := v) ⟨hPm, h7, hv.mono fun q hq => hq.1, ?_⟩ ?_ hf
    (fun _ => hfs) hg fun _ => hgs
  · intro u hu hu'
    have h8 := h7.self_of_nhds.contDiffAt.differentiableAt (by simp)
    rw [mfderiv_eq_fderiv] at hu'
    refine h6 ?_
    rw [hφ, (h8.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv]
    exact Prod.ext hu' (hP0 u hu)
  · rw [finrank_prod, Complex.finrank_real_complex, hT, add_comm]

end FurtherProofs.Orbifold
