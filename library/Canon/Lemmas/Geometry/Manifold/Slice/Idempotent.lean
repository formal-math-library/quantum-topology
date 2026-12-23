/-
Fixed point sets of smooth idempotent maps of Banach manifolds have slices.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fixed point sets of smooth idempotents

Let `r` be a smooth map of an open set `U` of a manifold modelled on a Banach space into itself
with `r ∘ r = r`. At a fixed point `p` the differential `P` is idempotent, and read in a chart
around `p` with `p` at `0` the map `x ↦ P (r x) + (1 - P) (x - r x)` is a local diffeomorphism
which carries `r` to `P`. Hence the fixed points of `r` have slice data at `p` with model space
the range of `P`; when they are locally compact that range has finite dimension.

## Main statements

* `Manifold.mfderiv_comp_self_of_idempotent`: the differential at a fixed point is idempotent.
* `Manifold.nonempty_sliceAt_fixedPoints`: the slice data.
* `Manifold.range_mfderiv_eq_range_param`, `Manifold.finrank_range_mfderiv_of_mem_slice`: at every
  fixed point in a slice the range of the differential is the tangent space of the slice.
* `Manifold.finiteDimensional_range_mfderiv_of_locallyCompact`: local compactness of the fixed
  points bounds the range.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {r : M → M} {U : Set M} {p : M}

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The differential of an idempotent at a fixed point is idempotent. -/
theorem mfderiv_comp_self_of_idempotent (hU : IsOpen U) (hr : ContMDiffOn I I ∞ r U)
    (hrr : ∀ x ∈ U, r (r x) = r x) (hp : p ∈ U) (hrp : r p = p) (v : E) :
    (mfderiv I I r p : E →L[ℝ] E) ((mfderiv I I r p : E →L[ℝ] E) v) =
      (mfderiv I I r p : E →L[ℝ] E) v := by
  have hd : MDifferentiableAt I I r p :=
    (hr.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hev : r ∘ r =ᶠ[𝓝 p] r := eventually_of_mem (hU.mem_nhds hp) hrr
  have h := mfderiv_comp_apply_of_eq (g := r) (f := r) p hd hd hrp v
  rw [hev.mfderiv_eq] at h
  exact h.symm

variable [CompleteSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Slices of the fixed points of an idempotent.** At a fixed point the fixed points of a
smooth idempotent have slice data with any model space isomorphic to the range of the
differential. -/
theorem nonempty_sliceAt_fixedPoints (hU : IsOpen U) (hr : ContMDiffOn I I ∞ r U)
    (hrU : MapsTo r U U) (hrr : ∀ x ∈ U, r (r x) = r x) (hp : p ∈ U) (hrp : r p = p)
    (e : F ≃L[ℝ] LinearMap.range (mfderiv I I r p : E →L[ℝ] E).toLinearMap) :
    Nonempty (SliceAt I F {z | z ∈ U ∧ r z = z} p) := by
  set P : E →L[ℝ] E := (mfderiv I I r p : E →L[ℝ] E) with hP
  have hPP : ∀ v, P (P v) = P v := mfderiv_comp_self_of_idempotent hU hr hrr hp hrp
  set φ := extChartAt I p with hφ
  set a := φ p with ha
  -- the idempotent read in the chart
  set W : Set M := U ∩ φ.source ∩ r ⁻¹' φ.source with hW
  have hUφ : IsOpen (U ∩ φ.source) := hU.inter (isOpen_extChartAt_source p)
  have hWo : IsOpen W :=
    (hr.mono inter_subset_left).continuousOn.isOpen_inter_preimage hUφ
      (isOpen_extChartAt_source p)
  set W' : Set E := φ.target ∩ φ.symm ⁻¹' W with hW'
  have hW'o : IsOpen W' := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) hWo
  set f : E → E := φ ∘ r ∘ φ.symm with hf
  have hfs : ContDiffOn ℝ ∞ f W' := by
    refine ContMDiffOn.contDiffOn ?_
    refine (contMDiffOn_extChartAt (x := p)).comp
      (hr.comp ((contMDiffOn_extChartAt_symm p).mono inter_subset_left)
        fun y hy => hy.2.1.1) fun y hy => ?_
    rw [← extChartAt_source I]
    exact hy.2.2
  have hfW : MapsTo f W' W' := by
    rintro y ⟨-, hy⟩
    have h2 : r (φ.symm y) ∈ φ.source := hy.2
    refine ⟨φ.map_source h2, ?_⟩
    show φ.symm (φ (r (φ.symm y))) ∈ W
    rw [φ.left_inv h2]
    exact ⟨⟨hrU hy.1.1, h2⟩, by rw [mem_preimage, hrr _ hy.1.1]; exact h2⟩
  have hff : ∀ y ∈ W', f (f y) = f y := by
    rintro y ⟨-, hy⟩
    show φ (r (φ.symm (φ (r (φ.symm y))))) = φ (r (φ.symm y))
    rw [φ.left_inv (show r (φ.symm y) ∈ φ.source from hy.2), hrr _ hy.1.1]
  have hps : p ∈ φ.source := mem_extChartAt_source p
  have haW : a ∈ W' := by
    refine ⟨φ.map_source hps, ?_⟩
    show φ.symm (φ p) ∈ W
    rw [φ.left_inv hps]
    exact ⟨⟨hp, hps⟩, by rw [mem_preimage, hrp]; exact hps⟩
  have hfa : f a = a := by
    show φ (r (φ.symm (φ p))) = φ p
    rw [φ.left_inv hps, hrp]
  have hfd : HasFDerivAt f P a := by
    have hd : DifferentiableAt ℝ f a :=
      ((hfs.contDiffAt (hW'o.mem_nhds haW)).differentiableAt (by simp))
    have h1 : P = fderiv ℝ f a := by
      rw [hP, MDifferentiableAt.mfderiv ((hr.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt
        (by simp))]
      simp only [writtenInExtChartAt, hrp, I.range_eq_univ, fderivWithin_univ]
      rfl
    rw [h1]
    exact hd.hasFDerivAt
  -- the straightening
  set σ : E → E := fun y => P (f y - a) + ((y - f y) - P (y - f y)) with hσ
  have hσs : ContDiffOn ℝ ∞ σ W' :=
    (P.contDiff.comp_contDiffOn (hfs.sub contDiffOn_const)).add
      ((contDiffOn_id.sub hfs).sub (P.contDiff.comp_contDiffOn (contDiffOn_id.sub hfs)))
  have hσd : HasFDerivAt σ (ContinuousLinearMap.id ℝ E) a := by
    have h1 := (P.hasFDerivAt.comp a (hfd.sub_const a)).add
      (((hasFDerivAt_id a).sub hfd).sub (P.hasFDerivAt.comp a ((hasFDerivAt_id a).sub hfd)))
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [hPP]
  have hσP : ∀ y ∈ W', P (σ y) = P (f y - a) := fun y _ => by
    show P (P (f y - a) + ((y - f y) - P (y - f y))) = _
    rw [map_add, map_sub P (y - f y), hPP, hPP, sub_self, add_zero]
  have hσf : ∀ y ∈ W', σ (f y) = P (σ y) := fun y hy => by
    rw [hσP y hy]
    show P (f (f y) - a) + ((f y - f (f y)) - P (f y - f (f y))) = _
    rw [hff y hy, sub_self, map_zero, sub_self, add_zero]
  obtain ⟨Φ, haΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓘(ℝ, E))
    (J := 𝓘(ℝ, E)) (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hW'o.mem_nhds haW)
      fun y hy => ((hσs.contDiffAt (hW'o.mem_nhds hy)).contMDiffAt))
    (x := a) (f := σ) (by
      rw [mfderiv_eq_fderiv, hσd.fderiv]
      exact Function.bijective_id)
  set Ω : Set E := (W' ∩ Φ.source) ∩ f ⁻¹' Φ.source with hΩ
  have hΩo : IsOpen Ω := (hfs.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (hW'o.inter Φ.open_source) Φ.open_source
  -- coordinates on the range
  let π : E →L[ℝ] F := e.symm.toContinuousLinearMap.comp
    (P.codRestrict (LinearMap.range P.toLinearMap) fun v => LinearMap.mem_range_self _ v)
  let ι : F →L[ℝ] E := (LinearMap.range P.toLinearMap).subtypeL.comp e.toContinuousLinearMap
  have hιπ : ∀ v, ι (π v) = P v := fun v => by
    show ((e (e.symm ⟨P v, LinearMap.mem_range_self _ v⟩)).1 : E) = P v
    rw [e.apply_symm_apply]
  have hπι : ∀ v, π (ι v) = v := fun v => by
    apply e.injective
    obtain ⟨w, hw⟩ := (e v).2
    refine Subtype.ext ?_
    show ((e (e.symm ⟨P (e v).1, LinearMap.mem_range_self _ _⟩)).1 : E) = (e v).1
    rw [e.apply_symm_apply]
    show P (e v).1 = (e v).1
    rw [← hw]
    exact hPP w
  have hPι : ∀ v, P (ι v) = ι v := fun v => by rw [← hιπ, hπι]
  set D : Set M := φ.source ∩ φ ⁻¹' Ω with hD
  have hDW : ∀ z ∈ D, z ∈ W := fun z hz => by
    have := hz.2.1.1.2
    rwa [mem_preimage, φ.left_inv hz.1] at this
  set V : Set F := ι ⁻¹' (Φ.target ∩ Φ.invFun ⁻¹' Ω) with hV
  have hVo : IsOpen V :=
    (Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hΩo).preimage
      ι.continuous
  refine ⟨{
    U := D
    V := V
    proj := fun z => π (φ (r z) - a)
    param := fun v => φ.symm (Φ.invFun (ι v))
    isOpen_U := isOpen_extChartAt_preimage' p hΩo
    isOpen_V := hVo
    mem_U := ⟨hps, ⟨haW, haΦ⟩, by rw [mem_preimage, show f (φ p) = a from hfa]; exact haΦ⟩
    contMDiffOn_proj := ?_
    contMDiffOn_param := ?_
    proj_param := ?_
    param_proj := ?_ }⟩
  · have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (φ ∘ r) D :=
      (contMDiffOn_extChartAt (x := p)).comp (hr.mono fun z hz => (hDW z hz).1.1)
        fun z hz => by rw [← extChartAt_source I]; exact (hDW z hz).2
    exact π.contMDiff.comp_contMDiffOn
      ((contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn h1)
  · exact (contMDiffOn_extChartAt_symm p).comp
      (Φ.contMDiffOn_invFun.comp ι.contMDiff.contMDiffOn fun v hv => hv.1)
      fun v hv => hv.2.1.1.1
  · rintro v ⟨hvT, hy⟩
    set y := Φ.invFun (ι v) with hy'
    obtain ⟨⟨hyW, hyΦ⟩, hfyΦ⟩ := hy
    have hσy : σ y = ι v := (hΦ hyΦ).trans (Φ.right_inv' hvT)
    have hfy : f y = y := by
      refine Φ.toPartialEquiv.injOn hfyΦ hyΦ ?_
      show Φ (f y) = Φ y
      rw [← hΦ hfyΦ, ← hΦ hyΦ, hσf y hyW, hσy, hPι]
    set x := φ.symm y with hx
    have hxs : x ∈ φ.source := φ.map_target hyW.1
    have hφx : φ x = y := φ.right_inv hyW.1
    have hrx : r x = x := φ.injOn hyW.2.2 hxs (by rw [hφx]; exact hfy)
    refine ⟨⟨⟨hyW.2.1.1, hrx⟩, hxs, ?_⟩, ?_⟩
    · rw [mem_preimage, hφx]
      exact ⟨⟨hyW, hyΦ⟩, hfyΦ⟩
    · rw [show φ (r x) = f y from rfl]
      have h2 : ι (π (f y - a)) = ι v := by rw [hιπ, ← hσP y hyW, hσy, hPι]
      rw [← hπι (π (f y - a)), h2, hπι]
  · rintro z ⟨⟨-, hrz⟩, hzD⟩
    obtain ⟨hzs, hzΩ⟩ := hzD
    set y := φ z with hy
    obtain ⟨⟨hyW, hyΦ⟩, hfyΦ⟩ : y ∈ Ω := hzΩ
    have hfy : f y = y := by
      show φ (r (φ.symm (φ z))) = φ z
      rw [φ.left_inv hzs, hrz]
    have hσy : σ y = ι (π (φ (r z) - a)) := by
      rw [hιπ, hrz]
      show P (f y - a) + ((y - f y) - P (y - f y)) = _
      rw [hfy, sub_self, map_zero, sub_self, add_zero]
    have hT : ι (π (φ (r z) - a)) ∈ Φ.target := by
      rw [← hσy, hΦ hyΦ]; exact Φ.map_source' hyΦ
    have hinv : Φ.invFun (ι (π (φ (r z) - a))) = y := by
      rw [← hσy, hΦ hyΦ]; exact Φ.left_inv' hyΦ
    exact ⟨⟨hT, by rw [mem_preimage, hinv]; exact ⟨⟨hyW, hyΦ⟩, hfyΦ⟩⟩,
      by rw [hinv, hy, φ.left_inv hzs]⟩

/-- If the fixed points of a smooth idempotent form a locally compact space, the range of its
differential at a fixed point has finite dimension. -/
theorem finiteDimensional_range_mfderiv_of_locallyCompact (hU : IsOpen U)
    (hr : ContMDiffOn I I ∞ r U) (hrU : MapsTo r U U) (hrr : ∀ x ∈ U, r (r x) = r x)
    (hp : p ∈ U) (hrp : r p = p) [LocallyCompactSpace {z | z ∈ U ∧ r z = z}] :
    FiniteDimensional ℝ (LinearMap.range (mfderiv I I r p : E →L[ℝ] E).toLinearMap) := by
  let P : E →L[ℝ] E := (mfderiv I I r p : E →L[ℝ] E)
  let R : Submodule ℝ E := LinearMap.range P.toLinearMap
  show FiniteDimensional ℝ R
  obtain ⟨d⟩ := nonempty_sliceAt_fixedPoints (F := R) hU hr hrU hrr hp hrp
    (ContinuousLinearEquiv.refl ℝ R)
  let p' : {z | z ∈ U ∧ r z = z} := ⟨p, hp, hrp⟩
  set c := SliceAt.chart (p := p') d
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds
    (c.open_source.mem_nhds (d.mem_chart_source (p := p')))
  have hnhds : c '' K ∈ 𝓝 (c p') := c.image_mem_nhds (SliceAt.mem_chart_source (p := p') d) hK
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hcomp : IsCompact (c '' K) := hKc.image_of_continuousOn (c.continuousOn.mono hKs)
  exact FiniteDimensional.of_isCompact_closedBall ℝ (half_pos hρ)
    (hcomp.of_isClosed_subset Metric.isClosed_closedBall
      ((Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball))


omit [I.Boundaryless] [CompleteSpace E] [IsManifold I ∞ M] in
/-- At a fixed point in slice data of the fixed points the range of the differential of the
idempotent is the range of the differential of the parametrisation, which is injective. -/
theorem range_mfderiv_eq_range_param (hU : IsOpen U) (hr : ContMDiffOn I I ∞ r U)
    (hrU : MapsTo r U U) (hrr : ∀ x ∈ U, r (r x) = r x)
    (d : SliceAt I F {z | z ∈ U ∧ r z = z} p) {z : M} (hzU : z ∈ U) (hrz : r z = z)
    (hzd : z ∈ d.U) :
    LinearMap.range (mfderiv 𝓘(ℝ, F) I d.param (d.proj z) : F →L[ℝ] E).toLinearMap =
        LinearMap.range (mfderiv I I r z : E →L[ℝ] E).toLinearMap ∧
      Function.Injective (mfderiv 𝓘(ℝ, F) I d.param (d.proj z) : F →L[ℝ] E) := by
  set v := d.proj z
  obtain ⟨hv, hvz⟩ := d.param_proj z ⟨⟨hzU, hrz⟩, hzd⟩
  have hpar : MDifferentiableAt 𝓘(ℝ, F) I d.param v :=
    (d.contMDiffOn_param.contMDiffAt (d.isOpen_V.mem_nhds hv)).mdifferentiableAt (by simp)
  have hrd : MDifferentiableAt I I r z :=
    (hr.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)
  have hproj : MDifferentiableAt I 𝓘(ℝ, F) d.proj z :=
    (d.contMDiffOn_proj.contMDiffAt (d.isOpen_U.mem_nhds hzd)).mdifferentiableAt (by simp)
  have h1 : r ∘ d.param =ᶠ[𝓝 v] d.param := by
    filter_upwards [d.isOpen_V.mem_nhds hv] with w hw
    exact (d.proj_param w hw).1.1.2
  have h2 : d.param ∘ (d.proj ∘ r) =ᶠ[𝓝 z] r := by
    filter_upwards [hU.mem_nhds hzU, hrd.continuousAt.preimage_mem_nhds
      (d.isOpen_U.mem_nhds (hrz.symm ▸ hzd))] with w hw hw'
    exact (d.param_proj (r w) ⟨⟨hrU hw, hrr w hw⟩, hw'⟩).2
  have h3 : d.proj ∘ d.param =ᶠ[𝓝 v] id := by
    filter_upwards [d.isOpen_V.mem_nhds hv] with w hw
    exact (d.proj_param w hw).2
  refine ⟨le_antisymm ?_ ?_, fun a b hab => ?_⟩
  · rintro _ ⟨w, rfl⟩
    have h := mfderiv_comp_apply_of_eq (g := r) (f := d.param) v hrd hpar hvz w
    rw [h1.mfderiv_eq] at h
    exact ⟨_, h.symm⟩
  · rintro _ ⟨w, rfl⟩
    have hpr : MDifferentiableAt I 𝓘(ℝ, F) (d.proj ∘ r) z :=
      MDifferentiableAt.comp z (hrz.symm ▸ hproj) hrd
    have h := mfderiv_comp_apply_of_eq (g := d.param) (f := d.proj ∘ r) z hpar hpr
      (congrArg d.proj hrz) w
    rw [h2.mfderiv_eq] at h
    exact ⟨_, h.symm⟩
  · have ha := mfderiv_comp_apply_of_eq (g := d.proj) (f := d.param) v hproj hpar hvz a
    have hb := mfderiv_comp_apply_of_eq (g := d.proj) (f := d.param) v hproj hpar hvz b
    rw [h3.mfderiv_eq, mfderiv_id] at ha hb
    exact ha.trans ((congrArg (mfderiv I 𝓘(ℝ, F) d.proj z) hab).trans hb.symm)

omit [I.Boundaryless] [CompleteSpace E] [IsManifold I ∞ M] in
/-- The range of the differential of an idempotent has the same dimension at all fixed points in
slice data with a finite-dimensional model. -/
theorem finrank_range_mfderiv_of_mem_slice [FiniteDimensional ℝ F] (hU : IsOpen U)
    (hr : ContMDiffOn I I ∞ r U) (hrU : MapsTo r U U) (hrr : ∀ x ∈ U, r (r x) = r x)
    (d : SliceAt I F {z | z ∈ U ∧ r z = z} p) {z : M} (hzU : z ∈ U) (hrz : r z = z)
    (hzd : z ∈ d.U) :
    FiniteDimensional ℝ (LinearMap.range (mfderiv I I r z : E →L[ℝ] E).toLinearMap) ∧
      Module.finrank ℝ (LinearMap.range (mfderiv I I r z : E →L[ℝ] E).toLinearMap) =
        Module.finrank ℝ F := by
  obtain ⟨he, hinj⟩ := range_mfderiv_eq_range_param hU hr hrU hrr d hzU hrz hzd
  let L : F →ₗ[ℝ] E :=
    (mfderiv 𝓘(ℝ, F) I d.param (d.proj z) : F →L[ℝ] E).toLinearMap
  let P : Submodule ℝ E := LinearMap.range (mfderiv I I r z : E →L[ℝ] E).toLinearMap
  show FiniteDimensional ℝ P ∧ Module.finrank ℝ P = Module.finrank ℝ F
  rw [show P = LinearMap.range L from he.symm]
  exact ⟨inferInstance, LinearMap.finrank_range_of_inj (f := L) hinj⟩

end Manifold
