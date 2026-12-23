/-
Faces cross the charts transversally.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceDensity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Faces cross the charts transversally

At a point of a face exactly one coordinate of a chart vanishes.  It grows at positive rate with
the scale, and the other coordinates together with a gauge are coordinates of the orientation of
the chart.

## Main results

* `Jacobi.Invariance.Face.exists_wall`
* `Jacobi.Invariance.Face.det_gaugedDerivative_pos`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config configBasis)
open Compactification (Ambient BlowupSpace)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ}

/-- The sign of the determinant is constant along a path of injective maps. -/
theorem det_sign_of_path {f : ℝ → Config t s →L[ℝ] Config t s} {S : Set ℝ}
    (hS : IsPreconnected S) (hf : ∀ v, ContinuousOn (fun r => f r v) S)
    (h : ∀ r ∈ S, Function.Injective (f r)) {ε a b : ℝ} (hε : ε = 1 ∨ ε = -1) (ha : a ∈ S)
    (hb : b ∈ S) (h₀ : 0 < ε * (f a).det) : 0 < ε * (f b).det := by
  have hne : ∀ r ∈ S, (f r).det ≠ 0 := fun r hr h0 =>
    LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2 (h r hr))
  have hd : ContinuousOn (fun r => ε * (f r).det) S :=
    continuousOn_const.mul
      (ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_clm_apply.2 hf))
  by_contra hle
  obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hb ha hd
    (show (0 : ℝ) ∈ Icc (ε * (f b).det) (ε * (f a).det) from ⟨not_lt.1 hle, h₀.le⟩)
  exact hne z hz ((mul_eq_zero.1 hz0).resolve_left (by rcases hε with e | e <;> simp [e]))

/-- Linear maps converge if their values do. -/
theorem tendsto_of_tendsto_apply {f : ℝ → Config t s →L[ℝ] Config t s}
    {f₀ : Config t s →L[ℝ] Config t s}
    (h : ∀ v, Tendsto (fun r => f r v) (𝓝[>] (0 : ℝ)) (𝓝 (f₀ v))) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 f₀) := by
  have hev : f =ᶠ[𝓝[>] (0 : ℝ)] Function.update f 0 f₀ :=
    eventually_nhdsWithin_of_forall fun r hr => (Function.update_of_ne (mem_Ioi.1 hr).ne' _ _).symm
  have hc : ContinuousWithinAt (Function.update f 0 f₀) (Ioi 0) 0 := by
    refine continuousWithinAt_clm_apply.2 fun v => ?_
    simp only [ContinuousWithinAt, Function.update_self]
    exact (h v).congr' (hev.mono fun r hr => congrArg (fun g : Config t s →L[ℝ] Config t s => g v) hr)
  rw [ContinuousWithinAt, Function.update_self] at hc
  exact hc.congr' hev.symm

/-- Linear maps into the coordinates with one row given. -/
def withRow (L : Config t s →L[ℝ] (HalfEdge (Fin t) (Fin s) → ℝ))
    (j : HalfEdge (Fin t) (Fin s)) (ℓ : Config t s →L[ℝ] ℝ) : Config t s →L[ℝ] Config t s :=
  (configVec (t := t) (s := s)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun b => if b = j then ℓ else
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ) b).comp L)

theorem withRow_apply (L : Config t s →L[ℝ] (HalfEdge (Fin t) (Fin s) → ℝ))
    (j : HalfEdge (Fin t) (Fin s)) (ℓ : Config t s →L[ℝ] ℝ) (v : Config t s) :
    withRow L j ℓ v = configVec.symm (Function.update (L v) j (ℓ v)) := by
  rw [withRow, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  refine congrArg configVec.symm (funext fun b => ?_)
  by_cases hb : b = j <;> simp [hb]

namespace Face

variable (F : Face t s) (K : CornerChart (HalfEdge (Fin t) (Fin s)) (compactified Γ u₀ t s))

/-- The coordinates at a scale. -/
def scaled (q : ℝ × Config t s) : HalfEdge (Fin t) (Fin s) → ℝ := K.g (F.point Γ u₀ q)

/-- The rate of growth of a coordinate with the scale. -/
def rate (j : HalfEdge (Fin t) (Fin s)) (c : Config t s) : ℝ :=
  fderiv ℝ (F.scaled K) (0, c) (1, 0) j

variable {F K}

theorem contDiffAt_scaled {c : Config t s} (hc : c ∈ F.chartPoints K) :
    ContDiffAt ℝ ∞ (F.scaled K) (0, c) :=
  (K.contDiffOn_g.contDiffAt (K.isOpen_O.mem_nhds hc.2)).comp (0, c)
    ((F.contDiffOn_point Γ u₀).contDiffAt ((F.isOpen_regular Γ u₀).mem_nhds
      (F.mem_regular Γ u₀ hc.1)))

theorem hasDerivAt_scaled {c : Config t s} (hc : c ∈ F.chartPoints K)
    (j : HalfEdge (Fin t) (Fin s)) :
    HasDerivAt (fun r => F.scaled K (r, c) j) (F.rate K j c) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => F.scaled K (r, c))
      (fderiv ℝ (F.scaled K) (0, c) (1, 0)) 0 :=
    ((contDiffAt_scaled hc).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (f := fun r : ℝ => (r, c)) (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 c))
      rfl
  exact hasDerivAt_pi.1 h1 j

/-- At small scales a point near a face is a configuration in the chart. -/
theorem eventually_config {c : Config t s} (hc : c ∈ F.chartPoints K) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ (r, c) ∈ F.regular Γ u₀ ∧ F.point Γ u₀ (r, c) ∈ K.O := by
  have hP : ContinuousAt (fun r : ℝ => F.point Γ u₀ (r, c)) 0 :=
    ContinuousAt.comp (g := F.point Γ u₀) (f := fun r : ℝ => (r, c))
      ((F.contDiffOn_point Γ u₀).continuousOn.continuousAt
        ((F.isOpen_regular Γ u₀).mem_nhds (F.mem_regular Γ u₀ hc.1)))
      (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [F.eventually_regular Γ u₀ hc.1, Filter.Eventually.filter_mono
    nhdsWithin_le_nhds (hP.preimage_mem_nhds (K.isOpen_O.mem_nhds hc.2))] with r hr hO
  exact ⟨hr.1, hr.2, hO⟩

theorem fderiv_point_eq_comp {c : Config t s} (hc : c ∈ F.chartPoints K) (a : Config t s) :
    fderiv ℝ (fun c => F.point Γ u₀ (0, c)) c a =
      fderiv ℝ K.e (F.coordinates K c) (fderiv ℝ (F.coordinates K) c a) := by
  have he : (fun c => F.point Γ u₀ (0, c)) =ᶠ[𝓝 c] K.e ∘ F.coordinates K := by
    filter_upwards [isOpen_chartPoints.mem_nhds hc] with c' hc'
    exact (K.e_g _ (mem_chart hc')).symm
  rw [he.fderiv_eq, fderiv_comp c ((K.contDiffOn_e.contDiffAt (K.isOpen_U.mem_nhds
    (K.g_mem _ (mem_chart hc)).1)).differentiableAt (by simp))
    ((contDiffAt_coordinates hc).differentiableAt (by simp))]
  rfl

/-- The kernel of the differential of the coordinates along a face. -/
theorem eq_smul_euler_of_fderiv_coordinates {c : Config t s} (hc : c ∈ F.chartPoints K)
    {a : Config t s} (ha : fderiv ℝ (F.coordinates K) c a = 0) :
    ∃ μ : ℝ, a = μ • F.euler c :=
  F.exists_eq_smul_euler hc.1 (by rw [fderiv_point_eq_comp hc, ha, map_zero])

theorem finrank_range_coordinates {c : Config t s} (hc : c ∈ F.chartPoints K) :
    Fintype.card (HalfEdge (Fin t) (Fin s)) ≤
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (F.coordinates K) c).toLinearMap) + 1 := by
  have hle : LinearMap.ker (fderiv ℝ (F.coordinates K) c).toLinearMap ≤ ℝ ∙ F.euler c := fun a ha => by
    obtain ⟨μ, rfl⟩ := eq_smul_euler_of_fderiv_coordinates hc (LinearMap.mem_ker.1 ha)
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have h := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (F.coordinates K) c).toLinearMap
  have h1 : Module.finrank ℝ (LinearMap.ker (fderiv ℝ (F.coordinates K) c).toLinearMap) ≤ 1 :=
    (Submodule.finrank_mono hle).trans (finrank_span_singleton (F.euler_ne_zero hc.1)).le
  rw [Module.finrank_eq_card_basis (configBasis (t := t) (s := s))] at h
  omega

/-- **At a point of a face exactly one coordinate vanishes.** -/
theorem exists_wall {c : Config t s} (hc : c ∈ F.chartPoints K) :
    ∃ j, F.coordinates K c j = 0 ∧ ∀ i ≠ j, 0 < F.coordinates K c i := by
  obtain ⟨hxU, hxp⟩ := K.g_mem _ (mem_chart hc)
  have hex : ∃ j, F.coordinates K c j = 0 := by
    by_contra! hne
    have hinj := (chart_interior_iff K hxU hxp).1 fun h => (hxp h).lt_of_ne (hne h).symm
    rw [K.e_g _ (mem_chart hc)] at hinj
    obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.1 F.two_le
    refine hvw (Option.some.inj (hinj ?_))
    show spherePosition _ _ (some v) = spherePosition _ _ (some w)
    simp [spherePosition, F.position_config_zero, collapsed, hv, hw]
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, fun i hij => (hxp i).lt_of_ne fun hi => ?_⟩
  set R := LinearMap.range (fderiv ℝ (F.coordinates K) c).toLinearMap
  set π : (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.proj i).prod (LinearMap.proj j)
  have hR : R ≤ LinearMap.ker π := by
    rintro _ ⟨a, rfl⟩
    exact LinearMap.mem_ker.2
      (Prod.ext (fderiv_coordinate_eq_zero hc hi.symm a) (fderiv_coordinate_eq_zero hc hj a))
  have hπ : LinearMap.range π = ⊤ := LinearMap.range_eq_top.2 fun q =>
    ⟨Function.update (Function.update 0 i q.1) j q.2, by simp [π, hij]⟩
  have h := LinearMap.finrank_range_add_finrank_ker π
  rw [hπ, finrank_top, Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card]
    at h
  have h2 := Submodule.finrank_mono hR
  have h3 : _ ≤ Module.finrank ℝ R + 1 := finrank_range_coordinates hc
  omega

/-- The coordinates along a face fill the wall. -/
theorem range_coordinates {c : Config t s} (hc : c ∈ F.chartPoints K)
    {j : HalfEdge (Fin t) (Fin s)} (hj : F.coordinates K c j = 0)
    {x : HalfEdge (Fin t) (Fin s) → ℝ} (hx : x j = 0) :
    ∃ a, fderiv ℝ (F.coordinates K) c a = x := by
  set R := LinearMap.range (fderiv ℝ (F.coordinates K) c).toLinearMap
  set π : (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have hR : R ≤ LinearMap.ker π := by
    rintro _ ⟨a, rfl⟩
    exact fderiv_coordinate_eq_zero hc hj a
  have hπ : LinearMap.range π = ⊤ := LinearMap.range_eq_top.2 fun q =>
    ⟨Function.update 0 j q, by simp [π]⟩
  have h := LinearMap.finrank_range_add_finrank_ker π
  rw [hπ, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
  have h3 : _ ≤ Module.finrank ℝ R + 1 := finrank_range_coordinates hc
  have heq : R = LinearMap.ker π := Submodule.eq_of_le_of_finrank_le hR (by omega)
  obtain ⟨a, ha⟩ : x ∈ R := by
    rw [heq]
    exact hx
  exact ⟨a, ha⟩

/-- **The wall coordinate grows with the scale.** -/
theorem rate_pos {c : Config t s} (hc : c ∈ F.chartPoints K) {j : HalfEdge (Fin t) (Fin s)}
    (hj : F.coordinates K c j = 0) : 0 < F.rate K j c := by
  have hd := hasDerivAt_scaled hc j
  have hnn : 0 ≤ F.rate K j c := by
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun r hr => (mem_Ioi.1 hr).ne'))) ?_
    filter_upwards [eventually_config hc] with r hr
    rw [slope_def_field, show F.scaled K (0, c) j = 0 from hj, sub_zero, sub_zero]
    obtain ⟨hinj, he⟩ := F.point_eq_blow Γ u₀ hr.2.1 hr.1
    refine div_nonneg ((K.g_mem _ ⟨?_, hr.2.2⟩).2 j) hr.1.le
    exact (congrArg (· ∈ compactified Γ u₀ t s) he).mpr (blow_mem hinj)
  refine hnn.lt_of_ne fun h0 => ?_
  obtain ⟨hxU, hxp⟩ := K.g_mem _ (mem_chart hc)
  obtain ⟨a, ha⟩ := range_coordinates hc hj (x := fderiv ℝ (F.scaled K) (0, c) (1, 0)) h0.symm
  have hplace : ∀ v ∈ F.A, F.screen (Γ.curve u₀) c v =
      fderiv ℝ (F.basePoint (Γ.curve u₀)) c a := by
    intro v hv
    set f : BlowupSpace t s → Space := fun z => Knot.stereoProj (z.1 (some v))
    have hf : DifferentiableAt ℝ f (F.point Γ u₀ (0, c)) :=
      (((Compactification.contDiffOn_stereoProj.contDiffAt
        ((isOpen_ne_fun (EuclideanSpace.proj (3 : Fin 4)).continuous
          continuous_const).mem_nhds (Knot.stereoInv_apply_three_ne_one _))).comp
        (F.point Γ u₀ (0, c))
        (((contDiff_apply ℝ Ambient (some v)).comp contDiff_fst).contDiffAt))).differentiableAt
          (by simp)
    have hfe : DifferentiableAt ℝ (f ∘ K.e) (F.coordinates K c) := by
      refine DifferentiableAt.comp _ ?_ ((K.contDiffOn_e.contDiffAt
        (K.isOpen_U.mem_nhds hxU)).differentiableAt (by simp))
      rw [coordinates, K.e_g _ (mem_chart hc)]
      exact hf
    have hfv : ∀ q : ℝ × Config t s, F.point Γ u₀ q ∈ compactified Γ u₀ t s ∩ K.O →
        f (K.e (F.scaled K q)) =
          Diagram.knotPosition (Γ.curve u₀) (F.config (Γ.curve u₀) q.1 q.2) v := fun q hq => by
      rw [scaled, K.e_g _ hq]
      exact Knot.stereoProj_stereoInv _
    -- along the scale
    have h1 : HasDerivAt (fun r : ℝ => (f ∘ K.e) (F.scaled K (r, c)))
        (fderiv ℝ (f ∘ K.e) (F.coordinates K c) (fderiv ℝ (F.scaled K) (0, c) (1, 0))) 0 :=
      hfe.hasFDerivAt.comp_hasDerivAt_of_eq (f := fun r : ℝ => F.scaled K (r, c)) (0 : ℝ)
        (((contDiffAt_scaled hc).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
          (f := fun r : ℝ => (r, c)) (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 c)) rfl) rfl
    have h1' : fderiv ℝ (f ∘ K.e) (F.coordinates K c) (fderiv ℝ (F.scaled K) (0, c) (1, 0)) =
        F.screen (Γ.curve u₀) c v := by
      refine uniqueDiffWithinAt_Ici (0 : ℝ) |>.eq_deriv _ h1.hasDerivWithinAt
        (((F.hasDerivAt_position hv).hasDerivWithinAt (s := Ici (0 : ℝ))).congr_of_eventuallyEq
          ?_ ?_)
      · rw [← Ioi_union_left, nhdsWithin_union, EventuallyEq, eventually_sup]
        refine ⟨?_, by simpa using hfv (0, c) (mem_chart hc)⟩
        filter_upwards [eventually_config hc] with r hr
        obtain ⟨hinj, he⟩ := F.point_eq_blow Γ u₀ hr.2.1 hr.1
        have hC : F.point Γ u₀ (r, c) ∈ compactified Γ u₀ t s ∩ K.O :=
          ⟨(congrArg (· ∈ compactified Γ u₀ t s) he).mpr (blow_mem hinj), hr.2.2⟩
        exact hfv (r, c) hC
      · exact hfv (0, c) (mem_chart hc)
    -- along the face
    have h2 : fderiv ℝ (f ∘ K.e ∘ F.coordinates K) c a =
        fderiv ℝ (F.basePoint (Γ.curve u₀)) c a := by
      have he : f ∘ K.e ∘ F.coordinates K =ᶠ[𝓝 c] F.basePoint (Γ.curve u₀) := by
        filter_upwards [isOpen_chartPoints.mem_nhds hc] with c' hc'
        refine (hfv (0, c') (mem_chart hc')).trans ?_
        simp [F.position_config_zero, collapsed, hv]
      rw [he.fderiv_eq]
    rw [← h1', ← h2, ← Function.comp_assoc, fderiv_comp c hfe
      ((contDiffAt_coordinates hc).differentiableAt (by simp)), ContinuousLinearMap.comp_apply, ha]
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.1 F.two_le
  exact hvw (hc.1.1 hv hw ((hplace v hv).trans (hplace w hw).symm))

/-- The rate is homogeneous along the screen. -/
theorem fderiv_rate_euler {c : Config t s} (hc : c ∈ F.chartPoints K)
    (j : HalfEdge (Fin t) (Fin s)) (hd : DifferentiableAt ℝ (F.rate K j) c) :
    fderiv ℝ (F.rate K j) c (F.euler c) = F.rate K j c := by
  have hμ : HasDerivAt (fun μ : ℝ => F.scale μ c) (F.euler c) 1 := by
    rw [funext fun μ => F.scale_eq_add μ c]
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (F.euler c)).const_add (F.scale 0 c)
  have heq : ∀ μ : ℝ, 0 < μ → F.rate K j (F.scale μ c) = μ * F.rate K j c := by
    intro μ hμ0
    have hcμ : F.scale μ c ∈ F.chartPoints K :=
      ⟨F.scale_mem_domain hμ0.ne' hc.1,
        (congrArg (· ∈ K.O) (F.point_scale Γ u₀ hμ0 c)).mpr hc.2⟩
    have h1 := hasDerivAt_scaled hcμ j
    have h2 : HasDerivAt (fun r => F.scaled K (r * μ, c) j) (μ * F.rate K j c) 0 := by
      have := HasDerivAt.comp_of_eq (h₂ := fun r => F.scaled K (r, c) j) (0 : ℝ)
        (hasDerivAt_scaled hc j) ((hasDerivAt_id (0 : ℝ)).mul_const μ) (by simp)
      simpa [mul_comm μ, Function.comp_def] using this
    refine uniqueDiffWithinAt_Ici (0 : ℝ) |>.eq_deriv _ h1.hasDerivWithinAt
      ((h2.hasDerivWithinAt (s := Ici (0 : ℝ))).congr_of_eventuallyEq ?_ ?_)
    · rw [← Ioi_union_left, nhdsWithin_union, EventuallyEq, eventually_sup]
      refine ⟨?_, by simp [scaled, F.point_scale Γ u₀ hμ0 c]⟩
      have hreg : ∀ᶠ r in 𝓝[>] (0 : ℝ), (r * μ, c) ∈ F.regular Γ u₀ :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (ContinuousAt.preimage_mem_nhds
          (f := fun r : ℝ => (r * μ, c))
          ((continuous_id.mul continuous_const).prodMk continuous_const).continuousAt
          ((F.isOpen_regular Γ u₀).mem_nhds (by simpa using F.mem_regular Γ u₀ hc.1)))
      filter_upwards [eventually_config hcμ, hreg] with r hr hr'
      simp only [scaled, (F.point_eq_blow Γ u₀ hr.2.1 hr.1).2,
        (F.point_eq_blow Γ u₀ hr' (mul_pos hr.1 hμ0)).2, config_scale]
    · simp [scaled, F.point_scale Γ u₀ hμ0 c]
  have hlin : HasDerivAt (fun μ : ℝ => μ * F.rate K j c) (F.rate K j c) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (F.rate K j c)
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq (f := fun μ : ℝ => F.scale μ c) (1 : ℝ) hμ
    (F.scale_one c).symm).unique
      (hlin.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds one_pos) heq))

/-- **The orientation of a face in a chart.** -/
theorem det_gaugedDerivative_pos (K : KnotChart Γ u₀ t s) {c : Config t s}
    (hc : c ∈ F.chartPoints K.toCornerChart) {j : HalfEdge (Fin t) (Fin s)}
    (hj : F.coordinates K.toCornerChart c j = 0) {ρ : Config t s → ℝ}
    (hρ : F.IsGauge (Γ.curve u₀) ρ) :
    0 < K.ε * (F.gaugedDerivative K.toCornerChart ρ j c).det := by
  set X := F.scaled K.toCornerChart
  set L : ℝ → Config t s →L[ℝ] (HalfEdge (Fin t) (Fin s) → ℝ) := fun r =>
    (fderiv ℝ X (r, c)).comp (ContinuousLinearMap.inr ℝ ℝ (Config t s))
  set row : ℝ → Config t s →L[ℝ] ℝ := fun r =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ) j).comp (L r)
  have hX : ContDiffAt ℝ ∞ X (0, c) := contDiffAt_scaled hc
  -- the derivative along the face
  have hL0 : L 0 = fderiv ℝ (F.coordinates K.toCornerChart) c :=
    ((hX.differentiableAt (by simp)).hasFDerivAt.comp (f := fun c : Config t s => ((0 : ℝ), c)) c
      ((hasFDerivAt_const (0 : ℝ) c).prodMk (hasFDerivAt_id c))).fderiv.symm
  have hkey : ∀ a, L 0 a = 0 → ∃ μ : ℝ, a = μ • F.euler c := fun a ha =>
    eq_smul_euler_of_fderiv_coordinates hc (by rw [← hL0]; exact ha)
  have hrowj : ∀ a, L 0 a j = 0 := fun a => by
    rw [hL0]
    exact fderiv_coordinate_eq_zero hc hj a
  have hinj0 : ∀ ℓ : Config t s →L[ℝ] ℝ, ℓ (F.euler c) ≠ 0 →
      Function.Injective (withRow (L 0) j ℓ) := by
    intro ℓ hℓ
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    rw [withRow_apply, map_eq_zero_iff _ configVec.symm.injective] at ha
    have hLa : L 0 a = 0 := funext fun b => by
      by_cases hb : b = j
      · rw [hb]
        exact hrowj a
      · simpa [hb] using congrFun ha b
    obtain ⟨μ, rfl⟩ := hkey a hLa
    have := congrFun ha j
    rw [Function.update_self, map_smul, Pi.zero_apply, smul_eq_zero] at this
    rw [this.resolve_right hℓ, zero_smul]
  -- the second derivative
  set D2 := fderiv ℝ (fderiv ℝ X) (0, c)
  have hD2 : HasFDerivAt (fderiv ℝ X) D2 (0, c) :=
    ((hX.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hsymm : ∀ p q, D2 p q = D2 q p :=
    hX.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  have hrate : DifferentiableAt ℝ (F.rate K.toCornerChart j) c ∧
      ∀ a, fderiv ℝ (F.rate K.toCornerChart j) c a = D2 (0, a) (1, 0) j := by
    have hg : HasFDerivAt (fun c' : Config t s => fderiv ℝ X ((0 : ℝ), c'))
        (D2.comp (((0 : Config t s →L[ℝ] ℝ)).prod (ContinuousLinearMap.id ℝ (Config t s)))) c :=
      hD2.comp c ((hasFDerivAt_const (0 : ℝ) c).prodMk (hasFDerivAt_id c))
    have h1 : HasFDerivAt (F.rate K.toCornerChart j) _ c :=
      HasFDerivAt.comp (g := fun y : HalfEdge (Fin t) (Fin s) → ℝ => y j)
        (f := fun c' => fderiv ℝ X ((0 : ℝ), c') (1, 0)) c (hasFDerivAt_apply j _)
        ((ContinuousLinearMap.apply ℝ (HalfEdge (Fin t) (Fin s) → ℝ)
          ((1 : ℝ), (0 : Config t s))).hasFDerivAt.comp c hg)
    exact ⟨h1.differentiableAt, fun a => by rw [h1.fderiv]; rfl⟩
  set α := fderiv ℝ (F.rate K.toCornerChart j) c
  have hα : 0 < α (F.euler c) := by
    rw [show α (F.euler c) = _ from fderiv_rate_euler hc j hrate.1]
    exact rate_pos hc hj
  -- the slope of the row
  have hslope : ∀ a, Tendsto (fun r => r⁻¹ * row r a) (𝓝[>] (0 : ℝ)) (𝓝 (α a)) := by
    intro a
    have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ X (r, c)) (D2 (1, 0)) 0 :=
      hD2.comp_hasDerivAt_of_eq (f := fun r : ℝ => (r, c)) (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 c)) rfl
    have h2 : HasDerivAt (fun r : ℝ => fderiv ℝ X (r, c) (0, a) j) (D2 (1, 0) (0, a) j) 0 :=
      hasDerivAt_pi.1 ((ContinuousLinearMap.apply ℝ (HalfEdge (Fin t) (Fin s) → ℝ)
        ((0 : ℝ), a)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1) j
    rw [hsymm, ← hrate.2] at h2
    refine ((hasDerivAt_iff_tendsto_slope.1 h2).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun r hr => (mem_Ioi.1 hr).ne'))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    rw [slope_def_field, show fderiv ℝ X (0, c) (0, a) j = 0 from hrowj a, sub_zero, sub_zero,
      div_eq_inv_mul]
    rfl
  -- at small scales
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < K.ε * (withRow (L r) j (r⁻¹ • row r)).det := by
    have hdiff : ∀ᶠ r in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ X (r, c) := by
      have h2 : ContDiffAt ℝ 2 X (0, c) := hX.of_le (WithTop.coe_le_coe.2 le_top)
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) (0, c) rfl).eventually
          ((h2.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)))
    filter_upwards [eventually_config hc, hdiff] with r ⟨hr, hreg, hO⟩ hd
    obtain ⟨hinj, he⟩ := F.point_eq_blow Γ u₀ hreg hr
    set c₁ := F.config (Γ.curve u₀) r c
    have hc₁ : c₁ ∈ chartConfigs K.toCornerChart :=
      ⟨hinj, (congrArg (· ∈ K.O) he).mp hO⟩
    set φ : Config t s → Config t s := fun c => configVec.symm (K.g (blow Γ u₀ c))
    have hφ := (chart_derivative K.toCornerChart hc₁).1.differentiableAt (by simp)
    have hcfg : HasFDerivAt (F.config (Γ.curve u₀) r)
        ((fderiv ℝ (F.config (Γ.curve u₀) 1) (F.scale r c)).comp (F.scaleMap r)) c := by
      have h1 : DifferentiableAt ℝ (F.config (Γ.curve u₀) 1) (F.scale r c) :=
        ((((F.contDiff_config Γ u₀).comp (contDiff_const.prodMk contDiff_id))).differentiable
          (n := ∞) (by simp)) _
      rw [funext fun c => F.config_eq_one (Γ.curve u₀) r c]
      exact h1.hasFDerivAt.comp c (F.scaleMap r).hasFDerivAt
    have hXc : HasFDerivAt (fun c' : Config t s => configVec.symm (X (r, c')))
        ((configVec (t := t) (s := s)).symm.toContinuousLinearMap.comp (L r)) c :=
      configVec.symm.hasFDerivAt.comp c (hd.hasFDerivAt.comp c
        (f := fun c' : Config t s => (r, c')) ((hasFDerivAt_const r c).prodMk (hasFDerivAt_id c)))
    have hev : (fun c' : Config t s => configVec.symm (X (r, c'))) =ᶠ[𝓝 c]
        φ ∘ F.config (Γ.curve u₀) r := by
      filter_upwards [ContinuousAt.preimage_mem_nhds (f := fun c' : Config t s => (r, c'))
        (continuous_const.prodMk continuous_id).continuousAt
        ((F.isOpen_regular Γ u₀).mem_nhds hreg)] with c' hc'
      simp only [Function.comp_apply, φ, X, scaled, (F.point_eq_blow Γ u₀ hc' hr).2]
    have hM : ((configVec (t := t) (s := s)).symm.toContinuousLinearMap.comp (L r)) =
        (fderiv ℝ φ c₁).comp
          ((fderiv ℝ (F.config (Γ.curve u₀) 1) (F.scale r c)).comp (F.scaleMap r)) :=
      hXc.unique ((hφ.hasFDerivAt.comp c hcfg).congr_of_eventuallyEq hev)
    have hrow : withRow (L r) j (row r) =
        (configVec (t := t) (s := s)).symm.toContinuousLinearMap.comp (L r) := by
      refine ContinuousLinearMap.ext fun a => ?_
      rw [withRow_apply]
      exact congrArg configVec.symm (Function.update_eq_self j (L r a))
    have hpos : 0 < K.ε * (withRow (L r) j (row r)).det := by
      rw [hrow, hM, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ← mul_assoc]
      exact mul_pos (K.sign c₁ hc₁.1 hc₁.2)
        (mul_pos (F.det_config_pos Γ u₀ _) (F.det_scaleMap_pos hr))
    have hinjr : Function.Injective (withRow (L r) j (row r)) := by
      refine LinearMap.ker_eq_bot.1 (by_contra fun hk => ?_)
      rw [show (withRow (L r) j (row r)).det = 0 from LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk,
        mul_zero] at hpos
      exact lt_irrefl 0 hpos
    refine det_sign_of_path (f := fun θ : ℝ => withRow (L r) j (θ • row r)) (S := Ioi 0)
      isPreconnected_Ioi (fun v => ?_) (fun θ hθ => ?_) K.ε_eq
      (mem_Ioi.2 one_pos) (mem_Ioi.2 (inv_pos.2 hr)) (by simpa using hpos)
    · simp only [withRow_apply, _root_.smul_apply, smul_eq_mul]
      exact (configVec.symm.continuous.comp (continuous_pi fun b => by
        by_cases hb : b = j <;> simp [hb] <;> fun_prop)).continuousOn
    · refine (injective_iff_map_eq_zero _).2 fun a ha => hinjr.eq_iff.1 ?_
      rw [withRow_apply, map_eq_zero_iff _ configVec.symm.injective] at ha
      rw [map_zero, withRow_apply, map_eq_zero_iff _ configVec.symm.injective]
      funext b
      by_cases hb : b = j
      · subst hb
        simpa [(mem_Ioi.1 hθ).ne'] using congrFun ha b
      · simpa [hb] using congrFun ha b
  -- the limit
  have hlim : 0 < K.ε * (withRow (L 0) j α).det := by
    have hLc : ∀ a, Tendsto (fun r => L r a) (𝓝[>] (0 : ℝ)) (𝓝 (L 0 a)) := fun a => by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (((hX.fderiv_right (m := ∞) (by simp)).continuousAt.comp
        (f := fun r : ℝ => (r, c)) (continuous_id.prodMk continuous_const).continuousAt).clm_apply
          continuousAt_const).tendsto
    have ht : Tendsto (fun r => K.ε * (withRow (L r) j (r⁻¹ • row r)).det) (𝓝[>] (0 : ℝ))
        (𝓝 (K.ε * (withRow (L 0) j α).det)) := by
      refine (ContinuousLinearMap.continuous_det.tendsto _).comp ?_ |>.const_mul _
      refine tendsto_of_tendsto_apply fun a => ?_
      simp only [withRow_apply, _root_.smul_apply, smul_eq_mul]
      refine (configVec.symm.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun b => ?_)
      by_cases hb : b = j
      · subst hb
        simpa using hslope a
      · simpa [hb] using tendsto_pi_nhds.1 (hLc a) b
    refine (ge_of_tendsto ht (hsmall.mono fun r hr => hr.le)).lt_of_ne fun h0 => ?_
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.1 ((mul_eq_zero.1 h0.symm).resolve_left
      (by rcases K.ε_eq with e | e <;> simp [e])) (LinearMap.ker_eq_bot.2 (hinj0 α hα.ne'))
  -- towards the gauge
  have hgauge : F.gaugedDerivative K.toCornerChart ρ j c = withRow (L 0) j (fderiv ℝ ρ c) := by
    rw [hL0]
    rfl
  rw [hgauge]
  have h := det_sign_of_path (f := fun θ : ℝ => withRow (L 0) j ((1 - θ) • α + θ • fderiv ℝ ρ c))
    (S := Icc 0 1) isPreconnected_Icc (fun v => ?_) (fun θ hθ => hinj0 _ ?_) K.ε_eq
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (by simpa using hlim)
  · simpa using h
  · simp only [withRow_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    exact (configVec.symm.continuous.comp (continuous_pi fun b => by
      by_cases hb : b = j <;> simp [hb] <;> fun_prop)).continuousOn
  · simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hρ.fderiv_euler F hc.1, mul_one]
    rcases eq_or_lt_of_le hθ.1 with e | e
    · subst e
      simpa using hα.ne'
    · have := mul_nonneg (sub_nonneg.2 hθ.2) hα.le
      linarith

end Face

end Jacobi.Invariance
