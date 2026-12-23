/-
The cone over a chart of the sphere.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Cones over charts

A chart `q` of the sphere on an open set `V` of `ℂ × ℝ` gives the coordinates
`(w, ρ + i z) ↦ ρ • q (w, z)` of `ℝ⁴` over the cone of its image.  The slice `z = 0` is the cone
over the plane of the chart, and the vector `(0, I)` goes to the vertical of the chart scaled by
the radius.

## Main definitions and results

* `Lasagna.Saddle.coneChart`, `Lasagna.Saddle.coneDomain`: the coordinates and their domain.
* `Lasagna.Saddle.exists_coneHomeomorph`: they are smooth coordinates.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Module Metric
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna.Saddle

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-- The coordinates `(w, ρ + i z) ↦ ρ • q (w, z)`. -/
def coneChart (q : Slice → S3) (p : ℂ × ℂ) : E4 := p.2.re • (q (p.1, p.2.im) : E4)

/-- Their domain: `(w, z)` in the chart and `ρ` positive. -/
def coneDomain (V : Set Slice) : Set (ℂ × ℂ) := {p | (p.1, p.2.im) ∈ V ∧ 0 < p.2.re}

/-- The differential of the chart into `ℝ⁴`. -/
def chartDiff (q : Slice → S3) (s : Slice) : Slice →L[ℝ] E4 := fderiv ℝ (fun x => (q x : E4)) s

variable {q : Slice → S3} {V : Set Slice}

theorem isOpen_coneDomain (hV : IsOpen V) : IsOpen (coneDomain V) :=
  (hV.preimage (continuous_fst.prodMk (Complex.continuous_im.comp continuous_snd))).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))

/-- The radius is the norm. -/
theorem norm_coneChart {p : ℂ × ℂ} (hp : p ∈ coneDomain V) : ‖coneChart q p‖ = p.2.re := by
  rw [coneChart, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hp.2.le]

/-- The coordinates on a slice point. -/
theorem coneChart_lift (w : ℂ) (ρ : ℝ) :
    coneChart q (w, (ρ : ℂ)) = ρ • (q (w, 0) : E4) := by
  simp [coneChart]

theorem injOn_coneChart (hq : InjOn q V) : InjOn (coneChart q) (coneDomain V) := by
  intro p hp p' hp' e
  have hn : p.2.re = p'.2.re := by rw [← norm_coneChart hp, e, norm_coneChart hp']
  have e' := hq hp.1 hp'.1 (Subtype.ext (smul_right_injective E4 hp.2.ne'
    (show p.2.re • (q (p.1, p.2.im) : E4) = p.2.re • (q (p'.1, p'.2.im) : E4) from
      e.trans (by rw [coneChart, hn]))))
  exact Prod.ext (congrArg (fun s : Slice => s.1) e')
    (Complex.ext hn (congrArg (fun s : Slice => s.2) e'))

theorem contDiffOn_chart (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V) :
    ContDiffOn ℝ ∞ (fun x => (q x : E4)) V := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contMDiffOn_iff_contDiffOn.1 ((contMDiff_coe_sphere (m := ∞)).comp_contMDiffOn hq)

theorem contDiffOn_coneChart (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V) :
    ContDiffOn ℝ ∞ (coneChart q) (coneDomain V) :=
  ((Complex.reCLM.contDiff.comp contDiff_snd).contDiffOn).smul
    ((contDiffOn_chart hq).comp
      ((contDiff_fst.prodMk (Complex.imCLM.contDiff.comp contDiff_snd)).contDiffOn)
      fun _ hp => hp.1)

variable (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V)

include hV hq

/-- The differential of the chart is the vector of the differential into the sphere. -/
theorem chartDiff_apply {s : Slice} (hs : s ∈ V) (v : Slice) :
    chartDiff q s v = mvfderiv (𝓡 3) ((↑) : S3 → E4) (q s)
      (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q s v) := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := mfderiv_comp s (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) (q s))
    ((hq.contMDiffAt (hV.mem_nhds hs)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

/-- The differential of the chart is orthogonal to the point. -/
theorem inner_chartDiff {s : Slice} (hs : s ∈ V) (v : Slice) :
    ⟪(q s : E4), chartDiff q s v⟫ = 0 := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [chartDiff_apply hV hq hs]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
    (range_mvfderiv_subtypeVal (n := 3) (q s) ▸ ⟨_, rfl⟩)

/-- The differential of the coordinates. -/
theorem fderiv_coneChart {p : ℂ × ℂ} (hp : p ∈ coneDomain V) (v : ℂ × ℂ) :
    fderiv ℝ (coneChart q) p v = v.2.re • (q (p.1, p.2.im) : E4) +
      p.2.re • chartDiff q (p.1, p.2.im) (v.1, v.2.im) := by
  have hre : HasFDerivAt (fun x : ℂ × ℂ => x.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have hL : HasFDerivAt (fun x : ℂ × ℂ => ((x.1, x.2.im) : Slice))
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) p :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).hasFDerivAt
  have hq' : HasFDerivAt (fun x => (q x : E4)) (chartDiff q (p.1, p.2.im)) (p.1, p.2.im) :=
    (((contDiffOn_chart hq).contDiffAt (hV.mem_nhds hp.1)).differentiableAt (by simp)).hasFDerivAt
  have h := hre.smul (hq'.comp p hL)
  rw [show fderiv ℝ (coneChart q) p = _ from h.fderiv]
  simp [add_comm]

variable (hd : ∀ s ∈ V, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q s))

include hd

/-- The differential of the chart is injective. -/
theorem injective_chartDiff {s : Slice} (hs : s ∈ V) : Injective (chartDiff q s) := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro a b h
  rw [chartDiff_apply hV hq hs, chartDiff_apply hV hq hs] at h
  exact hd s hs (injective_mvfderiv_subtypeVal_sphere (n := 3) (q s) h)

/-- The coordinates are local diffeomorphisms. -/
theorem bijective_fderiv_coneChart {p : ℂ × ℂ} (hp : p ∈ coneDomain V) :
    Bijective (fderiv ℝ (coneChart q) p) := by
  have hi : Injective (fderiv ℝ (coneChart q) p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [fderiv_coneChart hV hq hp] at hv
    have h1 := congrArg (fun x => ⟪(q (p.1, p.2.im) : E4), x⟫) hv
    simp [inner_add_right, real_inner_smul_right, inner_chartDiff hV hq hp.1,
      norm_eq_of_mem_sphere] at h1
    rw [h1, zero_smul, zero_add, smul_eq_zero_iff_right hp.2.ne'] at hv
    have h2 := injective_chartDiff hV hq hd hp.1 (hv.trans (map_zero _).symm)
    exact Prod.ext (congrArg (fun s : Slice => s.1) h2)
      (Complex.ext h1 (congrArg (fun s : Slice => s.2) h2))
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (coneChart q) p).toLinearMap) (by simp)).1 hi⟩

/-- **The coordinates of the cone.** -/
theorem exists_coneHomeomorph (hinj : InjOn q V) :
    ∃ Ψ : OpenPartialHomeomorph (ℂ × ℂ) E4, Ψ.source = coneDomain V ∧
      (∀ p, Ψ p = coneChart q p) ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target := by
  have hW := isOpen_coneDomain hV
  have hloc : ∀ p ∈ coneDomain V, ∃ Γ : OpenPartialHomeomorph (ℂ × ℂ) E4, p ∈ Γ.source ∧
      Γ.source ⊆ coneDomain V ∧ (∀ x, Γ x = coneChart q x) ∧
      ContDiffOn ℝ ∞ Γ.symm Γ.target := by
    intro p hp
    let A : (ℂ × ℂ) ≃L[ℝ] E4 := (LinearEquiv.ofBijective
      (fderiv ℝ (coneChart q) p).toLinearMap
      (bijective_fderiv_coneChart hV hq hd hp)).toContinuousLinearEquiv
    have hA : (A : ℂ × ℂ →L[ℝ] E4) = fderiv ℝ (coneChart q) p :=
      ContinuousLinearMap.ext fun _ => rfl
    obtain ⟨Γ, h1, h2, h3, -, h4⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hW hp
      (contDiffOn_coneChart hq) (A := A)
      (hA ▸ (((contDiffOn_coneChart hq).contDiffAt (hW.mem_nhds hp)).differentiableAt
        (by simp)).hasFDerivAt)
    exact ⟨Γ, h1, h2, h3, h4⟩
  let e : PartialEquiv (ℂ × ℂ) E4 := (injOn_coneChart hinj).toPartialEquiv _ _
  have ho : IsOpenMap ((coneDomain V).domRestrict (coneChart q)) := by
    intro U hU
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨⟨p, hp⟩, hpU, rfl⟩
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨Γ, h1, h2, h3, -⟩ := hloc p hp
    exact ⟨Γ '' (Γ.source ∩ U'), fun _ ⟨x, hx, e⟩ => ⟨⟨x, h2 hx.1⟩, hx.2, (h3 x).symm.trans e⟩,
      Γ.isOpen_image_source_inter hU', p, ⟨h1, hpU⟩, h3 p⟩
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e
    (contDiffOn_coneChart hq).continuousOn ho hW, rfl, fun _ => rfl, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Γ, h1, h2, h3, h4⟩ := hloc p hp
  have ht : coneChart q p ∈ Γ.target := h3 p ▸ Γ.map_source h1
  refine ((h4.contDiffAt (Γ.open_target.mem_nhds ht)).congr_of_eventuallyEq
    ?_).contDiffWithinAt
  filter_upwards [Γ.open_target.mem_nhds ht] with y hy
  have hs : Γ.symm y ∈ Γ.source := Γ.map_target hy
  have he : coneChart q (Γ.symm y) = y := (h3 _).symm.trans (Γ.right_inv hy)
  calc e.symm y = e.symm (e (Γ.symm y)) := congrArg e.symm he.symm
    _ = Γ.symm y := e.left_inv (h2 hs)

end Lasagna.Saddle

end
