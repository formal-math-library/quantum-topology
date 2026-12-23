/-
Smooth convergence of fields of endomorphisms of the tangent spaces.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothConvergence.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Smooth convergence of fields of endomorphisms
-/

open Filter Set Bundle
open scoped Manifold ContDiff Topology

namespace Manifold

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {p : Filter ι}
  {J K : ι → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
  {J' K' : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}

/-- A field of endomorphisms is smooth when its matrices in the chart at every point are. -/
theorem contMDiff_endomorphism_iff : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        (E →L[ℝ] E) x (J' x)) ↔
    ∀ x : M, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y => inTangentCoordinates I I id id J' x ((extChartAt I x).symm y))
      (extChartAt I x).target := by
  have hx : ∀ x : M, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        (E →L[ℝ] E) x (J' x)) (chartAt H x).source ↔
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
        (fun y => inTangentCoordinates I I id id J' x ((extChartAt I x).symm y))
        (extChartAt I x).target := fun x => by
    have h := (trivializationAt (E →L[ℝ] E)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) x).contMDiffOn_section_iff
      (IB := I) (n := ∞) (s := J') (chartAt H x).open_source (by simp [hom_trivializationAt])
    rw [h, contMDiffOn_iff_source_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x) subset_rfl]
    have himage : (chartAt H x).extend I '' (chartAt H x).source = (extChartAt I x).target := by
      rw [← extChartAt_source I x]
      exact (extChartAt I x).image_source_eq_target
    rw [himage]
    rfl
  exact ⟨fun h x => (hx x).1 h.contMDiffOn, fun h x =>
    ((hx x).2 (h x)).contMDiffAt (chart_source_mem_nhds H x)⟩

/-- The matrix of an endomorphism in the chart at its own point. -/
theorem inTangentCoordinates_self (x : M) : inTangentCoordinates I I id id J' x x = J' x := by
  ext v
  rw [inTangentCoordinates_eq id id J' (mem_chart_source H x) (mem_chart_source H x)]
  exact ((tangentBundleCore I M).coordChange_self _ _ (mem_achart_source H x) _).trans
    (congrArg (J' x) ((tangentBundleCore I M).coordChange_self _ _ (mem_achart_source H x) v))

/-- The endomorphisms of each tangent space converge. -/
theorem TendstoSmoothlyEndomorphism.tendsto_apply (h : TendstoSmoothlyEndomorphism I J J' p)
    (x : M) : Tendsto (fun i => (J i x : E →L[ℝ] E)) p (𝓝 (J' x)) := by
  have := (h x).tendsto_apply (mem_extChartAt_target x)
  simp only [extChartAt_to_inv, inTangentCoordinates_self] at this
  exact this

/-- Limits are unique. -/
theorem TendstoSmoothlyEndomorphism.unique [p.NeBot] (h : TendstoSmoothlyEndomorphism I J J' p)
    (h' : TendstoSmoothlyEndomorphism I J K' p) : J' = K' :=
  funext fun x => tendsto_nhds_unique (X := E →L[ℝ] E) (h.tendsto_apply x) (h'.tendsto_apply x)

omit [IsManifold I ∞ M] in
/-- The image of a chart is locally closed. -/
theorem isLocallyClosed_extChartAt_target (x : M) : IsLocallyClosed (extChartAt I x).target := by
  rw [extChartAt_target]
  exact ⟨_, _, (chartAt H x).open_target.preimage I.continuous_symm, I.isClosed_range, rfl⟩

variable [FiniteDimensional ℝ E]

/-- Sums converge. -/
theorem TendstoSmoothlyEndomorphism.add (h : TendstoSmoothlyEndomorphism I J J' p)
    (h' : TendstoSmoothlyEndomorphism I K K' p) :
    TendstoSmoothlyEndomorphism I (fun i x => J i x + K i x) (fun x => J' x + K' x) p := by
  intro x
  have := FiniteDimensional.proper_real E
  have hS := uniqueDiffOn_extChartAt_target (I := I) x
  have hc := isLocallyClosed_extChartAt_target (I := I) x
  have h2 := ((h x).prodMk (h' x) hS hc).comp_left hS hc isOpen_univ
    (contDiff_fst.add contDiff_snd).contMDiff.contMDiffOn (mapsTo_univ _ _)
  have e : ∀ (A B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (y : M),
      inTangentCoordinates I I id id (fun x => A x + B x) x y =
        inTangentCoordinates I I id id A x y + inTangentCoordinates I I id id B x y :=
    fun A B y => by
      simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id,
        ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  simp only [e]
  exact h2

/-- Multiples by convergent scalars converge. -/
theorem TendstoSmoothlyEndomorphism.smul {a : ι → ℝ} {b : ℝ} (ha : Tendsto a p (𝓝 b))
    (h : TendstoSmoothlyEndomorphism I J J' p) :
    TendstoSmoothlyEndomorphism I (fun i x => a i • J i x) (fun x => b • J' x) p := by
  intro x
  have := FiniteDimensional.proper_real E
  have hS := uniqueDiffOn_extChartAt_target (I := I) x
  have hc := isLocallyClosed_extChartAt_target (I := I) x
  have h2 := ((tendstoSmoothlyOn_of_tendsto_const ha).prodMk (h x) hS hc).comp_left hS hc
    isOpen_univ (contDiff_fst.smul contDiff_snd).contMDiff.contMDiffOn (mapsTo_univ _ _)
  have e : ∀ (c : ℝ) (A : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (y : M),
      inTangentCoordinates I I id id (fun x => c • A x) x y =
        c • inTangentCoordinates I I id id A x y :=
    fun c A y => by
      simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  simp only [e]
  exact h2

section Charts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : ι → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {J' : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ E] in
/-- The matrix in the chart at a point, by the derivatives of the chart. -/
theorem inTangentCoordinates_extChartAt_symm (x : M) {y : E}
    (hy : y ∈ (chartAt E x).target) :
    inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id J' x ((extChartAt 𝓘(ℝ, E) x).symm y) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) ((chartAt E x).symm y) ∘L J' ((chartAt E x).symm y) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm y := by
  have hs : (chartAt E x).symm y ∈ (chartAt E x).source := (chartAt E x).map_target hy
  have h := inTangentCoordinates_eq_mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (f := id)
    (g := id) (ϕ := J') (x₀ := x) hs hs
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) ((chartAt E x).symm y)
  let B : E →L[ℝ] E := J' ((chartAt E x).symm y)
  let D : E → E →L[ℝ] E := fun z => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z
  exact h.trans (congrArg (fun z => A ∘L B ∘L D z) ((chartAt E x).right_inv hy))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The matrices of an endomorphism in two charts are conjugate by the change of charts. -/
theorem mfderiv_comp_endomorphism_comp_mfderiv {e c : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {y : E} (hy : y ∈ (e.symm.trans c).source) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) ∘L J' (e.symm y) ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y =
      fderiv ℝ (e ∘ c.symm) (c (e.symm y)) ∘L
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm (c (e.symm y))) ∘L J' (c.symm (c (e.symm y))) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (e.symm y))) ∘L fderiv ℝ (c ∘ e.symm) y := by
  have hye : y ∈ e.target := hy.1
  have hyc : e.symm y ∈ c.source := hy.2
  have hn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  have hc' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c (e.symm y) := contMDiffAt_of_mem_maximalAtlas hc hyc
  have hcs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm (c (e.symm y)) :=
    contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hyc)
  have hes : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm y := contMDiffAt_symm_of_mem_maximalAtlas he hye
  have he' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e (c.symm (c (e.symm y))) := by
    rw [c.left_inv hyc]
    exact contMDiffAt_of_mem_maximalAtlas he (e.map_target hye)
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (e.symm y))).comp (fderiv ℝ (c ∘ e.symm) y) := by
    have h := mfderiv_comp y (g := c.symm) (f := c ∘ e.symm) (hcs.mdifferentiableAt (by simp))
      ((hc'.comp y hes).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    have hE : e.symm =ᶠ[𝓝 y] c.symm ∘ c ∘ e.symm := by
      filter_upwards [(e.symm.trans c).open_source.mem_nhds hy] with z hz
      exact (c.left_inv hz.2).symm
    exact (hE.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))).trans h
  have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) =
      (fderiv ℝ (e ∘ c.symm) (c (e.symm y))).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (e.symm y)) := by
    have h := mfderiv_comp (e.symm y) (g := e ∘ c.symm) (f := c)
      ((he'.comp _ hcs).mdifferentiableAt (by simp)) (hc'.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    have hE : e =ᶠ[𝓝 (e.symm y)] (e ∘ c.symm) ∘ c := by
      filter_upwards [c.open_source.mem_nhds hyc] with z hz
      exact congrArg e (c.left_inv hz).symm
    exact (hE.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))).trans h
  let F : M → E →L[ℝ] E := fun q => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q).comp (J' q)
  have h3 : F (c.symm (c (e.symm y))) = F (e.symm y) := congrArg F (c.left_inv hyc)
  let A : E →L[ℝ] E := fderiv ℝ (e ∘ c.symm) (c (e.symm y))
  let B : E →L[ℝ] E := fderiv ℝ (c ∘ e.symm) y
  let S : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (e.symm y))
  let T : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y)
  let K : E →L[ℝ] E := J' (e.symm y)
  ext v
  exact (congrArg (fun u : E => T (K u)) (DFunLike.congr_fun h1 v)).trans
    ((DFunLike.congr_fun h2 (K (S (B v)))).trans
      (congrArg (fun G : E →L[ℝ] E => A (G (S (B v)))) h3.symm))

/-- Convergence in the chart at every point is convergence in every chart. -/
theorem tendstoSmoothlyEndomorphism_iff_chart :
    TendstoSmoothlyEndomorphism 𝓘(ℝ, E) J J' p ↔ ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M,
      TendstoSmoothlyOn 𝓘(ℝ, E →L[ℝ] E)
        (fun i y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) ∘L J i (e.symm y) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y)
        (fun y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) ∘L J' (e.symm y) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y) p e.target := by
  have htarget : ∀ x : M, (extChartAt 𝓘(ℝ, E) x).target = (chartAt E x).target := fun x => by
    simp [mfld_simps]
  refine ⟨fun h e he => .of_locally fun y hy => ?_, fun h x => ?_⟩
  · have := FiniteDimensional.proper_real E
    set c := chartAt E (e.symm y)
    have hO : IsOpen (e.symm.trans c).source := (e.symm.trans c).open_source
    have hyO : y ∈ (e.symm.trans c).source := ⟨hy, mem_chart_source E _⟩
    refine ⟨_, hO, hyO, ?_⟩
    have hset : e.target ∩ (e.symm.trans c).source = (e.symm.trans c).source :=
      inter_eq_right.2 fun z hz => hz.1
    rw [hset]
    have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hθ : ∀ {a b : OpenPartialHomeomorph M E}, a ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M →
        b ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M →
        ContDiffOn ℝ ∞ (b ∘ a.symm) (a.symm.trans b).source := fun ha hb => by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_of_mem_maximalAtlas hb).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas ha).mono fun z hz => hz.1) fun z hz => hz.2
    have hm : MapsTo (c ∘ e.symm) (e.symm.trans c).source (c.symm.trans e).source := fun z hz =>
      ⟨c.map_source hz.2, (congrArg (· ∈ e.source) (c.left_inv hz.2)).mpr (e.map_target hz.1)⟩
    have hA : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (e ∘ c.symm) (c (e.symm z)))
        (e.symm.trans c).source :=
      ((hθ hcm he).fderiv_of_isOpen (c.symm.trans e).open_source (by simp)).comp (hθ he hcm) hm
    have hB : ContDiffOn ℝ ∞ (fderiv ℝ (c ∘ e.symm)) (e.symm.trans c).source :=
      (hθ he hcm).fderiv_of_isOpen hO (by simp)
    have hmat := (h (e.symm y)).comp_right (uniqueDiffOn_extChartAt_target _) hO.uniqueDiffOn
      hO.isLocallyClosed (hθ he hcm) fun z hz => by
        rw [htarget]
        exact (hm hz).1
    have hAB := TendstoSmoothlyOn.const (p := p) (contMDiffOn_iff_contDiffOn.2 (hA.prodMk hB))
    have hΦ : ContDiff ℝ ∞ fun q : ((E →L[ℝ] E) × (E →L[ℝ] E)) × (E →L[ℝ] E) =>
        q.1.1 ∘L q.2 ∘L q.1.2 :=
      (contDiff_fst.comp contDiff_fst).clm_comp
        (contDiff_snd.clm_comp (contDiff_snd.comp contDiff_fst))
    refine ((hAB.prodMk hmat hO.uniqueDiffOn hO.isLocallyClosed).comp_left hO.uniqueDiffOn
      hO.isLocallyClosed isOpen_univ hΦ.contMDiff.contMDiffOn (mapsTo_univ _ _)).congr
      (fun i z hz => ?_) fun z hz => ?_ <;>
    exact (mfderiv_comp_endomorphism_comp_mfderiv he hcm hz).trans
      (congrArg (fun m : E →L[ℝ] E => fderiv ℝ (e ∘ c.symm) (c (e.symm z)) ∘L m ∘L
        fderiv ℝ (c ∘ e.symm) z)
        (inTangentCoordinates_extChartAt_symm (e.symm y) (hm hz).1).symm)
  · rw [htarget]
    exact (h _ (IsManifold.chart_mem_maximalAtlas x)).congr
      (fun i y hy => inTangentCoordinates_extChartAt_symm x hy)
      fun y hy => inTangentCoordinates_extChartAt_symm x hy

end Charts

end Manifold
