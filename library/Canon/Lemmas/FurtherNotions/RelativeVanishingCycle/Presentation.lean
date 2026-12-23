import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Equations of an embedded complex manifold

Near each of its points an embedded complex manifold is the set of zeros of a submersion of the
ambient space, and a holomorphic function on it is the restriction of a function there.

## Main results

* `FurtherNotions.VanishingCycle.exists_isPresentation`: the submersion and the function.
-/

open Function Set Filter Topology Manifold
open scoped ContDiff Manifold

namespace FurtherNotions.VanishingCycle

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [TopologicalSpace H] {I : ModelWithCorners ℂ V H} [TopologicalSpace M]
  [ChartedSpace H M] {j : M → E} {f : M → ℂ}

/-- On the open set `N` the manifold embedded by `j` is the set of zeros of the second component of
the holomorphic map `G`, a submersion, and the first component is the function `f` on it. -/
structure IsPresentation {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (I : ModelWithCorners ℂ V H) (j : M → E) (f : M → ℂ) (N : Set E) (G : E → ℂ × W) : Prop where
  isOpen : IsOpen N
  contDiffOn : ContDiffOn ℂ ω G N
  apply_eq : ∀ m, j m ∈ N → G (j m) = (f m, 0)
  mem_range : ∀ y ∈ N, (G y).2 = 0 → y ∈ range j
  surjective : ∀ y ∈ N, ∀ w, ∃ v, (fderiv ℂ G y v).2 = w
  exists_tangent : ∀ m, j m ∈ N → ∀ v, (fderiv ℂ G (j m) v).2 = 0 →
    ∃ ξ : TangentSpace I m, mvfderiv I j m ξ = v

namespace IsPresentation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {N : Set E} {G : E → ℂ × W}
  (h : IsPresentation I j f N G)
include h

/-- The map has a strict derivative at the points of the open set. -/
theorem hasStrictFDerivAt {y : E} (hy : y ∈ N) : HasStrictFDerivAt G (fderiv ℂ G y) y :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hy)).hasStrictFDerivAt (by simp)

/-- The fibres of the function. -/
theorem mem_image_iff {y : E} (hy : y ∈ N) {z : ℂ} : y ∈ j '' (f ⁻¹' {z}) ↔ G y = (z, 0) := by
  refine ⟨?_, fun hyz => ?_⟩
  · rintro ⟨m, rfl, rfl⟩
    exact h.apply_eq m hy
  · obtain ⟨m, rfl⟩ := h.mem_range y hy (congrArg Prod.snd hyz)
    exact ⟨m, congrArg Prod.fst ((h.apply_eq m hy).symm.trans hyz), rfl⟩

/-- The derivative on tangent vectors of the manifold. -/
theorem fderiv_mvfderiv {m : M} (hm : j m ∈ N) (hj : MDifferentiableAt I 𝓘(ℂ, E) j m)
    (hf : MDifferentiableAt I 𝓘(ℂ) f m) (ξ : TangentSpace I m) :
    fderiv ℂ G (j m) (mvfderiv I j m ξ) = (mvfderiv I f m ξ, 0) := by
  have h1 := (h.hasStrictFDerivAt hm).hasFDerivAt.hasMFDerivAt.comp m hj.hasMFDerivAt
  have h2 : HasMFDerivAt I 𝓘(ℂ, ℂ × W) (fun m => (f m, (0 : W))) m
      ((mfderiv I 𝓘(ℂ) f m).prod 0) :=
    ⟨hf.continuousAt.prodMk continuousAt_const,
      hf.hasMFDerivAt.2.prodMk (hasFDerivWithinAt_const 0 _ _)⟩
  have h3 := hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq
    (eventually_of_mem (hj.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hm)) h.apply_eq))
  exact congrArg (fun A : TangentSpace I m →L[ℂ] ℂ × W => A ξ) h3

end IsPresentation

variable [I.Boundaryless] {m₀ : M}

/-- An embedded complex manifold with a holomorphic function has a presentation near each point; if
the point is critical for the function, then it is so for the first component. -/
theorem exists_isPresentation (hj : IsSmoothEmbedding I 𝓘(ℂ, E) ω j) (hf : ContMDiff I 𝓘(ℂ) ω f)
    {O : Set M} (hO : O ∈ 𝓝 m₀) :
    ∃ (N : Set E) (G : E → ℂ × (hj.isImmersion.isImmersionAt m₀).complement),
      IsPresentation I j f N G ∧ j m₀ ∈ N ∧ (∀ m, j m ∈ N → m ∈ O) ∧
        (mvfderiv I f m₀ = 0 → ∀ v, (fderiv ℂ G (j m₀) v).1 = 0) := by
  set h := hj.isImmersion.isImmersionAt m₀ with hh
  -- the coordinates of the ambient space, adapted to the image
  let e : E → V × h.complement := fun y => h.equiv.symm (h.codChart y)
  let φ := h.domChart.extend I
  have hφ : φ.source = h.domChart.source := h.domChart.extend_source
  have hje : ∀ x ∈ φ.target, h.codChart (j (φ.symm x)) = h.equiv (x, 0) := fun x hx =>
    h.writtenInCharts hx
  have he : ∀ m ∈ h.domChart.source, e (j m) = (φ m, 0) := fun m hm => by
    have h1 := hje (φ m) (φ.map_source (hφ ▸ hm))
    rw [φ.left_inv (hφ ▸ hm)] at h1
    exact (congrArg h.equiv.symm h1).trans (h.equiv.symm_apply_apply _)
  have hes : ContDiffOn ℂ ω e h.codChart.source :=
    h.equiv.symm.contDiff.comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas))
  have hφs : ContMDiffOn 𝓘(ℂ, V) I ω φ.symm φ.target := by
    rw [h.domChart.extend_target']
    exact contMDiffOn_extend_symm h.domChart_mem_maximalAtlas
  have hφt : IsOpen φ.target := h.domChart.isOpen_extend_target
  obtain ⟨T, hT, hTO⟩ : ∃ T ∈ 𝓝 (j m₀), j ⁻¹' T ⊆ O ∩ h.domChart.source := by
    have h1 : O ∩ h.domChart.source ∈ 𝓝 m₀ :=
      inter_mem hO (h.domChart.open_source.mem_nhds h.mem_domChart_source)
    rw [hj.isEmbedding.isInducing.nhds_eq_comap] at h1
    exact mem_comap.1 h1
  let G : E → ℂ × h.complement := fun y => (f (φ.symm (e y).1), (e y).2)
  let N : Set E := (h.codChart.source ∩ e ⁻¹' (φ.target ×ˢ univ)) ∩ interior T
  have hNo : IsOpen N := (hes.continuousOn.isOpen_inter_preimage h.codChart.open_source
    (hφt.prod isOpen_univ)).inter isOpen_interior
  have hNm : ∀ m, j m ∈ N → m ∈ O ∧ m ∈ h.domChart.source := fun m hm =>
    hTO (show j m ∈ T from interior_subset hm.2)
  have heN : ContDiffOn ℂ ω e N := hes.mono fun y hy => hy.1.1
  have hfφ : ContDiffOn ℂ ω (f ∘ φ.symm) φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hφs)
  have hG : ContDiffOn ℂ ω G N :=
    (hfφ.comp (contDiff_fst.comp_contDiffOn heN) fun y hy => hy.1.2.1).prodMk
      (contDiff_snd.comp_contDiffOn heN)
  have hm₀ : j m₀ ∈ N := by
    refine ⟨⟨h.mem_codChart_source, ?_⟩, mem_interior_iff_mem_nhds.2 hT⟩
    rw [mem_preimage, he m₀ h.mem_domChart_source]
    exact ⟨φ.map_source (hφ ▸ h.mem_domChart_source), trivial⟩
  -- the coordinates have an inverse
  have hed : ∀ y ∈ N, HasFDerivAt e (fderiv ℂ e y) y := fun y hy =>
    ((heN.contDiffAt (hNo.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hGd : ∀ y ∈ N, HasFDerivAt G (fderiv ℂ G y) y := fun y hy =>
    ((hG.contDiffAt (hNo.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hGe : ∀ y ∈ N, ∀ v, (fderiv ℂ G y v).2 = (fderiv ℂ e y v).2 := fun y hy v =>
    congrArg (fun A : E →L[ℂ] h.complement => A v) ((hGd y hy).snd.unique (hed y hy).snd)
  let ψ : V × h.complement → E := fun x => h.codChart.symm (h.equiv x)
  have hψ : ∀ y ∈ N, HasFDerivAt ψ (fderiv ℂ ψ (e y)) (e y) := fun y hy => by
    have h1 : ContDiffOn ℂ ω h.codChart.symm h.codChart.target := contMDiffOn_iff_contDiffOn.1
      (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
    have h2 : h.codChart.target ∈ 𝓝 (h.equiv (e y)) := by
      rw [show h.equiv (e y) = h.codChart y from h.equiv.apply_symm_apply _]
      exact h.codChart.open_target.mem_nhds (h.codChart.map_source hy.1.1)
    exact (((h1.contDiffAt h2).differentiableAt (by simp)).comp (e y)
      h.equiv.differentiableAt).hasFDerivAt
  have hψe : ∀ y ∈ N, ψ (e y) = y := fun y hy => by
    change h.codChart.symm (h.equiv (h.equiv.symm (h.codChart y))) = y
    rw [h.equiv.apply_symm_apply, h.codChart.left_inv hy.1.1]
  have hψe' : ∀ y ∈ N, ∀ v, fderiv ℂ ψ (e y) (fderiv ℂ e y v) = v := fun y hy v => by
    have h1 := ((hψ y hy).comp y (hed y hy)).unique ((hasFDerivAt_id y).congr_of_eventuallyEq
      (eventually_of_mem (hNo.mem_nhds hy) hψe))
    exact congrArg (fun A : E →L[ℂ] E => A v) h1
  have heψ' : ∀ y ∈ N, ∀ x, fderiv ℂ e y (fderiv ℂ ψ (e y) x) = x := fun y hy x => by
    have h1 : HasFDerivAt (e ∘ ψ) _ (e y) :=
      HasFDerivAt.comp (e y) (by rw [hψe y hy]; exact hed y hy) (hψ y hy)
    have h2 : h.equiv ⁻¹' h.codChart.target ∈ 𝓝 (e y) := by
      refine h.equiv.continuous.continuousAt.preimage_mem_nhds ?_
      rw [show h.equiv (e y) = h.codChart y from h.equiv.apply_symm_apply _]
      exact h.codChart.open_target.mem_nhds (h.codChart.map_source hy.1.1)
    have h3 := h1.unique ((hasFDerivAt_id (e y)).congr_of_eventuallyEq
      (eventually_of_mem h2 fun x hx => (congrArg h.equiv.symm (h.codChart.right_inv hx)).trans
        (h.equiv.symm_apply_apply x)))
    exact congrArg (fun A : V × h.complement →L[ℂ] V × h.complement => A x) h3
  refine ⟨N, G, ⟨hNo, hG, fun m hm => ?_, fun y hy hy2 => ?_, fun y hy w => ?_,
    fun m hm v hv => ?_⟩, hm₀, fun m hm => (hNm m hm).1, fun hc v => ?_⟩
  · simp only [G, he m (hNm m hm).2, φ.left_inv (hφ ▸ (hNm m hm).2)]
  · have hm : φ.symm (e y).1 ∈ h.domChart.source := hφ ▸ φ.map_target hy.1.2.1
    refine ⟨φ.symm (e y).1, h.codChart.injOn (h.source_subset_preimage_source hm) hy.1.1
      (h.equiv.symm.injective ?_)⟩
    change e (j (φ.symm (e y).1)) = e y
    rw [he _ hm, φ.right_inv hy.1.2.1]
    exact Prod.ext rfl hy2.symm
  · exact ⟨fderiv ℂ ψ (e y) (0, w), by rw [hGe y hy, heψ' y hy]⟩
  · have hm' := (hNm m hm).2
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ φ.target, φ.symm x = m :=
      ⟨φ m, φ.map_source (hφ ▸ hm'), φ.left_inv (hφ ▸ hm')⟩
    have hex : e (j (φ.symm x)) = (x, 0) := by rw [he _ hm', φ.right_inv hx]
    have h1 : HasFDerivAt (j ∘ φ.symm)
        ((fderiv ℂ ψ (x, 0)).comp (ContinuousLinearMap.inl ℂ V h.complement)) x := by
      have h2 := hψ _ hm
      rw [hex] at h2
      refine (h2.comp x (hasFDerivAt_prodMk_left x 0)).congr_of_eventuallyEq ?_
      filter_upwards [hφt.mem_nhds hx] with z hz
      have hz' : φ.symm z ∈ h.domChart.source := hφ ▸ φ.map_target hz
      change j (φ.symm z) = h.codChart.symm (h.equiv (z, 0))
      rw [← hje z hz, h.codChart.left_inv (h.source_subset_preimage_source hz')]
    have h2 := mfderiv_comp x ((hj.contMDiff _).mdifferentiableAt (by simp))
      ((hφs.contMDiffAt (hφt.mem_nhds hx)).mdifferentiableAt (by simp))
    refine ⟨mfderiv 𝓘(ℂ, V) I φ.symm x (fderiv ℂ e (j (φ.symm x)) v).1, ?_⟩
    have h3 := congrArg (fun A : V →L[ℂ] E => A (fderiv ℂ e (j (φ.symm x)) v).1)
      ((h2.symm.trans mfderiv_eq_fderiv).trans h1.fderiv)
    refine h3.trans ?_
    have h4 : fderiv ℂ e (j (φ.symm x)) v = ((fderiv ℂ e (j (φ.symm x)) v).1, 0) :=
      Prod.ext rfl ((hGe _ hm v).symm.trans hv)
    have h5 := hψe' _ hm v
    rw [hex, h4] at h5
    exact h5
  · have hx : φ m₀ ∈ φ.target := φ.map_source (hφ ▸ h.mem_domChart_source)
    have h1 : mvfderiv I f (φ.symm (φ m₀)) = 0 := by
      rw [φ.left_inv (hφ ▸ h.mem_domChart_source)]
      exact hc
    have h2 : fderiv ℂ (f ∘ φ.symm) (φ m₀) = 0 := by
      have h3 := mvfderiv_comp (φ m₀) ((hf _).mdifferentiableAt (by simp))
        ((hφs.contMDiffAt (hφt.mem_nhds hx)).mdifferentiableAt (by simp))
      rw [h1] at h3
      exact mfderiv_eq_fderiv.symm.trans (h3.trans (ContinuousLinearMap.zero_comp _))
    have h3 : HasFDerivAt (f ∘ φ.symm) (fderiv ℂ (f ∘ φ.symm) (φ m₀)) (e (j m₀)).1 := by
      rw [he m₀ h.mem_domChart_source]
      exact ((hfφ.contDiffAt (hφt.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h4 := h3.comp (j m₀) (hed _ hm₀).fst
    rw [h2, ContinuousLinearMap.zero_comp] at h4
    exact congrArg (fun A : E →L[ℂ] ℂ => A v) ((hGd _ hm₀).fst.unique h4)

end FurtherNotions.VanishingCycle
