/-
Parallel sections in a parallel frame and systems of frames on open stars.
-/
import Canon.Lemmas.Gauge.TorsionExistence.FlatCalculus
import Canon.Lemmas.Gauge.ReidemeisterTorsion.StarPrimitives

/-!
# Parallel sections and systems of frames

A parallel section of the adjoint bundle has locally constant coordinates in a parallel frame.
So on a connected open set inside the domain of a frame the parallel sections are the
combinations of the frame, and a triangulation whose open stars lie in such domains carries a
system of frames (`Gauge.IsReidemeisterTorsion.IsFrameSystem`).  With local frames the functions
with constant coordinates in a system of frames are smooth closed forms of degree zero, and every
closed form of degree zero on the open stars has constant coordinates.

## Main results

* `Gauge.IsParallelFrameOn.exists_eq_sum_smul`: parallel sections on connected open sets.
* `Gauge.IsReidemeisterTorsion.exists_isFrameSystem`: existence of systems of frames.
* `Gauge.HasLocalFrames.isLieForm_zeroForm`: parallel sections are smooth closed forms.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A function is differentiable in a chart when it is differentiable on the manifold, read as a
form of degree zero. -/
theorem differentiableWithinAt_formInChart_zeroForm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) :
    DifferentiableWithinAt ℝ (Manifold.formInChartB I x fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) (range I)
      (extChartAt I x x) :=
  ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E V
    (Fin 0)).toContinuousLinearEquiv.differentiable.differentiableAt).comp_differentiableWithinAt _
    hf.differentiableWithinAt_writtenInExtChartAt

/-- On a manifold without boundary a function with vanishing derivative on an open set is
locally constant there. -/
theorem eventually_eq_of_mfderiv_eq_zero [I.Boundaryless] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V} {U : Set M} (hU : IsOpen U)
    (hf : ∀ y ∈ U, HasMFDerivAt I 𝓘(ℝ, V) f y (0 : TangentSpace I y →L[ℝ] V)) {x : M}
    (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, f y = f x := by
  set φ := extChartAt I x with hφ
  have hV : IsOpen (φ.target ∩ φ.symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV (φ x)
    ⟨mem_extChartAt_target x, by rw [mem_preimage, hφ, extChartAt_to_inv]; exact hx⟩
  have hd : ∀ z ∈ Metric.ball (φ x) ε, HasFDerivAt (f ∘ φ.symm) (0 : E →L[ℝ] V) z := by
    intro z hz
    have h1 : MDifferentiableAt 𝓘(ℝ, E) I φ.symm z :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds (hball hz).1)).mdifferentiableAt (by simp)
    have h2 := ((hf _ (hball hz).2).comp z h1.hasMFDerivAt)
    exact (h2.congr_mfderiv (ContinuousLinearMap.zero_comp _)).hasFDerivAt
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt (I := I) x).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)]
    with y hy hyb
  have h := (convex_ball (φ x) ε).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
    (fun z hz => (hd z hz).hasFDerivWithinAt) (fun z _ => by simp)
    (Metric.mem_ball_self hε) hyb
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  simpa only [Function.comp_apply, hφ, extChartAt_to_inv, (extChartAt I x).left_inv hy] using h

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {U V : Set M} {e : Fin r → M → 𝔸}

/-- The form of degree zero of a parallel section is annihilated by the covariant derivative. -/
theorem covariantExtDeriv_zeroForm_eq_zero {s : M → 𝔸} (hs : s ∈ parallelSections A V) {x : M}
    (hx : x ∈ V) :
    A.covariantExtDeriv
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (s y)) x =
        0 := by
  obtain ⟨-, h2, h3⟩ := (hs x).2 hx
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  rw [hv, A.covariantExtDeriv_constOfIsEmpty_apply s x h2, h3]
  simp

/-- Restricted by zero outside a smaller open set, a frame gives parallel sections. -/
theorem IsParallelFrameOn.indicator_mem_parallelSections (h : IsParallelFrameOn A B U e)
    (hV : IsOpen V) (hVU : V ⊆ U) (i : Fin r) : V.indicator (e i) ∈ parallelSections A V := by
  intro x
  refine ⟨fun hx => Set.indicator_of_notMem hx _, fun hx => ?_⟩
  have hev : V.indicator (e i) =ᶠ[𝓝 x] e i := by
    filter_upwards [hV.mem_nhds hx] with y hy using Set.indicator_of_mem hy _
  have hxs : V.indicator (e i) x = e i x := Set.indicator_of_mem hx _
  refine ⟨by rw [hxs]; exact h.mem_span i x (hVU hx),
    ((h.contMDiffAt i x (hVU hx)).mdifferentiableAt (by simp)).congr_of_eventuallyEq hev,
    fun v => ?_⟩
  rw [hxs, ← h.deriv_eq i x (hVU hx) v]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L v)
    (hev.mfderiv_eq (I := I) (I' := 𝓘(ℝ, 𝔸)))

variable [FiniteDimensional ℝ 𝔸] [I.Boundaryless]

/-- The coordinates of a parallel section in a parallel frame are locally constant. -/
theorem IsParallelFrameOn.eventually_coord_eq (h : IsParallelFrameOn A B U e)
    (hV : IsOpen V) (hVU : V ⊆ U) {s : M → 𝔸} (hs : s ∈ parallelSections A V) (i : Fin r) {x : M}
    (hx : x ∈ V) : ∀ᶠ y in 𝓝 x, B (e i y) (s y) = B (e i x) (s x) := by
  refine eventually_eq_of_mfderiv_eq_zero (I := I) hV (fun y hy => ?_) hx
  have h' := h.mono hVU
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => B (e i z) (s z)) y := by
    have h1 := ((B.toContinuousBilinearMap.contMDiff (n := ∞)).contMDiffAt.comp y
      (h'.contMDiffAt i y hy)).mdifferentiableAt (by simp)
    exact h1.clm_apply ((hs y).2 hy).2.1
  have h0 := h'.extDeriv_frameCoord_eq_zero hV hy (fun z hz _ => ((hs z).2 hz).1)
    (differentiableWithinAt_formInChart_zeroForm ((hs y).2 hy).2.1)
    (covariantExtDeriv_zeroForm_eq_zero hs hy) i
  have hz : mfderiv I 𝓘(ℝ, ℝ) (fun z => B (e i z) (s z)) y = 0 := by
    ext v
    have h2 := Manifold.extDeriv_constOfIsEmpty_apply (I := I) (fun z => B (e i z) (s z)) y hd v
    rw [show (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I z) (Fin 0)
        (B (e i z) (s z))) = frameCoord B (e i) fun z =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I z) (Fin 0) (s z) from rfl,
      h0] at h2
    exact h2.symm
  have := hd.hasMFDerivAt
  rwa [hz] at this

/-- On a connected open set inside the domain of a frame a parallel section is a combination of
the frame. -/
theorem IsParallelFrameOn.exists_eq_sum_smul (h : IsParallelFrameOn A B U e)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVU : V ⊆ U) {s : M → 𝔸}
    (hs : s ∈ parallelSections A V) : ∃ c : Fin r → ℝ, s = ∑ i, c i • V.indicator (e i) := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨0, ?_⟩
    funext x
    simpa using parallelSections_apply_of_notMem A hs (notMem_empty x)
  refine ⟨fun i => B (e i x₀) (s x₀), funext fun x => ?_⟩
  by_cases hx : x ∈ V
  · have hconst : ∀ i, B (e i x) (s x) = B (e i x₀) (s x₀) := fun i => by
      have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hVc
      have hloc : IsLocallyConstant fun p : V => B (e i p) (s p) := by
        rw [IsLocallyConstant.iff_eventually_eq]
        exact fun p => (continuous_subtype_val.tendsto p).eventually
          (h.eventually_coord_eq hV hVU hs i p.2)
      exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x₀, hx₀⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.indicator_of_mem hx, ← hconst]
    exact (h.sum_smul_eq x (hVU hx) _ ((hs x).2 hx).1).symm
  · simp [parallelSections_apply_of_notMem A hs hx, Set.indicator_of_notMem hx]

/-- **Systems of frames exist** on a triangulation whose open stars lie in open sets with
parallel frames. -/
theorem IsReidemeisterTorsion.exists_isFrameSystem {T : TriangulationB M}
    (hT : ∀ s ∈ faces T, ∃ U : Set M, IsOpen U ∧ openStarB T s ⊆ U ∧
      ∃ e : Fin r → M → 𝔸, IsParallelFrameOn A B U e) :
    ∃ (e : Finset (Fin T.numVertices) → Fin r → M → 𝔸)
      (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ),
      IsFrameSystem A B T e g := by
  classical
  have key : ∀ s : Finset (Fin T.numVertices), ∃ es : Fin r → M → 𝔸, s ∈ faces T →
      LinearIndependent ℝ es ∧ Submodule.span ℝ (range es) = parallelSections A (openStarB T s) ∧
      ∀ x ∈ openStarB T s, ∀ i j, B (es i x) (es j x) = if i = j then 1 else 0 := by
    intro s
    by_cases hs : s ∈ faces T
    swap
    · exact ⟨0, fun h => absurd h hs⟩
    obtain ⟨U, -, hsU, e, he⟩ := hT s hs
    set V := openStarB T s with hV
    have hVo : IsOpen V := isOpen_openStar T s
    refine ⟨fun i => V.indicator (e i), fun _ => ⟨?_, le_antisymm ?_ ?_, fun x hx i j => ?_⟩⟩
    · obtain ⟨x, hx⟩ := openStar_nonempty T hs
      refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
      have h1 := congrFun hc x
      simp only [Finset.sum_apply, Pi.smul_apply, Set.indicator_of_mem (hV ▸ hx),
        Pi.zero_apply] at h1
      have h2 := bilin_sum_smul (he.orthonormal x (hsU hx)) c i
      rw [h1, map_zero] at h2
      exact h2.symm
    · exact Submodule.span_le.2 fun f hf => by
        obtain ⟨i, rfl⟩ := hf
        exact he.indicator_mem_parallelSections hVo hsU i
    · intro f hf
      obtain ⟨c, rfl⟩ := he.exists_eq_sum_smul hVo (isPreconnected_openStar T hs) hsU hf
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · simp only [Set.indicator_of_mem hx]
      exact he.orthonormal x (hsU hx) i j
  choose e he using key
  have hg : ∀ s s' : Finset (Fin T.numVertices), ∃ P : Matrix (Fin r) (Fin r) ℝ,
      s ∈ faces T → s' ∈ faces T → s ⊆ s' → ∀ x ∈ openStarB T s', ∀ j,
        e s j x = ∑ i, P i j • e s' i x := by
    intro s s'
    by_cases hss : s ∈ faces T ∧ s' ∈ faces T ∧ s ⊆ s'
    swap
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hss⟩
    obtain ⟨hs, hs', hsub⟩ := hss
    have hex : ∀ j, ∃ c : Fin r → ℝ, (openStarB T s').indicator (e s j) =
        ∑ i, c i • e s' i := by
      intro j
      have hmem : (openStarB T s').indicator (e s j) ∈ Submodule.span ℝ (range (e s')) := by
        rw [((he s') hs').2.1]
        refine Gauge.IsReidemeisterTorsion.indicator_mem_parallelSections A (isOpen_openStar T s')
          (openStar_anti T hsub) ?_
        rw [← ((he s) hs).2.1]
        exact Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
      exact ⟨c, hc.symm⟩
    choose c hc using hex
    refine ⟨Matrix.of fun i j => c j i, fun _ _ _ x hx j => ?_⟩
    have h1 := congrFun (hc j) x
    rw [Set.indicator_of_mem hx] at h1
    simpa [Finset.sum_apply] using h1
  choose g hg using hg
  exact ⟨e, g, fun s hs => he s hs, fun s hs s' hs' hsub => hg s s' hs hs' hsub⟩

variable {T : TriangulationB M}

/-- A parallel section over an open set is a smooth form of degree zero there. -/
theorem HasLocalFrames.isLieForm_zeroForm (hA : HasLocalFrames A B r) (hV : IsOpen V)
    {s : M → 𝔸} (hs : s ∈ parallelSections A V) :
    IsLieForm G V
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (s y)) := by
  intro x hx
  obtain ⟨U, hU, hxU, e, he⟩ := hA x
  have he' := he.mono (inter_subset_left (t := V))
  have hW : IsOpen (U ∩ V) := hU.inter hV
  have hsW : ((U ∩ V).indicator s) ∈ parallelSections A (U ∩ V) :=
    IsReidemeisterTorsion.indicator_mem_parallelSections A hW inter_subset_right hs
  have hev : ∀ᶠ y in 𝓝 x, ∑ i, B (e i x) (s x) • e i y = s y := by
    have h1 : ∀ i, ∀ᶠ y in 𝓝 x, B (e i y) ((U ∩ V).indicator s y) =
        B (e i x) ((U ∩ V).indicator s x) :=
      fun i => he'.eventually_coord_eq hW Subset.rfl hsW i ⟨hxU, hx⟩
    filter_upwards [Filter.eventually_all.2 h1, hW.mem_nhds ⟨hxU, hx⟩] with y hy hyW
    simp only [Set.indicator_of_mem hyW,
      Set.indicator_of_mem (show x ∈ U ∩ V from ⟨hxU, hx⟩)] at hy
    rw [← Finset.sum_congr rfl fun i _ => congrArg (· • e i y) (hy i)]
    exact he.sum_smul_eq y hyW.1 _ ((hs y).2 hyW.2).1
  refine ⟨?_, fun v => ((hs x).2 hx).1⟩
  have hsm : ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ s x := by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (hev.mono fun y hy => hy.symm)
    exact contMDiffAt_finsetSum fun i _ =>
      (contMDiffAt_const (I := I) (I' := 𝓘(ℝ, ℝ))).smul (he.contMDiffAt i x hxU)
  rw [Manifold.formInChart_constOfIsEmpty]
  refine (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E 𝔸
    (Fin 0)).contDiff.comp_contDiffWithinAt ?_
  simpa only [Function.comp_def, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    using (contMDiffAt_iff.1 hsm).2

end

end Gauge
