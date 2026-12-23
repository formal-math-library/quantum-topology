/-
Forms with values in adjoint bundles under isomorphisms of flat bundles.
-/
import Canon.Gauge.AdjointForm
import Canon.Lemmas.Manifold.DifferentialForm.DiffeomorphDeriv
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.FramingDiffeomorph
import Canon.Lemmas.Manifold.MetricPullback
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Twisted forms under isomorphisms of flat bundles

An equivariant diffeomorphism `Φ` of bundles over an orientation-preserving diffeomorphism `φ` of
the bases that pulls one flat connection back to another carries parallel sections to parallel
sections.  So the forms with values in the adjoint bundles, their twisted derivatives and, for a
metric and its pull-back, their twisted Laplacians correspond.

## Main definitions

* `Gauge.AxelrodSinger.IsConnectionIso`: such a pair of diffeomorphisms.
* `Gauge.AxelrodSinger.pullForm`: the pull-back of a form with values in the adjoint bundle.

## Main results

* `Gauge.AxelrodSinger.IsConnectionIso.isAdjointForm_pullForm`;
* `Gauge.AxelrodSinger.IsConnectionIso.isTwistedLaplacian_pullForm`;
* `Gauge.AxelrodSinger.IsConnectionIso.isAcyclic`.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- A form smooth at the points of an open set, each read in its own chart, is smooth there read
in every chart. -/
theorem contDiffOn_formInChart_of_forall {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    {U : Set M} (h : ∀ x ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I)
      (extChartAt I x x)) (x₀ : M) :
    ContDiffOn ℝ ∞ (formInChartB I x₀ η)
      ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U) := by
  rintro z ⟨hz, hzU⟩
  have hzr : z ∈ range I := extChartAt_target_subset_range x₀ hz
  suffices hs : ContDiffWithinAt ℝ ∞ (formInChartB I x₀ η) (range I) z from
    hs.mono fun w hw => extChartAt_target_subset_range x₀ hw.1
  have heq := formInChart_eventuallyEq_pullback η x₀ hz
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq (heq.self_of_nhdsWithin hzr)
  have hsrc : z ∈ ((extChartAt I x₀).symm ≫ extChartAt I ((extChartAt I x₀).symm z)).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hz, mem_extChartAt_source _⟩
  have hφ : ContDiffWithinAt ℝ ∞
      (extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) (range I) z :=
    contDiffWithinAt_ext_coord_change _ x₀ hsrc
  have h1 : ContDiffWithinAt ℝ ∞ (fun z' => formInChartB I ((extChartAt I x₀).symm z) η
      ((extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) z')) (range I) z :=
    ContDiffWithinAt.comp (g := formInChartB I ((extChartAt I x₀).symm z) η) (t := range I) z
      (h _ hzU) hφ fun _ _ => mem_range_self _
  have h2 : ContDiffWithinAt ℝ ∞ (fun z' => fderivWithin ℝ
      (extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) (range I) z')
      (range I) z := hφ.fderivWithin_right I.uniqueDiffOn (by simp) hzr
  exact contDiff_alternating_compContinuousLinearMap.comp_contDiffWithinAt (h1.prodMk h2)

/-- A form smooth on an open set read in every chart is smooth at each of its points read in the
chart at the point. -/
theorem contDiffWithinAt_formInChart_of_contDiffOn
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} {U : Set M} (hU : IsOpen U)
    (h : ∀ x₀, ContDiffOn ℝ ∞ (formInChartB I x₀ η)
      ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U)) {x : M} (hx : x ∈ U) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x) := by
  refine (h x _ ⟨mem_extChartAt_target x, by simpa using hx⟩).mono_of_mem_nhdsWithin
    (inter_mem (extChartAt_target_mem_nhdsWithin x)
      (mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds ?_)))
  rw [extChartAt_to_inv]
  exact hU.mem_nhds hx

end Manifold

namespace Gauge.AxelrodSinger

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡 3) I I'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {Q : PrincipalBundle G N} [ChartedSpace H'' Q.E]
  [IsManifold I'' ∞ Q.E] {hQ : Q.IsSmooth (𝓡 3) I I''}
  {Θ : P.flatConnections I I' hP} {Θ' : Q.flatConnections I I'' hQ}

/-- An equivariant diffeomorphism `Φ` of bundles over the diffeomorphism `φ` of the bases under
which the connection `Θ'` pulls back to `Θ`. -/
structure IsConnectionIso (Θ : P.flatConnections I I' hP) (Θ' : Q.flatConnections I I'' hQ)
    (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (Φ : P.E ≃ₘ^∞⟮I', I''⟯ Q.E) : Prop where
  /-- It covers the map of the bases. -/
  proj : ∀ p, Q.proj (Φ p) = φ (P.proj p)
  /-- It is equivariant. -/
  smul : ∀ (a : G) (p : P.E), Φ (op a • p) = op a • Φ p
  /-- The connection pulls back. -/
  form : ∀ (p : P.E) v,
    (Θ' : ∀ q : Q.E, TangentSpace I'' q →L[ℝ] GroupLieAlgebra I G) (Φ p) (mfderiv I' I'' Φ p v) =
      (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) p v

/-- The pull-back of a form with values in the adjoint bundle. -/
def pullForm (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (Φ : P.E ≃ₘ^∞⟮I', I''⟯ Q.E) {k : ℕ}
    (η : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) (p : P.E) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E :=
  (η (Φ p)).compContinuousLinearMap (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) φ (P.proj p))

variable {φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N} {Φ : P.E ≃ₘ^∞⟮I', I''⟯ Q.E} {k : ℕ}

namespace IsConnectionIso

/-- The inverse. -/
theorem symm (h : IsConnectionIso Θ Θ' φ Φ) : IsConnectionIso Θ' Θ φ.symm Φ.symm where
  proj q := φ.injective (show φ (P.proj (Φ.symm q)) = φ (φ.symm (Q.proj q)) by
    rw [φ.apply_symm_apply, ← h.proj, Φ.apply_symm_apply])
  smul a q := Φ.injective (show Φ (Φ.symm (op a • q)) = Φ (op a • Φ.symm q) by
    rw [Φ.apply_symm_apply, h.smul, Φ.apply_symm_apply])
  form q v := by
    obtain ⟨p, rfl⟩ : ∃ p, Φ p = q := ⟨Φ.symm q, Φ.apply_symm_apply q⟩
    let e := Φ.mfderivToContinuousLinearEquiv (by simp) p
    obtain ⟨w, rfl⟩ : ∃ w, e w = v := ⟨e.symm v, e.apply_symm_apply v⟩
    have hc : mfderiv I'' I' Φ.symm (Φ p) (e w) = w := by
      have h3 := mfderiv_comp (I' := I'') p (Φ.symm.mdifferentiable (by simp) (Φ p))
        (Φ.mdifferentiable (by simp) p)
      rw [show Φ.symm ∘ Φ = _root_.id from funext Φ.symm_apply_apply, mfderiv_id] at h3
      exact (DFunLike.congr_fun h3 w).symm
    rw [hc]
    exact (congrArg (fun p' => (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) p' w)
      (Φ.symm_apply_apply p)).trans (h.form p w).symm

variable (h : IsConnectionIso Θ Θ' φ Φ)
include h

/-- The image of a parallel section is parallel. -/
theorem isParallelSection_map {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s) :
    IsParallelSection Θ' (φ.symm ⁻¹' U) fun y => Φ (s (φ.symm y)) := by
  obtain ⟨hU, hsc, hs⟩ := hs
  refine ⟨hU.preimage φ.symm.continuous,
    Φ.contMDiff.comp_contMDiffOn (hsc.comp φ.symm.contMDiff.contMDiffOn fun y hy => hy),
    fun y hy => ⟨?_, fun v => ?_⟩⟩
  · rw [h.proj, (hs _ hy).1, φ.apply_symm_apply]
  · have hd : MDifferentiableAt (𝓡 3) I' s (φ.symm y) :=
      (hsc.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (I' := I') y (Φ.mdifferentiable (by simp) _)
      (hd.comp y (φ.symm.mdifferentiable (by simp) y))
    have h2 := mfderiv_comp (I' := 𝓡 3) y hd (φ.symm.mdifferentiable (by simp) y)
    show (Θ' : ∀ q : Q.E, TangentSpace I'' q →L[ℝ] GroupLieAlgebra I G) (Φ (s (φ.symm y)))
      (mfderiv (𝓡 3) I'' (Φ ∘ s ∘ φ.symm) y v) = 0
    rw [h1]
    show (Θ' : ∀ q : Q.E, TangentSpace I'' q →L[ℝ] GroupLieAlgebra I G) (Φ (s (φ.symm y)))
      (mfderiv I' I'' Φ (s (φ.symm y)) (mfderiv (𝓡 3) I' (s ∘ φ.symm) y v)) = 0
    rw [h.form, h2]
    exact (hs _ hy).2 _

omit h [IsManifold (𝓡 3) ∞ N] [IsManifold I'' ∞ Q.E] in
/-- The form of a pull-back along a section is the pull-back of the form along its image. -/
theorem sectionForm_pullForm {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s)
    (η : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) {x : M} (hx : x ∈ U) :
    sectionForm (pullForm φ Φ η) s x = Manifold.pullback (𝓡 3) (𝓡 3) φ
      (sectionForm η fun y => Φ (s (φ.symm y))) x := by
  show (η (Φ (s x))).compContinuousLinearMap _ =
    (η (Φ (s (φ.symm (φ x))))).compContinuousLinearMap _
  rw [φ.symm_apply_apply, (hs.2.2 x hx).1]

/-- The pull-back of a smooth form with values in the adjoint bundle is one. -/
theorem isAdjointForm_pullForm {η : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (hη : IsAdjointForm Θ' η) : IsAdjointForm Θ (pullForm φ Φ η) := by
  refine ⟨fun a p v => ?_, fun U s hs x₀ => ?_⟩
  · show η (Φ (op a • p)) (fun i => mfderiv (𝓡 3) (𝓡 3) φ (P.proj (op a • p)) (v i)) = _
    rw [h.smul, P.proj_smul]
    exact hη.1 a (Φ p) _
  · refine Manifold.contDiffOn_formInChart_of_forall (fun x hx => ?_) x₀
    have hU' := h.isParallelSection_map hs
    have h1 := Manifold.contDiffWithinAt_formInChart_pullback (f := φ) (x := x)
      (Eventually.of_forall fun x' => φ.contMDiff x')
      (Manifold.contDiffWithinAt_formInChart_of_contDiffOn hU'.1 (hη.2 _ _ hU')
        (show φ.symm (φ x) ∈ U by rwa [φ.symm_apply_apply]))
    have heq := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := 𝓡 3) x
      (mem_extChartAt_target x) (η := sectionForm (pullForm φ Φ η) s)
      (η' := Manifold.pullback (𝓡 3) (𝓡 3) φ (sectionForm η fun y => Φ (s (φ.symm y)))) (by
        rw [extChartAt_to_inv]
        exact eventually_of_mem (hs.1.mem_nhds hx) fun y hy => sectionForm_pullForm hs η hy)
    exact h1.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin (mem_range_self _))

/-- The twisted derivatives correspond. -/
theorem isTwistedDeriv_pullForm {η : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    {ζ : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    (hd : IsTwistedDeriv Θ' η ζ) : IsTwistedDeriv Θ (pullForm φ Φ η) (pullForm φ Φ ζ) := by
  intro U s hs x hx
  rw [Manifold.extDeriv_congr_of_eventuallyEq
      (eventually_of_mem (hs.1.mem_nhds hx) fun y hy => sectionForm_pullForm hs η hy),
    Manifold.extDeriv_pullback_diffeomorph φ]
  refine (sectionForm_pullForm hs ζ hx).trans ?_
  show (ζ (Φ (s (φ.symm (φ x))))).compContinuousLinearMap _ =
    (Manifold.extDeriv (𝓡 3) (sectionForm η fun y => Φ (s (φ.symm y))) (φ x)).compContinuousLinearMap _
  rw [← hd _ _ (h.isParallelSection_map hs) (φ x) (by
    show φ.symm (φ x) ∈ U
    rwa [φ.symm_apply_apply])]
  rfl

variable {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun y : N => TangentSpace (𝓡 3) y)}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}

/-- The Hodge stars correspond. -/
theorem starAdjoint_pullForm (ho : o.Preserves o' φ) (l : ℕ)
    (η : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) :
    starAdjoint (Manifold.pullbackMetric φ g) o l (pullForm φ Φ η) =
      pullForm φ Φ (starAdjoint g o' l η) := by
  funext p
  have key := congrFun (Manifold.hodgeStar_pullbackMetric φ g ho l (fun _ => η (Φ p))) (P.proj p)
  refine (show starAdjoint (Manifold.pullbackMetric φ g) o l (pullForm φ Φ η) p = _ from key).trans ?_
  show (Manifold.hodgeStar g o' l (fun _ => η (Φ p)) (φ (P.proj p))).compContinuousLinearMap _ =
    (Manifold.hodgeStar g o' l (fun _ => η (Φ p)) (Q.proj (Φ p))).compContinuousLinearMap _
  rw [h.proj]

/-- The twisted codifferentials correspond. -/
theorem isTwistedCodiff_pullForm (ho : o.Preserves o' φ)
    {η : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    {ξ : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (hd : IsTwistedCodiff Θ' g o' η ξ) :
    IsTwistedCodiff Θ (Manifold.pullbackMetric φ g) o (pullForm φ Φ η) (pullForm φ Φ ξ) := by
  obtain ⟨ζ, hζ, hξ⟩ := hd
  refine ⟨pullForm φ Φ ζ, ?_, fun p => ?_⟩
  · rw [h.starAdjoint_pullForm ho]
    exact h.isTwistedDeriv_pullForm hζ
  · rw [h.starAdjoint_pullForm ho]
    show (ξ (Φ p)).compContinuousLinearMap _ = _
    rw [hξ]
    rfl

/-- The twisted Laplacians correspond. -/
theorem isTwistedLaplacian_pullForm (ho : o.Preserves o' φ)
    {η ψ : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (hd : IsTwistedLaplacian Θ' g o' η ψ) :
    IsTwistedLaplacian Θ (Manifold.pullbackMetric φ g) o (pullForm φ Φ η) (pullForm φ Φ ψ) := by
  cases k with
  | zero =>
    obtain ⟨b, hb, hψ⟩ := hd
    exact ⟨_, h.isTwistedDeriv_pullForm hb, h.isTwistedCodiff_pullForm ho hψ⟩
  | succ k =>
    obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := hd
    exact ⟨_, _, _, _, h.isTwistedCodiff_pullForm ho ha, h.isTwistedDeriv_pullForm hb,
      h.isTwistedDeriv_pullForm hc, h.isTwistedCodiff_pullForm ho hd, rfl⟩

/-- Pulling back by the isomorphism undoes pulling back by its inverse. -/
theorem pullForm_pullForm_symm (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) :
    pullForm φ Φ (pullForm φ.symm Φ.symm η) = η := by
  funext p
  show ((η (Φ.symm (Φ p))).compContinuousLinearMap
    (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) φ.symm (Q.proj (Φ p)))).compContinuousLinearMap
      (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) φ (P.proj p)) = η p
  rw [Φ.symm_apply_apply, h.proj]
  ext v
  refine congrArg (η p) (funext fun i => ?_)
  exact Manifold.mfderiv_symm_mfderiv φ (by simp) (P.proj p) _ rfl (v i)

/-- Acyclicity is carried over. -/
theorem isAcyclic (hac : IsAcyclic Θ') : IsAcyclic Θ := by
  have hzero : ∀ n, pullForm φ.symm Φ.symm
      (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin n]→L[ℝ] E) = 0 := fun n => rfl
  refine ⟨fun η hη hd => ?_, fun k η hη hd => ?_⟩
  · have h1 := hac.1 _ (h.symm.isAdjointForm_pullForm hη) (by
      simpa only [hzero] using h.symm.isTwistedDeriv_pullForm hd)
    rw [← h.pullForm_pullForm_symm η, h1]
    rfl
  · obtain ⟨ζ, hζ, hζd⟩ := hac.2 k _ (h.symm.isAdjointForm_pullForm hη) (by
      simpa only [hzero] using h.symm.isTwistedDeriv_pullForm hd)
    refine ⟨_, h.isAdjointForm_pullForm hζ, ?_⟩
    simpa only [h.pullForm_pullForm_symm] using h.isTwistedDeriv_pullForm hζd

end IsConnectionIso

end Gauge.AxelrodSinger

end
