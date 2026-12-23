/-
Charts in which a smooth field is vertical.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TunnelCut
import Canon.Lemmas.FurtherProofs.TautFoliation.Atlas.Box
import Canon.Manifold.Orientation.Euclidean

/-!
# Vertical charts

Near a point at which it is not zero, a smooth field on an oriented three-manifold is the last
coordinate field of a positive chart.

## Main definitions

* `FurtherProofs.TautFoliation.splitHeight`: the horizontal part and the height of a vector.

## Main results

* `FurtherProofs.TautFoliation.exists_verticalChart`
-/

noncomputable section

open Set Filter Topology Metric
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Three-space as the product of the horizontal plane and the vertical line. -/
def splitHeight : Space ≃L[ℝ] Plane × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (!₂[y 0, y 1], y 2)
      invFun := fun p => !₂[p.1 0, p.1 1, p.2]
      map_add' := fun y z => Prod.ext (by ext l; fin_cases l <;> simp) (by simp)
      map_smul' := fun a y => Prod.ext (by ext l; fin_cases l <;> simp) (by simp)
      left_inv := fun y => by ext l; fin_cases l <;> simp
      right_inv := fun p => Prod.ext (by ext l; fin_cases l <;> simp) (by simp) }

theorem splitHeight_add_smul (y : Space) (s : ℝ) :
    splitHeight (y + s • EuclideanSpace.single 2 1) =
      ((splitHeight y).1, s + (splitHeight y).2) := by
  refine Prod.ext ?_ ?_
  · ext l
    fin_cases l <;> simp [splitHeight]
  · simp [splitHeight, add_comm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]

/-- A field is vertical in a chart in which the orbits are vertical lines. -/
theorem differential_eq_single {X : M → Space} {φ : ℝ → M → M} (hφ : IsFlowOf φ X)
    {c : OpenPartialHomeomorph M Space} (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {y : M}
    (hy : y ∈ c.source)
    (h : ∀ᶠ s : ℝ in 𝓝 0, c (φ s y) = c y + s • EuclideanSpace.single 2 1) :
    differential (𝓡 3) (𝓡 3) c y (X y) = EuclideanSpace.single 2 1 := by
  have h1 := hφ.isIntegralCurve y 0
  have h2 : HasMFDerivAt (𝓡 3) (𝓡 3) c (φ 0 y) (mfderiv (𝓡 3) (𝓡 3) c (φ 0 y)) := by
    refine ((mdifferentiable_chart hc).mdifferentiableAt ?_).hasMFDerivAt
    rwa [hφ.map_zero]
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s : ℝ => c y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) := by
    have h4 := ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (c y)
    rw [one_smul] at h4
    exact h4.hasFDerivAt.hasMFDerivAt
  have h5 := hasMFDerivAt_unique (h2.comp (0 : ℝ) h1) (h3.congr_of_eventuallyEq h)
  have h6 : differential (𝓡 3) (𝓡 3) c (φ 0 y) ((1 : ℝ) • X (φ 0 y)) =
      (1 : ℝ) • EuclideanSpace.single 2 1 := congrArg (fun L : ℝ →L[ℝ] Space => L 1) h5
  rwa [hφ.map_zero, one_smul, one_smul] at h6

/-- Near a point at which its field is not zero, a flow has a positive parametrisation in which the
orbits are vertical lines. -/
theorem exists_flowParam (o : Manifold.Orientation (𝓡 3) M) {X : M → Space} {φ : ℝ → M → M}
    (hφ : IsFlowOf φ X) {x : M} (hx : X x ≠ 0) :
    ∃ (K : OpenPartialHomeomorph Space M) (σ : Plane → M), ∃ ρ > 0, K.source = ball 0 ρ ∧ K 0 = x ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ K K.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ K.symm K.target ∧
      (∀ q ∈ K.source, (Manifold.Orientation.euclidean 3).PreservesAt o K q) ∧
      ∀ q ∈ K.source, K q = φ (splitHeight q).2 (σ (splitHeight q).1) := by
  let A : Space ≃ₗ[ℝ] Plane × ℝ := splitHeight.toLinearEquiv
  obtain ⟨e, σ, he0, hex, heσ, heo⟩ := exists_flowBox hφ.contMDiff hφ.map_zero hφ.isIntegralCurve hx
    o (_root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)
      (_root_.Orientation.map _ A ((Manifold.Orientation.euclidean 3).toFun (0 : Space))))
  let G : OpenPartialHomeomorph Space M :=
    splitHeight.toHomeomorph.toOpenPartialHomeomorph.trans e.toOpenPartialHomeomorph
  have hGs : G.source = splitHeight ⁻¹' e.source := by
    ext y
    simp [G]
  have hG : ContMDiffOn (𝓡 3) (𝓡 3) ∞ G G.source :=
    e.contMDiffOn_toFun.comp splitHeight.contDiff.contMDiff.contMDiffOn fun y hy => hGs ▸ hy
  have hGi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ G.symm G.target := by
    refine splitHeight.symm.contDiff.contMDiff.comp_contMDiffOn (e.contMDiffOn_invFun.mono ?_)
    exact fun y hy => hy.1
  have h0 : (0 : Space) ∈ G.source := by
    rw [hGs]
    simpa using he0
  have hG0 : G 0 = x := by
    rw [← hex, ← map_zero splitHeight]
    rfl
  have hGo : (Manifold.Orientation.euclidean 3).PreservesAt o G 0 := by
    refine Manifold.Orientation.PreservesAt.comp (f := splitHeight) (g := e) (by
      rwa [map_zero]) ⟨A, fun v => ?_, rfl⟩ ?_ ?_
    · rw [mfderiv_eq_fderiv, splitHeight.fderiv]
      rfl
    · rw [map_zero]
      exact e.mdifferentiableAt (by simp) he0
    · exact splitHeight.differentiableAt.mdifferentiableAt
  have hGo' := hGo.eventually ((hG.contMDiffAt (G.open_source.mem_nhds h0)).of_le (by simp))
  obtain ⟨ρ, hρ, hρG⟩ := Metric.eventually_nhds_iff_ball.1
    (hGo'.and (G.open_source.eventually_mem h0))
  have hKs : (G.restrOpen (ball 0 ρ) isOpen_ball).source = ball 0 ρ := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.2 fun y hy => (hρG y hy).2
  have hKt : (G.restrOpen (ball 0 ρ) isOpen_ball).target ⊆ G.target := fun y hy => by
    rw [← (G.restrOpen (ball 0 ρ) isOpen_ball).right_inv hy]
    exact G.map_source (hρG _ (hKs.subset ((G.restrOpen (ball 0 ρ) isOpen_ball).map_target hy))).2
  refine ⟨G.restrOpen (ball 0 ρ) isOpen_ball, σ, ρ, hρ, hKs, hG0,
    hG.mono fun y hy => (hρG y (hKs.subset hy)).2, hGi.mono hKt,
    fun q hq => (hρG q (hKs.subset hq)).1,
    fun q hq => heσ _ (hGs.subset (hρG q (hKs.subset hq)).2)⟩

/-- Near a point at which it is not zero, a field is vertical in a positive chart. -/
theorem exists_verticalChart (o : Manifold.Orientation (𝓡 3) M) {X : M → Space} {φ : ℝ → M → M}
    (hφ : IsFlowOf φ X) {x : M} (hx : X x ≠ 0) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, x ∈ c.source ∧ c x = 0 ∧
      (∀ y ∈ c.source, differential (𝓡 3) (𝓡 3) c y (X y) = EuclideanSpace.single 2 1) ∧
      ∀ y ∈ c.source, o.PreservesAt (Manifold.Orientation.euclidean 3) c y := by
  obtain ⟨K, σ, ρ, hρ, hKs, hK0, hK, hKi, hKo, hKσ⟩ := exists_flowParam o hφ hx
  have hc : K.symm ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    K.symm.mem_maximalAtlas_of_contMDiffOn hKi hK
  have h0K : (0 : Space) ∈ K.source := hKs ▸ mem_ball_self hρ
  refine ⟨K.symm, hc, hK0 ▸ K.map_source h0K, hK0 ▸ K.left_inv h0K, fun y hy => ?_, fun y hy => ?_⟩
  · refine differential_eq_single hφ hc hy ?_
    have hp : K.symm y ∈ K.source := K.map_target hy
    have h2 : ContinuousAt (fun s : ℝ => K.symm y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        0 := by fun_prop
    filter_upwards [h2.eventually (K.open_source.mem_nhds (by simpa using hp))] with s hs
    have h4 : φ s y = K (K.symm y + s • EuclideanSpace.single 2 1) := by
      rw [hKσ _ hs, splitHeight_add_smul, hφ.map_add, ← hKσ _ hp, K.right_inv hy]
    rw [h4, K.left_inv hs]
  · have hp : K.symm y ∈ K.source := K.map_target hy
    have h1 : y = K (K.symm y) := (K.right_inv hy).symm
    have hKd : MDifferentiableAt (𝓡 3) (𝓡 3) K (K.symm y) :=
      (hK.contMDiffAt (K.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
    have h2 := Manifold.Orientation.PreservesAt.of_comp_right (ψ := K.symm) (hKo _ hp)
      (o'' := Manifold.Orientation.euclidean 3) ?_ ?_ hKd
    · exact h1 ▸ h2
    · refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
      filter_upwards [K.open_source.mem_nhds hp] with q hq using (K.left_inv hq).symm
    · rw [← h1]
      exact (mdifferentiable_chart hc).mdifferentiableAt hy

end FurtherProofs.TautFoliation
