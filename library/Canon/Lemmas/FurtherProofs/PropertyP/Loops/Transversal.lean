/-
Discs across the loops of a layer.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Layer
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Discs across the loops of a layer

Every point of a layer of loops lies on a plane across the loops: the time along the loops and the
point of the plane are coordinates near each point.

## Main results

* `FurtherProofs.PropertyP.LoopLayer.exists_transversal`: the plane.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

/-- A vector and a plane across it. -/
theorem exists_orthogonal_plane {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ∃ B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3), Function.Bijective
      ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod B) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  set b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hv
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ℝ ∙ v)ᗮ.subtypeL.comp b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hB : ∀ y, ⟪v, B y⟫ = 0 := fun y =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b.repr.symm y).2
  refine ⟨B, ?_⟩
  have hi : Function.Injective ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod B) := by
    refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
    rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply] at ht
    have h1 : t.1 = 0 := by
      have h2 := congrArg (fun w => ⟪v, w⟫) ht
      simpa [inner_add_right, real_inner_smul_right, hB, hv] using h2
    rw [h1, zero_smul, zero_add] at ht
    exact Prod.ext h1 (b.repr.symm.injective (Subtype.ext (by simpa [B] using ht)))
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hi⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x} {G : Type*} [Group G]
  [MulAction G N] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {q : G → ℍ[ℝ]}

namespace LoopLayer

variable (L : LoopLayer he q)

/-- The motion is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_flow (s : ℝ) {x : N} (hx : x ∈ L.region) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (L.flow s) x :=
  isLocalDiffeomorphAt_of_symm_contMDiffOn (L.flowHomeomorph s)
    (L.isFrameIdentification_flow s).contMDiffOn (L.isFrameIdentification_flow s).contMDiffOn_symm
    hx

/-- **The plane across the loops** through a point. -/
theorem exists_transversal (hs : L.speed ≠ 0) {x₀ : N} (hx₀ : x₀ ∈ L.region) {c : ℝ} (hc : c ≠ 0) :
    ∃ p : EuclideanSpace ℝ (Fin 2) → N, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ p ∧
      (∀ y, p y ∈ L.region) ∧ p 0 = x₀ ∧ IsLocalDiffeomorph
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞
          fun t : ℝ × EuclideanSpace ℝ (Fin 2) => L.flow (c * t.1) (p t.2) := by
  set ψ := chartAt (EuclideanSpace ℝ (Fin 3)) x₀
  have hψ : ∀ x ∈ ψ.source, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x := fun x hx =>
    isLocalDiffeomorphAt_of_symm_contMDiffOn ψ contMDiffOn_chart contMDiffOn_chart_symm hx
  have hψ₀ : x₀ ∈ ψ.source := mem_chart_source _ x₀
  -- the velocity in the chart
  have hd := L.hasDerivAt_comp_flow hx₀ 0 (f := ψ) (by
    rw [L.flow_zero hx₀]
    exact (hψ x₀ hψ₀).mdifferentiableAt (by simp))
  set v := L.speed • frameDeriv e L.direction ψ (L.flow 0 x₀) with hv
  have hv0 : v ≠ 0 := by
    rw [hv, L.flow_zero hx₀]
    refine smul_ne_zero hs fun h => ?_
    have h1 := ((hψ x₀ hψ₀).mfderivToContinuousLinearEquiv (by simp)).injective
      (a₁ := e L.direction x₀) (a₂ := 0) (by
        rw [map_zero]
        exact h)
    exact (he.linearIndependent (mem_univ x₀)).ne_zero L.direction h1
  obtain ⟨B, hB⟩ := exists_orthogonal_plane hv0
  -- the plane in the chart
  set κ : EuclideanSpace ℝ (Fin 2) → N := fun y => ψ.symm (ψ x₀ + B y)
  set O := (fun y => ψ x₀ + B y) ⁻¹' (ψ.target ∩ ψ.symm ⁻¹' L.region)
  have hO : IsOpen O := (ψ.isOpen_inter_preimage_symm L.isOpen_region).preimage
    (continuous_const.add B.continuous)
  have hκ0 : κ 0 = x₀ := by
    show ψ.symm (ψ x₀ + B 0) = x₀
    rw [map_zero, add_zero, ψ.left_inv hψ₀]
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ O := by
    refine ⟨?_, show κ 0 ∈ L.region by rwa [hκ0]⟩
    show ψ x₀ + B 0 ∈ ψ.target
    rw [map_zero, add_zero]
    exact ψ.map_source hψ₀
  have hκs : ∀ y ∈ O, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ κ y := fun y hy =>
    (contMDiffOn_chart_symm.contMDiffAt (ψ.open_target.mem_nhds hy.1)).comp y
      (contDiff_const.add B.contDiff).contMDiff.contMDiffAt
  set m : ℝ × EuclideanSpace ℝ (Fin 2) → N := fun t => L.flow t.1 (κ t.2)
  have hms : ∀ t : ℝ × EuclideanSpace ℝ (Fin 2), t.2 ∈ O →
      ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ m t := fun t ht =>
    (L.contMDiffAt_flow t.1 ht.2).comp t (contDiff_fst.contMDiff.contMDiffAt.prodMk
      ((hκs _ ht).comp t contDiff_snd.contMDiff.contMDiffAt))
  have hm0 : m 0 = x₀ := by
    show L.flow 0 (κ 0) = x₀
    rw [hκ0, L.flow_zero hx₀]
  -- it gives coordinates near the point
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ × EuclideanSpace ℝ (Fin 2)), ContDiffAt ℝ ∞ (ψ ∘ m) t := by
    filter_upwards [(continuous_snd.tendsto _).eventually (hO.mem_nhds h0),
      (hms 0 h0).continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds (hm0.symm ▸ hψ₀))]
      with t ht ht'
    exact ((hψ _ ht').contMDiffAt.comp t (hms t ht)).contDiffAt
  have hgd := (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hD : fderiv ℝ (ψ ∘ m) 0 = (ContinuousLinearMap.toSpanSingleton ℝ v).coprod B := by
    have h1 : fderiv ℝ (ψ ∘ m) 0 (1, 0) = v := by
      have h2 := hgd.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))))
        rfl
      refine h2.unique (hd.congr_of_eventuallyEq (.of_forall fun s => ?_))
      show ψ (L.flow s (κ 0)) = ψ (L.flow s x₀)
      rw [hκ0]
    have h3 : ∀ y, fderiv ℝ (ψ ∘ m) 0 (0, y) = B y := fun y => by
      have h4 := HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) (f := fun y => ((0 : ℝ), y)) hgd
        ((hasFDerivAt_const (0 : ℝ) _).prodMk (hasFDerivAt_id _))
      have h5 : HasFDerivAt (fun y => ψ x₀ + B y) B 0 := B.hasFDerivAt.const_add _
      have h6 := h4.unique (h5.congr_of_eventuallyEq ?_)
      · rw [← h6]
        simp
      · filter_upwards [hO.mem_nhds h0] with y hy
        show ψ (L.flow 0 (κ y)) = _
        rw [L.flow_zero hy.2]
        exact ψ.right_inv hy.1
    refine ContinuousLinearMap.ext fun t => ?_
    rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply, ← h1, ← h3,
      ← map_smul, ← map_add]
    simp
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ m 0 :=
    .of_comp_left (hms 0 h0).continuousAt (hψ _ (hm0.symm ▸ hψ₀))
      (isLocalDiffeomorphAt_of_hasFDerivAt_bijective hg hgd (hD ▸ hB))
  have hev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), y ∈ O ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ m (0, y) := by
    obtain ⟨Φ, hΦ, hmΦ⟩ := hloc
    filter_upwards [hO.mem_nhds h0, (Continuous.prodMk_right (0 : ℝ)).continuousAt.preimage_mem_nhds
      (Φ.open_source.mem_nhds hΦ)] with y hy hy' using ⟨hy, Φ, hy', hmΦ⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set ρ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) ε
  have hρ : ∀ y, ρ y ∈ Metric.ball 0 ε := fun y => by
    rw [← OpenPartialHomeomorph.univBall_target 0 hε]
    exact ρ.map_source (by simp [ρ])
  refine ⟨κ ∘ ρ, fun y => (hκs _ (hball _ (hρ y)).1).comp y
    OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffAt, fun y => (hball _ (hρ y)).1.2,
    by rw [Function.comp_apply, OpenPartialHomeomorph.univBall_apply_zero, hκ0], fun t => ?_⟩
  -- the motion carries the coordinates along the loops
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
        (fun u : ℝ × EuclideanSpace ℝ (Fin 2) => (c * u.1 - c * t.1, ρ u.2)) t :=
    isLocalDiffeomorphAt_of_symm_contMDiffOn
      (((Homeomorph.mulLeft₀ c hc).trans (.subRight (c * t.1))).toOpenPartialHomeomorph.prod ρ)
      (((contDiff_const.mul contDiff_id).sub contDiff_const).prodMap
        OpenPartialHomeomorph.contDiff_univBall).contMDiff.contMDiffOn
      (((contDiff_const.mul (contDiff_id.add contDiff_const)).contDiffOn.prodMap
        OpenPartialHomeomorph.contDiffOn_univBall_symm).contMDiffOn.mono (by
          rw [OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.univBall_target 0 hε]))
      (by simp [ρ])
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (L.flow (c * t.1) ∘
      m ∘ fun u : ℝ × EuclideanSpace ℝ (Fin 2) => (c * u.1 - c * t.1, ρ u.2)) t := by
    refine (h1.comp (𝓡 3) N (g := m) ?_).comp (𝓡 3) N (L.isLocalDiffeomorphAt_flow _ ?_)
    · rw [sub_self]
      exact (hball _ (hρ t.2)).2
    · exact L.flow_mem _ (hball _ (hρ t.2)).1.2
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h2 (.of_forall fun u => ?_)
  show L.flow (c * t.1) (L.flow (c * u.1 - c * t.1) (κ (ρ u.2))) = _
  rw [← L.flow_add _ _ (hball _ (hρ u.2)).1.2, add_sub_cancel]
  rfl

end LoopLayer

end FurtherProofs.PropertyP
