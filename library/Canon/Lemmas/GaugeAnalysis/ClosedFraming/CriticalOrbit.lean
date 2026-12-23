/-
The Hessian along the gauge orbit of a critical point, in the language of fields.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianEnd

/-!
# The orbit of a critical point

At a critical point the vector field vanishes along the gauge orbit, so the second derivative kills
the tangents to the orbit: the extended Hessian sends a pair `(0, d_α η)` to `(d_α^* d_α η, 0)`.
By symmetry the second derivative of every form is then coclosed, so that the function part of
the square of the Hessian only sees the function part of a pair.

* `FarTopology.InstantonClosed.hessian_covDeriv_of_critical`: the tangents to the orbit.
* `FarTopology.InstantonClosed.covAdjoint_secondDeriv`: second derivatives are coclosed.
* `FarTopology.InstantonClosed.covAdjoint_hessian_snd`: the square on the function part.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {P : PerturbationFamily e} {π : P.Element} {α : Form M}

omit [T2Space M] [CompactSpace M] in
/-- The function part of a pair seen by the Hessian is the coderivative of its form. -/
theorem hessian_fst (A : Form M) (u : Pair M) :
    (hessian P π A u).1 = covAdjoint e A u.2 := by
  funext x
  simp [hessian, extendedHessian]

omit [T2Space M] in
/-- The Hessian of a pair without form part. -/
theorem hessian_function_pair (hα : IsConnection α) (η : M → ℍ[ℝ]) :
    hessian P π α (η, 0) = (0, covDeriv e α η) := by
  have hg := gradientDeriv_smul P π hα (isConnection_trivial (M := M)) (0 : ℝ)
  simp only [zero_smul] at hg
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [hessian, extendedHessian, covAdjoint, OrientedFrame.deriv, Manifold.frameDeriv,
      Pi.zero_def, mfderiv_const, Ring.lie_def]
    exact Or.inr (add_zero 0)
  · show covDeriv e α η a x + starCovCurl e α 0 a x + P.gradientDeriv π α 0 a x =
      covDeriv e α η a x
    rw [hg]
    simp [starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact sub_self _

omit [T2Space M] in
/-- **The second derivative kills the tangents to the orbit of a critical point.** -/
theorem hessian_covDeriv_of_critical (hα : α ∈ criticalSet P π) {η : M → ℍ[ℝ]}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) (hre : ∀ x, (η x).re = 0) :
    (hessian P π α (0, covDeriv e α η)).2 = 0 := by
  obtain ⟨g, hg, hBs, hB0, hv, -⟩ := exists_gauge_path (e := e) hα.1 hη hre
  funext a x
  have h := hasDerivAt_vectorField_path (π := π) hBs
    (fun s => isConnection_gaugeTransform e (hg s) hα.1) 0 a x
  have h0 : (fun s => vectorField P π (gaugeTransform e (g s) α) a x) = fun _ => 0 :=
    funext fun s => congrFun (congrFun (gaugeTransform_mem_criticalSet P π (hg s) hα).2 a) x
  simp only [hv, hB0, h0] at h
  have h1 := h.unique (hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ]))
  have hc : covDeriv e α (0 : M → ℍ[ℝ]) a x = 0 := by
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact add_zero _
  show covDeriv e α 0 a x + starCovCurl e α (covDeriv e α η) a x +
    P.gradientDeriv π α (covDeriv e α η) a x = 0
  rw [hc, zero_add]
  exact h1

/-- **Second derivatives at a critical point are coclosed.** -/
theorem covAdjoint_secondDeriv (hα : α ∈ criticalSet P π) {b : Form M} (hb : IsConnection b) :
    covAdjoint e α ((hessian P π α (0, b)).2) = 0 := by
  have hp : IsSmoothPair ((0 : M → ℍ[ℝ]), b) := ⟨contMDiff_const, fun _ => by simp, hb⟩
  set T := hessianEnd P π hα.1
  set u := ofPair e _ hp
  set w := (toPair (T u)).2
  have hw : IsConnection w := (isSmoothPair_toPair (T u)).2.2
  have hw' : w = (hessian P π α (0, b)).2 := by
    rw [show w = (toPair (T u)).2 from rfl, toPair_hessianEnd, toPair_ofPair]
  have hq : IsSmoothPair ((0 : M → ℍ[ℝ]), w) := ⟨contMDiff_const, fun _ => by simp, hw⟩
  -- the coderivative as a function part, and its tangent to the orbit
  have hTw : (toPair (T (ofPair e _ hq))).1 = covAdjoint e α w := by
    rw [toPair_hessianEnd, toPair_ofPair, hessian_fst]
  set η := covAdjoint e α w
  obtain ⟨hη, hre, -⟩ : IsSmoothPair (toPair (T (ofPair e _ hq))) := isSmoothPair_toPair _
  rw [hTw] at hη hre
  have hc : IsSmoothPair (η, (0 : Form M)) :=
    ⟨hη, hre, fun a => ⟨contMDiff_const, fun _ => by simp⟩⟩
  set v := ofPair e _ hc
  have hv0 : toPair (T v) = (0, covDeriv e α η) := by
    rw [toPair_hessianEnd, toPair_ofPair, hessian_function_pair hα.1]
  -- the square of the Hessian on the function part vanishes on forms
  have hTT : (toPair (T (T v))).2 = 0 := by
    rw [toPair_hessianEnd, hv0]
    exact hessian_covDeriv_of_critical hα hη hre
  have hsymm := (solvableOperator_hessianEnd P π hα.1).toRegularOperator.isSymmetric
  have hzero : ∫ x, ⟪η x, η x⟫ ∂Manifold.frameVolume e.toFun = 0 := by
    have h1 : ⟪T (ofPair e _ hq), v⟫ = ∫ x, ⟪η x, η x⟫ ∂Manifold.frameVolume e.toFun := by
      rw [inner_eq_integral_pairInner]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [pairInner, v, congrFun hTw x]
    have h2 : ⟪ofPair e _ hq, T v⟫ = ⟪T u, T v⟫ := by
      rw [inner_eq_integral_pairInner, inner_eq_integral_pairInner]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [pairInner, hv0, w]
    have h3 : ⟪u, T (T v)⟫ = 0 := by
      rw [inner_eq_integral_pairInner]
      refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (integral_zero _ _)
      simp [pairInner, u, hTT]
    rw [← h1, hsymm, h2, hsymm, h3]
  rw [← hw']
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg)
    ((hη.continuous.inner hη.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).1 hzero
  exact funext fun x => inner_self_eq_zero.1 (congrFun
    (((hη.continuous.inner hη.continuous).ae_eq_iff_eq (Manifold.frameVolume e.toFun)
      continuous_const).1 hz) x)

/-- **The square on the function part.**  The coderivative of the form part of the Hessian of a
pair only sees the function part of the pair. -/
theorem covAdjoint_hessian_snd (hα : α ∈ criticalSet P π) {u : Pair M} (hu : IsSmoothPair u) :
    covAdjoint e α (hessian P π α u).2 = covAdjoint e α (covDeriv e α u.1) := by
  have h1 : IsSmoothPair (u.1, (0 : Form M)) :=
    ⟨hu.1, hu.2.1, fun a => ⟨contMDiff_const, fun _ => by simp⟩⟩
  have h2 : IsSmoothPair ((0 : M → ℍ[ℝ]), u.2) := ⟨contMDiff_const, fun _ => by simp, hu.2.2⟩
  set T := hessianEnd P π hα.1
  have hsum : ofPair e u hu = ofPair e _ h1 + ofPair e _ h2 :=
    toPair_injective (by simp)
  have hlin := congrArg (fun p => (toPair (T (T p))).1) hsum
  simp only [T, map_add, Prod.fst_add, toPair_hessianEnd, toPair_ofPair, hessian_fst] at hlin
  rw [covAdjoint_secondDeriv hα hu.2.2, add_zero, hessian_function_pair hα.1] at hlin
  exact hlin

end FarTopology.InstantonClosed
