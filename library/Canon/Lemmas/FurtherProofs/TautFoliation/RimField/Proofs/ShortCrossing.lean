/-
Crossing boxes at the arcs of the rims.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereCurve
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.FurtherProofs.TautFoliation.Discs.Proofs.VerticalChart
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.CrossingBox
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Inner
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.RimArc

/-!
# Crossing boxes at the arcs of the rims

The arcs of the rims between two saddles are orbits from saddles of index one to saddles of index
two.  Along such an arc the discs of the two saddles are transverse: the linear coordinates of the
orbits near it, with the time, make a crossing box.  The orbits through the open middle disc of the
box of the rim fill one quarter of it.

## Main definitions

* `RimField.arcMap`: the coordinates.

## Main results

* `RimField.FlowBoxes.exists_isCrossingBox`: the crossing boxes.
-/

noncomputable section

open Set Filter Topology Complex Module
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A positive chart takes a positive frame to the standard one. -/
theorem exists_basis_of_preservesAt {e : M → Space} {p : M}
    (h : o.PreservesAt (Manifold.Orientation.euclidean 3) e p) :
    ∃ b : Basis (Fin (finrank ℝ Space)) ℝ (TangentSpace (𝓡 3) p),
      (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (b k) =
        EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
      b.orientation = o.toFun p := by
  obtain ⟨A, hA, hAo⟩ := h
  let s₀ : Basis (Fin (finrank ℝ Space)) ℝ Space :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  have hs : ∀ k, s₀ k = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) :=
    fun k => by
      rw [Basis.reindex_apply]
      exact EuclideanSpace.basisFun_apply _ _ _
  let s : Basis (Fin (finrank ℝ Space)) ℝ (TangentSpace (𝓡 3) (e p)) := s₀
  have hso : _root_.Orientation.map _ A (o.toFun p) = s.orientation := by
    refine Eq.trans ?_ (hAo.trans (Basis.orientation_reindex _ _).symm)
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm
  refine ⟨s.map A.symm, fun k => ?_, ?_⟩
  · rw [Basis.map_apply, ← hA, A.apply_symm_apply]
    exact hs k
  · rw [Basis.orientation_map, ← hso, ← _root_.Orientation.map_symm]
    exact Equiv.symm_apply_apply _ _

/-- **A positive parametrisation** is the inverse of a positive chart. -/
theorem exists_chart_of_preservesAt {G : Space → M}
    (hG : ∀ᶠ y in 𝓝 0, ContMDiffAt (𝓡 3) (𝓡 3) ∞ G y)
    (h : (Manifold.Orientation.euclidean 3).PreservesAt o G 0) {V : Set Space} (hV : V ∈ 𝓝 0) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, G 0 ∈ e.source ∧ e (G 0) = 0 ∧ e.target ⊆ V ∧
      (∀ y ∈ e.target, e.symm y = G y) ∧
        o.PreservesAt (Manifold.Orientation.euclidean 3) e (G 0) := by
  obtain ⟨Φ, hΦ, hΦG⟩ := h.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint hG
  set K := (Φ.toOpenPartialHomeomorph.restr (interior V)) with hK
  have hKs : K.source = Φ.source ∩ interior V := by
    rw [hK, OpenPartialHomeomorph.restr_source, interior_interior]
    rfl
  have hKG : ∀ y ∈ K.source, K y = G y := fun y hy => (hΦG (hKs ▸ hy).1).symm
  have h0 : (0 : Space) ∈ K.source := hKs ▸ ⟨hΦ, mem_interior_iff_mem_nhds.2 hV⟩
  have hKc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ K K.source :=
    Φ.contMDiffOn.mono fun y hy => (hKs ▸ hy).1
  have hKi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ K.symm K.target :=
    Φ.symm.contMDiffOn.mono fun y hy => hy.1
  refine ⟨K.symm, K.symm.mem_maximalAtlas_of_contMDiffOn hKi hKc, ?_, ?_, fun y hy => ?_, hKG, ?_⟩
  · exact hKG 0 h0 ▸ K.map_source h0
  · exact hKG 0 h0 ▸ K.left_inv h0
  · exact interior_subset (hKs.subset hy).2
  · refine h.of_comp_right (ψ := K.symm) ?_ ?_ ?_
    · refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
      filter_upwards [K.open_source.mem_nhds h0] with y hy
      rw [Function.comp_apply, ← hKG y hy, K.left_inv hy]
      rfl
    · exact (hKi.contMDiffAt (K.open_target.mem_nhds (hKG 0 h0 ▸ K.map_source h0))
        ).mdifferentiableAt (by simp)
    · exact hG.self_of_nhds.mdifferentiableAt (by simp)

end Chart

/-- Coordinates about a point of an orbit on the unit circle: its linear coordinates and time. -/
def arcMap (u : ℝ → ℂ) (σ : ℝ) (y : Space) : ℂ × ℝ := arcPoint u (σ * y 0) (y 1) (y 2)

theorem arcMap_zero (u : ℝ → ℂ) (σ : ℝ) : arcMap u σ 0 = (u 0, 0) := by
  simp [arcMap, arcPoint, sheetPoint, cayley_zero]

theorem eventually_contDiffAt_arcMap {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (σ : ℝ) :
    ∀ᶠ y : Space in 𝓝 0, ContDiffAt ℝ ∞ (arcMap u σ) y := by
  have hA : ContDiff ℝ ∞ fun y : Space => σ * y 0 * Real.exp (y 2) :=
    (contDiff_const.mul (contDiff_coordinate 0)).mul
      (Real.contDiff_exp.comp (contDiff_coordinate 2))
  have hD : ContDiff ℝ ∞ fun y : Space => y 1 * Real.exp (-y 2) :=
    (contDiff_coordinate 1).mul (Real.contDiff_exp.comp (contDiff_coordinate 2).neg)
  have hr : ∀ {f : Space → ℝ} {y : Space}, ContDiffAt ℝ ∞ f y →
      ContDiffAt ℝ ∞ (fun p => (f p : ℂ)) y :=
    fun hf => Complex.ofRealCLM.contDiff.contDiffAt.comp _ hf
  filter_upwards [hA.continuous.continuousAt.eventually_ne (by simp : σ * (0 : Space) 0 *
      Real.exp ((0 : Space) 2) ≠ 1), hD.continuous.continuousAt.eventually_ne
      (by simp : (0 : Space) 1 * Real.exp (-(0 : Space) 2) ≠ 1)] with y h0 h1
  have ha := (contDiffAt_cayley h0).comp y hA.contDiffAt
  have hb := (contDiffAt_cayley h1).comp y hD.contDiffAt
  exact ((hr ((ha.add hb).div_const 2)).mul (hu.comp (contDiff_coordinate 2)).contDiffAt).prodMk
    ((ha.sub hb).div_const 2)

/-- The derivative of these coordinates. -/
theorem fderiv_arcMap {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {u' : ℂ} (hd : HasDerivAt u u' 0) (σ : ℝ)
    (v : Space) : fderiv ℝ (arcMap u σ) 0 v =
      (((σ * v 0 + v 1 : ℝ) : ℂ) * u 0 + v 2 * u', σ * v 0 - v 1) := by
  have hl : ∀ l, HasDerivAt (fun s : ℝ => (0 + s • v) l) (v l) 0 := fun l => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v l)
  have h00 : ∀ l, (0 + (0 : ℝ) • v) l = 0 := fun l => by simp
  have hc : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' 0 → f 0 = 0 →
      HasDerivAt (fun s => cayley (f s)) (2 * f') 0 := fun hf h0 => by
    refine ((hasDerivAt_cayley (by rw [h0]; norm_num)).comp 0 hf).congr_deriv ?_
    simp [h0]
  have hA := hc (((hl 0).const_mul σ).mul (hl 2).exp) (by simp)
  have hD := hc ((hl 1).mul (hl 2).neg.exp) (by simp)
  have hu2 : HasDerivAt (fun s : ℝ => u ((0 + s • v) 2)) (v 2 * u') 0 := by
    refine (HasDerivAt.scomp (0 : ℝ) (g₁ := u) (g₁' := u') (by rwa [h00]) (hl 2)).congr_deriv ?_
    simp
  have hd : HasLineDerivAt ℝ (arcMap u σ) _ 0 v :=
    (((hA.add hD).div_const 2).ofReal_comp.mul hu2).prodMk ((hA.sub hD).div_const 2)
  rw [← (eventually_contDiffAt_arcMap hu σ).self_of_nhds.differentiableAt (by simp)
    |>.lineDeriv_eq_fderiv, hd.lineDeriv]
  refine Prod.ext ?_ ?_
  · simp [cayley_zero]
    exact .inl (by ring)
  · simp
    ring

/-- These coordinates are positive if the sign is that of the speed on the unit circle. -/
theorem preservesAt_arcMap {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (h1 : ‖u 0‖ = 1) {c σ r δ : ℝ}
    (hd : HasDerivAt u (c * I * u 0) 0) (hc : 0 < σ * c) (hr : 0 < r) (hδ : 0 < δ) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun y => ofModel r δ (arcMap u σ y)) 0 := by
  have hg : fderiv ℝ (fun y => ofModel r δ (arcMap u σ y)) 0 =
      (ofModel r δ).comp (fderiv ℝ (arcMap u σ) 0) :=
    ((ofModel r δ).hasFDerivAt.comp _ ((eventually_contDiffAt_arcMap hu σ).self_of_nhds
      |>.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hn : (u 0).re * (u 0).re + (u 0).im * (u 0).im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, h1, one_pow]
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hg, Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, ContinuousLinearMap.comp_apply, fderiv_arcMap hu hd]
  simp [ofModel]
  have h2 : 0 < r⁻¹ * r⁻¹ * δ * (σ * c) := by positivity
  refine h2.trans_eq ?_
  linear_combination (-(r⁻¹ * r⁻¹ * δ * (σ * c))) * hn

/-- An orbit through the open middle disc stays in the double cone over this disc. -/
theorem normSq_lt_of_middle {ε M : ℝ} {c : ℂ → ℝ} {γ : ℝ → ℂ × ℝ} (hε : 0 < ε)
    (hγ : ∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ) {a : ℝ} (h0 : (γ a).2 = 0)
    (hn : ‖(γ a).1‖ < 1) {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : ℝ) :
    normSq (γ τ).1 < (1 - σ * (γ τ).2) ^ 2 := by
  have hl := fun τ => (level_lt_one_of_middle hε hγ h0 hn τ).1
  have hp : ∀ τ, HasDerivAt (fun σ => toPlane (γ σ)) (planeField ε M (toPlane (γ τ))) τ :=
    fun τ => hasDerivAt_plane (hγ τ)
  have hc : Continuous fun τ => σ + (γ τ).2 :=
    continuous_const.add (continuous_snd.comp
      (continuous_iff_continuousAt.2 fun τ => (hγ τ).continuousAt))
  refine sub_neg.1 (FloerAnalysis.LinearEquation.neg_of_neg
    (x := fun τ => normSq (γ τ).1 - (1 - σ * (γ τ).2) ^ 2) hc (fun τ => ?_) (t₀ := a) ?_ τ)
  · refine ((hasDerivAt_fst hp τ).sub ((((hasDerivAt_snd hp τ).const_mul σ).const_sub 1).pow 2)
      ).congr_deriv ?_
    rw [cut_eq_one hε (by linarith [hl τ]), lift_eq hε (by linarith [hl τ])]
    simp only [level, toPlane]
    push_cast
    linear_combination ((γ τ).2 ^ 2 * σ - (γ τ).2 - (γ τ).2 * normSq (γ τ).1) * hσ
  · rw [h0, normSq_eq_norm_sq]
    nlinarith [norm_nonneg (γ a).1]

namespace FlowBoxes

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  (B : FlowBoxes M N) {o : Manifold.Orientation (𝓡 3) M} {i : Fin N}

/-- **Positive coordinates about a point of a rim** in which the linear coordinates are the first
two. -/
theorem exists_rimChart (ho : ∀ x ∈ (B.chart i).source,
    o.PreservesAt (Manifold.Orientation.euclidean 3) (B.chart i) x) {u : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (h1 : ‖u 0‖ = 1) {c σ : ℝ} (hd : HasDerivAt u (c * I * u 0) 0)
    (hc : 0 < σ * c) {V : Set Space} (hV : V ∈ 𝓝 0) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, B.point i (u 0, 0) ∈ e.source ∧
      e (B.point i (u 0, 0)) = 0 ∧ e.target ⊆ V ∧
        (∀ y ∈ e.target, e.symm y = B.point i (arcMap u σ y)) ∧
          o.PreservesAt (Manifold.Orientation.euclidean 3) e (B.point i (u 0, 0)) := by
  set g : Space → Space := fun y => ofModel B.radius B.halfHeight (arcMap u σ y)
  have hg0 : g 0 ∈ (B.chart i).target := by
    simp only [g, arcMap_zero]
    exact B.subset_target i ⟨_, B.mem_box_rim h1, rfl⟩
  have hgc : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ g y := by
    filter_upwards [eventually_contDiffAt_arcMap hu σ] with y hy
    exact (ofModel B.radius B.halfHeight).contDiff.contDiffAt.comp _ hy
  have hGc : ∀ᶠ y in 𝓝 0, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => B.point i (arcMap u σ y)) y := by
    filter_upwards [hgc, hgc.self_of_nhds.continuousAt.eventually
      ((B.chart i).open_target.mem_nhds hg0)] with y h2 h3
    exact (contMDiffAt_symm_of_mem_maximalAtlas (B.chart_mem i) h3).comp y h2.contMDiffAt
  have h2 := exists_chart_of_preservesAt (o := o) hGc ?_ hV
  · simpa only [arcMap_zero] using h2
  · have h3 := preservesAt_arcMap hu h1 hd hc B.radius_pos B.halfHeight_pos
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := B.chart i)
      (ho _ ((B.chart i).map_target hg0)) (h3.congr_of_eventuallyEq ?_) ?_ ?_
    · filter_upwards [hgc.self_of_nhds.continuousAt.eventually
        ((B.chart i).open_target.mem_nhds hg0)] with y hy
      exact ((B.chart i).right_inv hy).symm
    · exact (contMDiffAt_of_mem_maximalAtlas (B.chart_mem i) ((B.chart i).map_target hg0)
        ).mdifferentiableAt (by simp)
    · exact hGc.self_of_nhds.mdifferentiableAt (by simp)

end General

variable {M : ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N}
  {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField) {i : Fin N} {u : ℝ → ℂ} {w w' : ℂ}
include hψ

/-- Near an arc of a rim the flow is a translation in time, forwards and backwards. -/
theorem flow_arcPoint_of_le (hu : IsRimOrbit (B.turning i) u w w') {η : ℝ} (hη : η < 1)
    (h : ∀ x, |x| ≤ η → 1 / 2 ≤ cayley x ∧ cayley x ^ 2 ≤ 1 + B.thickness) {A D τ τ' : ℝ}
    (hA : |A| * Real.exp τ ≤ η) (hD : |D| * Real.exp (-τ) ≤ η) (hA' : |A| * Real.exp τ' ≤ η)
    (hD' : |D| * Real.exp (-τ') ≤ η) :
    ψ (τ' - τ) (B.point i (arcPoint u A D τ)) = B.point i (arcPoint u A D τ') := by
  rcases le_total τ τ' with h1 | h1
  · exact flow_arcPoint hψ hu.norm_eq hu.hasDerivAt hη h h1 hA' hD
  · rw [← flow_arcPoint hψ hu.norm_eq hu.hasDerivAt hη h h1 hA hD', ← hψ.map_add]
    simp [hψ.map_zero]

/-- The outer branch of a saddle of index two goes to a sink. -/
theorem exists_tendsto_outer (hl : B.HasLines) (hw : w ∈ rimZeros (B.turning i) (-1)) :
    ∃ k, Tendsto (fun t => ψ t (B.point i (B.radius * w, 2))) atTop (𝓝 (B.point k (0, -1))) := by
  refine exists_tendsto_sink hψ hl hw (fun h => ?_)
    (tendsto_outer hψ hw.1 (eq_zero_of_mem_rimZeros hw))
  have h1 := congrArg (B.coord i) h
  rw [B.coord_point i ?_, B.coord_point i (B.mem_box_rim hw.1)] at h1
  · exact two_ne_zero (congrArg Prod.snd h1)
  · refine ⟨?_, by norm_num⟩
    rw [normSq_eq_norm_sq, norm_mul, hw.1, Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
    exact B.isThreshold.sq_lt.le

/-- **Where the orbits near a point of an arc go.** -/
theorem eventually_goesTo (hl : B.HasLines) (hu : IsRimOrbit (B.turning i) u w w') (σ : ℝ) :
    ∀ᶠ y : Space in 𝓝 0,
      (σ * y 0 = 0 → Tendsto (fun t => ψ t (B.point i (arcMap u σ y))) atTop
        (𝓝 (B.point i (w', 0)))) ∧
      (σ * y 0 ≠ 0 → ∃ k, Tendsto (fun t => ψ t (B.point i (arcMap u σ y))) atTop
        (𝓝 (B.point k (0, -1)))) := by
  obtain ⟨k, hk⟩ := exists_tendsto_outer hψ hl hu.target_mem
  have hc : Tendsto (fun y : Space => (σ * y 0, y 1, y 2)) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun y : Space => (σ * y 0, y 1, y 2) := by fun_prop
    exact h1.tendsto' 0 0 (by simp)
  filter_upwards [hc.eventually (eventually_fate hψ hu (B.isLinearZero (k := 3) ⟨k, rfl⟩) hk)]
    with y ⟨h1, h2, h3⟩
  exact ⟨h1, fun h => h.lt_or_gt.elim (fun h => ⟨i, h2 h⟩) fun h => ⟨k, h3 h⟩⟩

/-- **Where the orbits near a point of an arc come from.** -/
theorem eventually_comesFrom (hl : B.reverse.HasLines) (hu : IsRimOrbit (B.turning i) u w w')
    (σ : ℝ) : ∀ᶠ y : Space in 𝓝 0,
      (y 1 = 0 → Tendsto (fun t => ψ t (B.point i (arcMap u σ y))) atBot
        (𝓝 (B.point i (w, 0)))) ∧
      (y 1 ≠ 0 → ∃ k, Tendsto (fun t => ψ t (B.point i (arcMap u σ y))) atBot
        (𝓝 (B.point k (0, 1)))) := by
  have hn : B.reverse.newField = fun y => -B.newField y := funext B.newField_reverse
  have hψ' : IsFlowOf (fun t => ψ (-t)) B.reverse.newField := hn ▸ hψ.reverse
  have hu' : IsRimOrbit (B.reverse.turning i) (fun τ => u (-τ)) w' w := hu.reverse
  obtain ⟨k, hk⟩ := exists_tendsto_outer hψ' hl hu'.target_mem
  have hc : Tendsto (fun y : Space => (y 1, σ * y 0, -y 2)) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun y : Space => (y 1, σ * y 0, -y 2) := by fun_prop
    exact h1.tendsto' 0 0 (by simp)
  have hflip : ∀ y : Space, B.reverse.point i (arcPoint (fun τ => u (-τ)) (y 1) (σ * y 0) (-y 2)) =
      B.point i (arcMap u σ y) := fun y => by
    rw [B.point_reverse, arcPoint_neg, neg_neg]
    rfl
  have hlim : ∀ {x p : M.carrier}, Tendsto (fun t => ψ (-t) x) atTop (𝓝 p) →
      Tendsto (fun t => ψ t x) atBot (𝓝 p) := fun h =>
    (h.comp tendsto_neg_atBot_atTop).congr fun t => by simp
  filter_upwards [hc.eventually (eventually_fate hψ' hu'
    (B.reverse.isLinearZero (k := 3) ⟨k, rfl⟩) hk)] with y ⟨h1, h2, h3⟩
  simp only [hflip, B.point_reverse, neg_zero, neg_neg] at h1 h2 h3
  exact ⟨fun h => hlim (h1 h), fun h => h.lt_or_gt.elim (fun h => ⟨i, hlim (h2 h)⟩)
    fun h => ⟨k, hlim (h3 h)⟩⟩

/-- **The orbits through the open middle disc** near a point of an arc. -/
theorem exists_eq_middle_iff (hu : IsRimOrbit (B.turning i) u w w') {η : ℝ} (hη : η < 1)
    (h : ∀ x, |x| ≤ η → 1 / 2 ≤ cayley x ∧ cayley x ^ 2 ≤ 1 + B.thickness) {A D τ : ℝ}
    (hA : |A| * Real.exp τ ≤ η) (hD : |D| * Real.exp (-τ) ≤ η) :
    (∃ t, ∃ z : ℂ, ‖z‖ < 1 ∧ ψ t (B.point i (arcPoint u A D τ)) = B.point i (z, 0)) ↔
      A < 0 ∧ D < 0 := by
  have hA' : |A * Real.exp τ| ≤ η := by rwa [abs_mul, Real.abs_exp]
  have hD' : |D * Real.exp (-τ)| ≤ η := by rwa [abs_mul, Real.abs_exp]
  constructor
  · rintro ⟨t, z, hz, ht⟩
    obtain ⟨γ, hγ, hγt, h1⟩ := exists_orbit_of_middle hψ i hz t
    have h2 := h1 0
    rw [← ht, ← hψ.map_add, zero_sub, neg_add_cancel, hψ.map_zero] at h2
    have hl := (level_lt_one_of_middle B.thickness_pos hγ (a := t) (by rw [hγt]) (by rwa [hγt]) 0).1
    have h3 : arcPoint u A D τ = γ 0 := by
      have h3 := congrArg (B.coord i) h2
      rwa [B.coord_point i (show arcPoint u A D τ ∈ box B.thickness from
        mem_box_sheetPoint (hu.norm_eq τ) (h _ hA').2 (h _ hD').2),
        B.coord_point i (mem_box_of_level_le_one hl.le)] at h3
    have h4 := fun σ hσ => normSq_lt_of_middle (σ := σ) B.thickness_pos hγ (a := t) (by rw [hγt])
      (by rwa [hγt]) hσ 0
    rw [← h3, arcPoint, sheetPoint, normSq_mul, normSq_ofReal, normSq_eq_norm_sq, hu.norm_eq] at h4
    have h5 := h4 1 (by norm_num)
    have h6 := h4 (-1) (by norm_num)
    have h7 := (h _ hA').1
    have h8 := (h _ hD').1
    constructor
    · refine neg_of_mul_neg_left ((cayley_lt_one_iff ((le_abs_self _).trans_lt (hA'.trans_lt hη))).1
        (not_le.1 fun h9 => ?_)) (Real.exp_pos τ).le
      nlinarith
    · refine neg_of_mul_neg_left ((cayley_lt_one_iff ((le_abs_self _).trans_lt (hD'.trans_lt hη))).1
        (not_le.1 fun h9 => ?_)) (Real.exp_pos (-τ)).le
      nlinarith
  · rintro ⟨hA0, hD0⟩
    obtain ⟨α, hα⟩ : ∃ α, Real.exp α = -A := ⟨_, Real.exp_log (neg_pos.2 hA0)⟩
    obtain ⟨δ, hδ⟩ : ∃ δ, Real.exp δ = -D := ⟨_, Real.exp_log (neg_pos.2 hD0)⟩
    rw [abs_of_neg hA0, ← hα, ← Real.exp_add] at hA
    rw [abs_of_neg hD0, ← hδ, ← Real.exp_add] at hD
    set m : ℝ := Real.exp ((α + δ) / 2)
    have h1 : A * Real.exp ((δ - α) / 2) = -m := by
      rw [← neg_neg A, ← hα, neg_mul, ← Real.exp_add]
      congr 2
      ring
    have h2 : D * Real.exp (-((δ - α) / 2)) = -m := by
      rw [← neg_neg D, ← hδ, neg_mul, ← Real.exp_add]
      congr 2
      ring
    have hm0 : 0 < m := Real.exp_pos _
    have hm : m ≤ η := by
      rcases le_total (α + τ) (δ + -τ) with h3 | h3
      · exact (Real.exp_le_exp.2 (by linarith)).trans hD
      · exact (Real.exp_le_exp.2 (by linarith)).trans hA
    have hm1 := h (-m) (by rwa [abs_neg, abs_of_pos hm0])
    refine ⟨(δ - α) / 2 - τ, (cayley (-m) : ℂ) * u ((δ - α) / 2), ?_, ?_⟩
    · rw [norm_mul, hu.norm_eq, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [hm1.1]), cayley_lt_one_iff (by linarith)]
      exact neg_neg_of_pos hm0
    · rw [abs_mul, Real.abs_exp] at hA' hD'
      rw [flow_arcPoint_of_le hψ hu hη h hA' hD'
        (by rwa [← Real.abs_exp, ← abs_mul, h1, abs_neg, abs_of_pos hm0])
        (by rwa [← Real.abs_exp (-_), ← abs_mul, h2, abs_neg, abs_of_pos hm0]), arcPoint, h1, h2]
      simp [sheetPoint]

omit hψ in
/-- **Crossing boxes at the arcs of the rims**, and the orbits through the open middle disc in
them. -/
theorem exists_isCrossingBox (h : B.Settles) (h' : B.reverse.Settles) (hl : B.HasLines)
    (hl' : B.reverse.HasLines)
    (ho : ∀ x ∈ (B.chart i).source, (Manifold.Orientation.ofOther M.orientation).PreservesAt
      (Manifold.Orientation.euclidean 3) (B.chart i) x)
    (hu : IsRimOrbit (B.turning i) u w w') {σ : ℝ} (hσ : 0 < σ * B.turning i (u 0)) :
    ∃ e, IsCrossingBox (toLinearZeroFlow h h') (B.point i (w, 0)) (B.point i (w', 0))
        (B.point i (u 0, 0)) e ∧
      (∀ y ∈ e.target, e.symm y = B.point i (arcMap u σ y)) ∧
        ∀ x ∈ e.source, (∃ t, ∃ z : ℂ, ‖z‖ < 1 ∧
          (toLinearZeroFlow h h').flow t x = B.point i (z, 0)) ↔ σ * e x 0 < 0 ∧ e x 1 < 0 := by
  obtain ⟨η, hη, hnear⟩ := exists_cayley_near B.thickness_pos
  set H := toLinearZeroFlow h h'
  have hψ : IsFlowOf H.flow B.newField := H.isFlow
  have hV1 : ∀ᶠ y : Space in 𝓝 0, |σ * y 0| * Real.exp (y 2) < η ∧ |y 1| * Real.exp (-y 2) < η := by
    have h1 : Continuous fun y : Space => |σ * y 0| * Real.exp (y 2) := by fun_prop
    have h2 : Continuous fun y : Space => |y 1| * Real.exp (-y 2) := by fun_prop
    exact (h1.continuousAt.eventually (gt_mem_nhds (by simpa using hη.1))).and
      (h2.continuousAt.eventually (gt_mem_nhds (by simpa using hη.1)))
  obtain ⟨e, he, hpe, he0, heV, hes, heo⟩ := B.exists_rimChart ho hu.contDiff (hu.norm_eq 0)
    (hu.hasDerivAt 0) hσ (hV1.and ((eventually_goesTo hψ hl hu σ).and
      (eventually_comesFrom hψ hl' hu σ)))
  have hσ0 : σ ≠ 0 := fun h1 => by simp [h1] at hσ
  have hx : ∀ x ∈ e.source, B.point i (arcMap u σ (e x)) = x := fun x hx => by
    rw [← hes _ (e.map_source hx), e.left_inv hx]
  have hx' : ∀ x ∈ e.source, B.point i (arcPoint u (σ * e x 0) (e x 1) (e x 2)) = x := hx
  refine ⟨e, ⟨he, hpe, he0, exists_basis_of_preservesAt heo, fun x hxe => ?_, fun x hxe k hk => ?_,
    fun x hxe k hk => ?_⟩, hes, fun x hxe => ?_⟩
  · refine differential_eq_single hψ he hxe ?_
    have h1 : Continuous fun s : ℝ => e x + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      fun_prop
    filter_upwards [h1.continuousAt.eventually (e.open_target.mem_nhds
      (by simpa using e.map_source hxe))] with s hs
    have h2 := (heV (e.map_source hxe)).1
    have h3 := (heV hs).1
    have hy : ∀ l, (e x + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) l =
        e x l + if l = 2 then s else 0 := fun l => by simp
    simp only [hy] at h3
    have h4 := flow_arcPoint_of_le hψ hu hη.2 hnear h2.1.le h2.2.le
      (τ' := e x 2 + s) (by simpa using h3.1.le) (by simpa using h3.2.le)
    rw [add_sub_cancel_left, hx' x hxe] at h4
    have h5 : H.flow s x = e.symm (e x + s • EuclideanSpace.single 2 1) := by
      rw [hes _ hs, arcMap, hy, hy, hy]
      simpa using h4
    rw [h5, e.right_inv hs]
  · obtain ⟨-, -, h1, h2⟩ := heV (e.map_source hxe)
    rw [hx x hxe] at h1 h2
    by_cases h0 : e x 1 = 0
    · exact ⟨fun h3 => ⟨tendsto_nhds_unique h3 (h1 h0), h0⟩, fun h3 => h3.1 ▸ h1 h0⟩
    · obtain ⟨j, hj⟩ := h2 h0
      refine iff_of_false (fun h3 => ?_) fun h3 => h0 h3.2
      exact zero_ne_one (LinearZeroFlow.eq_of_mem_zeros
        ((B.finite_zerosOf 0).mem_toFinset.2 ⟨j, rfl⟩) (tendsto_nhds_unique h3 hj ▸ hk))
  · obtain ⟨-, ⟨h1, h2⟩, -⟩ := heV (e.map_source hxe)
    rw [hx x hxe] at h1 h2
    by_cases h0 : e x 0 = 0
    · exact ⟨fun h3 => ⟨tendsto_nhds_unique h3 (h1 (by rw [h0, mul_zero])), h0⟩,
        fun h3 => h3.1 ▸ h1 (by rw [h0, mul_zero])⟩
    · obtain ⟨j, hj⟩ := h2 (mul_ne_zero hσ0 h0)
      refine iff_of_false (fun h3 => ?_) fun h3 => h0 h3.2
      exact absurd (LinearZeroFlow.eq_of_mem_zeros
        ((B.finite_zerosOf 3).mem_toFinset.2 ⟨j, rfl⟩) (tendsto_nhds_unique h3 hj ▸ hk))
          (by norm_num)
  · have h1 := (heV (e.map_source hxe)).1
    rw [← exists_eq_middle_iff hψ hu hη.2 hnear h1.1.le h1.2.le, hx' x hxe]

end FlowBoxes

end FurtherProofs.TautFoliation.RimField

end
