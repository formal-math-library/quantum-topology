/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceModel
import Canon.Lemmas.Skein.PlaneDiscs
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph

/-!
# The faces of a smooth ideal triangulation have half-plane charts

A smoothly triangulated surface is diffeomorphic to the glued space of its triangles, in which
the triangles are glued affinely.  The chart of the triangle of
`FurtherTheorems.SLnInjective.exists_faceModel` is affine near the ports, so the charts of two faces
along an edge differ there by the half-turn about the port.

## Main statement

* `FurtherTheorems.SLnInjective.exists_isFaceCharts`
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Surface Surface.IdealRealization

noncomputable section

namespace FurtherTheorems.SLnInjective

section Atlas

variable {F E : Type*} {side : F → Fin 3 → E} [hs : Fact (SideLeTwo side)]

/-- A map to the glued space which is, in a chart of its atlas, smooth with positive Jacobian is
smooth and preserves the orientation. -/
theorem contMDiffAt_of_atlas {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {f : H → IdealRealization side} {x : H}
    {c : OpenPartialHomeomorph (IdealRealization side) (EuclideanHalfSpace 2)}
    (hc : c ∈ atlasSet hs.out) {Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΦ : ContDiffAt ℝ ∞ Φ (I x)) (hdet : 0 < (fderiv ℝ Φ (I x)).det)
    (htgt : (𝓡∂ 2).symm (Φ (I x)) ∈ c.target) (hnn : ∀ᶠ y in 𝓝 x, 0 ≤ Φ (I y) 0)
    (hev : ∀ᶠ y in 𝓝 x, f y = c.symm ((𝓡∂ 2).symm (Φ (I y)))) :
    ContMDiffAt I (𝓡∂ 2) ∞ f x ∧
      (Manifold.Orientation.ofModel I (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)).PreservesAt
        (orientation (side := side)) f x := by
  have hΦc : ContinuousAt (fun y => (𝓡∂ 2).symm (Φ (I y))) x :=
    (𝓡∂ 2).continuous_symm.continuousAt.comp (hΦ.continuousAt.comp I.continuous.continuousAt)
  have hfx : f x = c.symm ((𝓡∂ 2).symm (Φ (I x))) := hev.self_of_nhds
  have hcont : ContinuousAt f x := by
    refine ContinuousAt.congr ?_ (hev.mono fun y hy => hy.symm)
    exact ContinuousAt.comp (x := x) (f := fun y => (𝓡∂ 2).symm (Φ (I y))) (g := c.symm)
      (c.continuousAt_symm htgt) hΦc
  have hsrc : f x ∈ c.source := hfx ▸ c.map_target htgt
  obtain ⟨φ, hφ, hφe⟩ := exists_isPosAffine_chart hs.out hc (chartAt_mem_atlasSet (f x)) hsrc
    (mem_chart_source _ _)
  obtain ⟨L, hL, hLd⟩ := hφ.hasFDerivAt
  have hcoord : ∀ᶠ y in 𝓝 x, (chartAt (EuclideanHalfSpace 2) (f x) (f y)).1 = φ (Φ (I y)) := by
    filter_upwards [hcont.eventually hφe, hev, hnn, hΦc.eventually (c.open_target.mem_nhds htgt)]
      with y h1 h2 h3 h4
    rw [h1, h2, c.right_inv h4, coe_modelSymm h3]
  have hw : writtenInExtChartAt I (𝓡∂ 2) x f =ᶠ[𝓝[range I] (I x)] fun u => φ (Φ u) := by
    have h1 : ∀ᶠ u in 𝓝[range I] (I x),
        (chartAt (EuclideanHalfSpace 2) (f x) (f (I.symm u))).1 = φ (Φ (I (I.symm u))) := by
      have h2 : Tendsto I.symm (𝓝[range I] (I x)) (𝓝 x) := by
        have h3 := I.continuous_symm.continuousAt (x := I x)
        rw [ContinuousAt, I.left_inv] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      exact h2.eventually hcoord
    filter_upwards [h1, self_mem_nhdsWithin] with u h2 hu
    rw [I.right_inv hu] at h2
    exact h2
  have hw0 : writtenInExtChartAt I (𝓡∂ 2) x f (I x) = φ (Φ (I x)) :=
    hw.self_of_nhdsWithin (mem_range_self x)
  have hmf : HasMFDerivAt I (𝓡∂ 2) f x (L ∘L fderiv ℝ Φ (I x)) := by
    refine ⟨hcont, ?_⟩
    exact (((hLd _).comp _ (hΦ.differentiableAt (by simp)).hasFDerivAt
      ).hasFDerivWithinAt).congr_of_eventuallyEq hw hw0
  have hLdet : 0 < LinearMap.det ((L ∘L fderiv ℝ Φ (I x) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (mul_pos hL hdet).trans_eq (LinearMap.det_comp
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) _).symm
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.equivOfDetNeZero _ hLdet.ne'
  refine ⟨contMDiffAt_iff.2 ⟨hcont, ?_⟩, A, fun v => ?_, ?_⟩
  · exact (((hφ.contDiff ∞).contDiffAt.comp _ hΦ).contDiffWithinAt).congr_of_eventuallyEq hw hw0
  · rw [hmf.mfderiv]
    rfl
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    have hA : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
        planeOrientation = planeOrientation :=
      (_root_.Orientation.map_eq_iff_det_pos planeOrientation A (by simp)).2 hLdet
    exact (congrArg _ (Basis.orientation_reindex _ _).symm).trans hA

end Atlas

/-! ### The chart of a face of the glued space -/

section Model

variable {F E : Type*} (side : F → Fin 3 → E) (ε : ℝ)
  (D : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2))

/-- The window around the port of the side `k`. -/
def window (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∀ i, |(p - !₂[0, portPlace k]) i| < 1 / 2}

/-- A point lies in the window of at most one port. -/
theorem window_unique {j k : Fin 3} {p : EuclideanSpace ℝ (Fin 2)} (hj : p ∈ window j)
    (hk : p ∈ window k) : j = k := by
  have h1 : |p 1 - portPlace j| < 1 / 2 := by simpa using hj 1
  have h2 : |p 1 - portPlace k| < 1 / 2 := by simpa using hk 1
  obtain ⟨a, b⟩ := abs_lt.1 h1
  obtain ⟨c, d⟩ := abs_lt.1 h2
  by_contra hjk
  fin_cases j <;> fin_cases k <;>
    first | exact hjk rfl | (norm_num [portPlace] at a b c d; linarith)

open Classical in
/-- The half-plane chart of the face `f` of the glued space: in the windows it is the affine chart
around the side, elsewhere the chart of the triangle. -/
def modelChart (f : F) (p : EuclideanSpace ℝ (Fin 2)) : IdealRealization side :=
  if h : ∃ k, p ∈ window k then
    edgeChartInv side f h.choose
      (!₂[0, -(1 / 2)] + ε • (p - !₂[0, portPlace h.choose]) + edgeShift side f h.choose)
  else mkOfPlane side f (sidePoint 0 (ofHalf (D p)))

/-- The chart of a face in the window of a port. -/
theorem modelChart_of_mem (f : F) {k : Fin 3} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ window k) :
    modelChart side ε D f p = edgeChartInv side f k
      (!₂[0, -(1 / 2)] + ε • (p - !₂[0, portPlace k]) + edgeShift side f k) := by
  have h : ∃ k, p ∈ window k := ⟨k, hp⟩
  rw [modelChart, dif_pos h, window_unique h.choose_spec hp]

variable {ε D}

/-- The chart of a face in the half of the window over the face. -/
theorem modelChart_of_mem_of_nonneg (hε : 0 < ε) (f : F) {k : Fin 3} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ window k) (h0 : 0 ≤ p 0) :
    modelChart side ε D f p =
      mkOfPlane side f (sidePoint k (!₂[0, -(1 / 2)] + ε • (p - !₂[0, portPlace k]))) := by
  rw [modelChart_of_mem side ε D f hp, edgeChartInv_of_le, add_sub_cancel_right]
  have : 0 ≤ ε * p 0 := mul_nonneg hε.le h0
  simpa using this

/-- The chart of a face over the open half-plane. -/
theorem modelChart_of_pos (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hD : ∀ k (z : EuclideanSpace ℝ (Fin 2)), (∀ i, |z i| ≤ 1 / 2) →
      D (!₂[0, portPlace k] + z) = toHalf (offMiddle k (ε • z))) (f : F)
    {p : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < p 0) :
    modelChart side ε D f p = mkOfPlane side f (sidePoint 0 (ofHalf (D p))) := by
  by_cases h : ∃ k, p ∈ window k
  · obtain ⟨k, hk⟩ := h
    rw [modelChart_of_mem_of_nonneg side hε f hk h0.le]
    have h1 := hD k (p - !₂[0, portPlace k]) fun i => (hk i).le
    rw [add_sub_cancel] at h1
    have h2 : ∀ i, |(ε • (p - !₂[0, portPlace k])) i| ≤ 1 / 8 := fun i => by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hε]
      have := mul_le_mul hε' (hk i).le (abs_nonneg _) (by norm_num)
      linarith
    have h3 := offMiddle_mem k h2 (by
      have : 0 ≤ ε * p 0 := mul_nonneg hε.le h0.le
      simpa using this)
    rw [h1, ofHalf_toHalf h3.2, h3.1]
  · rw [modelChart, dif_neg h]

end Model

section Smooth

variable {F E : Type*} {side : F → Fin 3 → E} [hs : Fact (SideLeTwo side)] {ε : ℝ}
  {D : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)}

/-- The chart of a face is smooth and preserves the orientation over the open half-plane. -/
theorem modelChart_smooth_of_pos (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hDo : (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2) D)
    (hDs : ∀ p, SignType.sign (D p 0) = SignType.sign (p 0))
    (hD : ∀ k (z : EuclideanSpace ℝ (Fin 2)), (∀ i, |z i| ≤ 1 / 2) →
      D (!₂[0, portPlace k] + z) = toHalf (offMiddle k (ε • z))) (f : F)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) :
    ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (modelChart side ε D f) p ∧
      (Manifold.Orientation.euclidean 2).PreservesAt (orientation (side := side))
        (modelChart side ε D f) p := by
  have hpos : ∀ q : EuclideanSpace ℝ (Fin 2), 0 < q 0 → 0 < D q 0 := fun q hq => by
    rw [← sign_eq_one_iff, hDs, sign_eq_one_iff]
    exact hq
  have hev : ∀ᶠ q : EuclideanSpace ℝ (Fin 2) in 𝓝 p, 0 < q 0 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds hp
  have hDd : ContDiff ℝ ∞ D := D.contMDiff.contDiff
  have hreg : ∀ q : EuclideanSpace ℝ (Fin 2), 0 < q 0 →
      ofHalf (D q) ∈ faceRegion := fun q hq => ofHalf_mem (hpos q hq)
  refine contMDiffAt_of_atlas (I := 𝓡 2) (c := faceChart hs.out f) (Or.inl ⟨f, rfl⟩)
    (Φ := ofHalf ∘ D) ((contDiffAt_ofHalf (hpos p hp)).comp p hDd.contDiffAt) ?_ ?_ ?_ ?_
  · have h1 : HasFDerivAt (ofHalf ∘ D) _ p :=
      ((contDiffAt_ofHalf (hpos p hp)).differentiableAt (by simp)).hasFDerivAt.comp p
        (hDd.differentiable (by simp) p).hasFDerivAt
    show 0 < (fderiv ℝ (ofHalf ∘ D) p).det
    rw [h1.fderiv]
    exact (mul_pos (det_fderiv_ofHalf_pos (hpos p hp))
      ((PlaneDiscs.euclidean_preservesAt_iff D p).1 (hDo p))).trans_eq (LinearMap.det_comp
      (fderiv ℝ ofHalf (D p) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) _).symm
  · show ((𝓡∂ 2).symm (ofHalf (D p))).1 ∈ faceRegion
    rw [coe_modelSymm (hreg p hp).1.le]
    exact hreg p hp
  · exact hev.mono fun q hq => (hreg q hq).1.le
  · refine hev.mono fun q hq => ?_
    rw [modelChart_of_pos side hε hε' hD f hq]
    show _ = mkOfPlane side f (sidePoint 0 ((𝓡∂ 2).symm (ofHalf (D q))).1)
    rw [coe_modelSymm (hreg q hq).1.le]

/-- Small multiples of the points of a window. -/
theorem abs_smul_sub_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {k : Fin 3} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ window k) (i : Fin 2) : |(ε • (p - !₂[0, portPlace k])) i| ≤ 1 / 8 := by
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hε]
  have := mul_le_mul hε' (hp i).le (abs_nonneg _) (by norm_num)
  linarith

/-- The chart of a face is smooth and preserves the orientation in the window of a port, up to the
boundary line if the side is in the boundary. -/
theorem modelChart_smooth_of_mem (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (f : F) {k : Fin 3}
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {x : H}
    (hx : I x ∈ window k) (hb : IsBoundarySide side f k → ∀ y : H, 0 ≤ I y 0) :
    ContMDiffAt I (𝓡∂ 2) ∞ (fun y => modelChart side ε D f (I y)) x ∧
      (Manifold.Orientation.ofModel I (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)).PreservesAt
        (orientation (side := side)) (fun y => modelChart side ε D f (I y)) x := by
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q =>
    !₂[0, -(1 / 2)] + ε • (q - !₂[0, portPlace k]) + edgeShift side f k
  have hwin : IsOpen (window k) := by
    have e : window k = ⋂ i, {p | |(p - !₂[0, portPlace k]) i| < 1 / 2} := by
      ext p
      simp [window]
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_id.sub continuous_const)).abs
      continuous_const
  have hev : ∀ᶠ y in 𝓝 x, I y ∈ window k :=
    I.continuous.continuousAt.eventually (hwin.mem_nhds hx)
  have hnn : ∀ y, I y ∈ window k → 0 ≤ Φ (I y) 0 := fun y hy => by
    have h1 := (abs_le.1 (abs_smul_sub_le hε hε' hy 0)).1
    have h2 : Φ (I y) 0 = (ε • (I y - !₂[0, portPlace k])) 0 + edgeShift side f k 0 := by
      simp [Φ]
    rw [h2]
    by_cases hbd : IsBoundarySide side f k
    · have h3 := mul_nonneg hε.le (hb hbd y)
      rw [edgeShift_of_boundary hbd]
      simpa using h3
    · rw [edgeShift_of_not_boundary hbd]
      simp only [Matrix.cons_val_zero]
      linarith
  have hd : ∀ q, HasFDerivAt Φ (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) q :=
    fun q => ((((hasFDerivAt_id q).sub_const _).const_smul ε).const_add _).add_const _
  refine contMDiffAt_of_atlas (c := edgeChart hs.out f k) (Or.inr ⟨f, k, rfl⟩) (Φ := Φ)
    (by fun_prop) ?_ ?_ (hev.mono hnn) (hev.mono fun y hy => ?_)
  · rw [(hd _).fderiv, ContinuousLinearMap.det]
    simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
      LinearMap.det_id, mul_one]
    positivity
  · show ((𝓡∂ 2).symm (Φ (I x))).1 - edgeShift side f k ∈ edgeRegion
    rw [coe_modelSymm (hnn x hx)]
    show !₂[0, -(1 / 2)] + ε • (I x - !₂[0, portPlace k]) + edgeShift side f k -
      edgeShift side f k ∈ edgeRegion
    rw [add_sub_cancel_right]
    exact middle_add_mem (abs_smul_sub_le hε hε' hx)
  · rw [modelChart_of_mem side ε D f hy]
    show _ = edgeChartInv side f k ((𝓡∂ 2).symm (Φ (I y))).1
    rw [coe_modelSymm (hnn y hy)]

/-- The charts of two glued sides differ in the windows by the half-turn. -/
theorem modelChart_glued (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {f g : F} {k l : Fin 3}
    (hne : (f, k) ≠ (g, l)) (he : side f k = side g l) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ i, |z i| < 1 / 2) :
    modelChart side ε D f (!₂[0, portPlace k] + z) =
      modelChart side ε D g (!₂[0, portPlace l] - z) := by
  have key : ∀ {f g : F} {k l : Fin 3}, (f, k) ≠ (g, l) → side f k = side g l →
      ∀ {z : EuclideanSpace ℝ (Fin 2)}, (∀ i, |z i| < 1 / 2) → 0 ≤ z 0 →
      modelChart side ε D f (!₂[0, portPlace k] + z) =
        modelChart side ε D g (!₂[0, portPlace l] - z) := by
    intro f g k l hne he z hz h0
    have hk : !₂[0, portPlace k] + z ∈ window k := fun i => by simpa using hz i
    have hl : !₂[0, portPlace l] - z ∈ window l := fun i => by simpa using hz i
    rw [modelChart_of_mem_of_nonneg side hε f hk (by simpa using h0),
      modelChart_of_mem side ε D g hl, edgeChartInv_of_ne hs.out hne he, add_sub_cancel_right]
    · congr 2
      ext i
      fin_cases i
      · simp
      · simp
        ring
    · rw [add_sub_cancel_right]
      exact middle_add_mem (abs_smul_sub_le hε hε' hl)
    · have := mul_nonneg hε.le h0
      simpa using this
  rcases le_total 0 (z 0) with h0 | h0
  · exact key hne he hz h0
  · have h := key hne.symm he.symm (z := -z) (fun i => by simpa using hz i) (by simpa using h0)
    rw [← sub_eq_add_neg, sub_neg_eq_add] at h
    exact h.symm

end Smooth

/-! ### The charts of the faces of a surface -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}
  {lam : IdealTriangulation S F E}

/-- A smooth map from the glued space which preserves the orientation and carries the triangles to
the faces, with the sides fixed, turns the charts of the triangles into half-plane charts of the
faces. -/
theorem isFaceCharts_modelChart [hs : Fact (SideLeTwo lam.side)] {Θ : IdealRealization lam.side → S}
    (hΘs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ Θ) (hΘo : (orientation (side := lam.side)).Preserves o Θ)
    {η : F → idealTriangle ≃ₜ idealTriangle}
    (hη : ∀ f x, Θ (mk lam.side f x) = lam.faceMap f (η f x))
    (hηfix : ∀ f (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 → η f x = x) {ε : ℝ}
    {D : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4)
    (hDo : (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2) D)
    (hDs : ∀ p, SignType.sign (D p 0) = SignType.sign (p 0))
    (hD : ∀ k (z : EuclideanSpace ℝ (Fin 2)), (∀ i, |z i| ≤ 1 / 2) →
      D (!₂[0, portPlace k] + z) = toHalf (offMiddle k (ε • z))) :
    IsFaceCharts o lam fun f p => Θ (modelChart lam.side ε D f p) := by
  -- the point of the triangle over a point of the open half-plane
  have hpos : ∀ q : EuclideanSpace ℝ (Fin 2), 0 < q 0 ↔ 0 < D q 0 := fun q => by
    rw [← sign_eq_one_iff, ← hDs, sign_eq_one_iff]
  have hreg : ∀ q : EuclideanSpace ℝ (Fin 2), 0 < q 0 →
      sidePoint 0 (ofHalf (D q)) ∈ idealTriangle ∧ ∀ i, 0 < sidePoint 0 (ofHalf (D q)) i :=
    fun q hq => sidePoint_mem_of_faceRegion (ofHalf_mem ((hpos q).1 hq))
  have hκ : ∀ f q (hq : 0 < q 0), Θ (modelChart lam.side ε D f q) =
      lam.faceMap f (η f ⟨_, (hreg q hq).1⟩) := fun f q hq => by
    rw [modelChart_of_pos lam.side hε hε' hD f hq, mkOfPlane_of_mem f (hreg q hq).1, hη]
  -- the points of the open triangle are kept
  have hηpos : ∀ f (y : idealTriangle), (∀ i, 0 < (η f y : Fin 3 → ℝ) i) ↔
      ∀ i, 0 < (y : Fin 3 → ℝ) i := fun f y => by
    have key : ∀ z : idealTriangle, (∃ i, (z : Fin 3 → ℝ) i = 0) ∨ ∀ i, 0 < (z : Fin 3 → ℝ) i :=
      fun z => by
        by_contra! hcon
        obtain ⟨h1, i, hi⟩ := hcon
        exact h1 i (le_antisymm hi (idealTriangle_nonneg z.2 i))
    constructor
    · intro hy
      refine (key y).resolve_left ?_
      rintro ⟨i, hi⟩
      rw [hηfix f i y hi] at hy
      exact (hy i).ne' hi
    · intro hy
      refine (key (η f y)).resolve_left ?_
      rintro ⟨i, hi⟩
      have h1 := (η f).injective (hηfix f i _ hi)
      exact (hy i).ne' (h1 ▸ hi)
  have hb : ∀ f k, lam.IsBoundaryEdge (lam.side f k) ↔ IsBoundarySide lam.side f k := fun f k =>
    ⟨fun ⟨p, _, hu⟩ q hq => (hu q hq).trans (hu (f, k) rfl).symm,
      fun hb => ⟨(f, k), rfl, fun q hq => hb q hq⟩⟩
  have hcomp : ∀ {H : Type} [TopologicalSpace H]
      {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {o' : Manifold.Orientation I H}
      {u : H → IdealRealization lam.side} {x : H}, ContMDiffAt I (𝓡∂ 2) ∞ u x ∧
        o'.PreservesAt (orientation (side := lam.side)) u x →
      ContMDiffAt I (𝓡∂ 2) ∞ (fun y => Θ (u y)) x ∧ o'.PreservesAt o (fun y => Θ (u y)) x :=
    fun {_ _ _ _ _ x} hu => ⟨(hΘs _).comp x hu.1,
      (hΘo _).comp hu.2 (hΘs.mdifferentiable (by simp) _) (hu.1.mdifferentiableAt (by simp))⟩
  have hwin : ∀ k : Fin 3, ∀ s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      (!₂[0, portPlace k + s] : EuclideanSpace ℝ (Fin 2)) ∈ window k := fun k s hs i => by
    fin_cases i
    · simp
    · simpa using abs_lt.2 hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun f p hp => (hcomp (modelChart_smooth_of_pos hε hε' hDo hDs hD f hp)).1
  · exact fun f p hp => (hcomp (modelChart_smooth_of_pos hε hε' hDo hDs hD f hp)).2
  · intro f p hp q hq hpq
    simp only [hκ f p hp, hκ f q hq] at hpq
    have h1 := (lam.eq_of_faceMap_eq_of_pos ((hηpos f _).2 (hreg p hp).2) hpq).2
    have h2 := congrArg Subtype.val ((η f).injective h1)
    have h3 := congrArg (sideCoord 0) h2
    simp only [sideCoord_sidePoint] at h3
    have h4 := congrArg toHalf h3
    rw [toHalf_ofHalf ((hpos p).1 hp), toHalf_ofHalf ((hpos q).1 hq)] at h4
    exact D.injective h4
  · intro f
    ext s
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, (hηpos f _).2 (hreg p hp).2, (hκ f p hp).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : ∀ i, 0 < ((η f).symm x : Fin 3 → ℝ) i :=
        (hηpos f _).1 (by rwa [(η f).apply_symm_apply])
      have hv := sideCoord_mem_faceRegion ((η f).symm x).2 hx'
      have hp : 0 < D.symm (toHalf (sideCoord 0 ((η f).symm x))) 0 := by
        rw [hpos, D.apply_symm_apply]
        exact toHalf_pos hv
      refine ⟨_, hp, (hκ f _ hp).trans (congrArg (lam.faceMap f) ?_)⟩
      refine (congrArg (η f) (Subtype.ext ?_)).trans ((η f).apply_symm_apply x)
      show sidePoint 0 (ofHalf (D (D.symm (toHalf (sideCoord 0 ((η f).symm x)))))) = _
      rw [D.apply_symm_apply, ofHalf_toHalf (sidePoint_mem_of_faceRegion hv).1,
        sidePoint_sideCoord 0 (idealTriangle_sum ((η f).symm x).2 0)]
  · intro f δ hδ
    have hmem : ∀ y : idealTriangle, sideCoord 0 (y : Fin 3 → ℝ) ∈ sideDomain 0 := fun y => by
      rw [sideDomain, mem_preimage, sidePoint_sideCoord 0 (idealTriangle_sum y.2 0)]
      exact y.2
    have hc : Continuous fun y : idealTriangle => toHalf (sideCoord 0 (y : Fin 3 → ℝ)) :=
      continuous_iff_continuousAt.2 fun y => ContinuousAt.comp (g := toHalf)
        (f := fun y : idealTriangle => sideCoord 0 (y : Fin 3 → ℝ))
        (contDiffAt_toHalf (mem_sideDomain_zero_iff.1 (hmem y)).2.1.ne').continuousAt
        ((continuous_sideCoord 0).comp continuous_subtype_val).continuousAt
    have hcl : IsClosed (D '' {p | δ ≤ p 0}) := D.toHomeomorph.isClosedMap _
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
    have e : (fun p => Θ (modelChart lam.side ε D f p)) '' {p | δ ≤ p 0} = lam.faceMap f ''
        (η f '' ((fun y : idealTriangle => toHalf (sideCoord 0 (y : Fin 3 → ℝ))) ⁻¹'
          (D '' {p | δ ≤ p 0}))) := by
      ext s
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp0 : 0 < p 0 := hδ.trans_le hp
        refine ⟨_, ⟨⟨_, (hreg p hp0).1⟩, ⟨p, hp, ?_⟩, rfl⟩, (hκ f p hp0).symm⟩
        simp only [sideCoord_sidePoint, toHalf_ofHalf ((hpos p).1 hp0)]
      · rintro ⟨_, ⟨y, ⟨p, hp, hpy⟩, rfl⟩, rfl⟩
        have hp0 : 0 < p 0 := hδ.trans_le hp
        refine ⟨p, hp, (hκ f p hp0).trans (congrArg (fun z => lam.faceMap f (η f z))
          (Subtype.ext ?_))⟩
        show sidePoint 0 (ofHalf (D p)) = y
        rw [hpy, ofHalf_toHalf (hmem y), sidePoint_sideCoord 0 (idealTriangle_sum y.2 0)]
    rw [e]
    exact lam.isClosedMap_faceMap f _ ((η f).isClosedMap _ (hcl.preimage hc))
  · intro f k
    refine ⟨fun s => 1 / 2 - ε * s, fun s _ t _ hst => ?_, fun s hs => ?_⟩
    · have := mul_lt_mul_of_pos_left hst hε
      show 1 / 2 - ε * t < 1 / 2 - ε * s
      linarith
    · have hw := hwin k s hs
      have hx := (sidePoint_mem_idealTriangle (middle_add_mem (abs_smul_sub_le hε hε' hw))
        (by simp) k).1
      have h0 : sidePoint k (!₂[0, -(1 / 2)] + ε •
          (!₂[0, portPlace k + s] - !₂[0, portPlace k])) (k + 2) = 0 := by
        rw [sidePoint_add_two]
        simp
      refine ⟨⟨_, hx⟩, h0, ?_, ?_⟩
      · refine (sidePoint_add_one k _).trans ?_
        simp
        ring
      · rw [modelChart_of_mem_of_nonneg lam.side hε f hw (by simp), mkOfPlane_of_mem f hx, hη,
          hηfix f (k + 2) _ h0]
  · intro f k g l hne he t ht s hs
    have h1 := modelChart_glued (D := D) hε hε' hne he (z := !₂[t, s]) fun i => by
      fin_cases i
      · exact abs_lt.2 ht
      · exact abs_lt.2 hs
    have h2 : (!₂[0, portPlace k] + !₂[t, s] : EuclideanSpace ℝ (Fin 2)) =
        !₂[t, portPlace k + s] := by
      ext i
      fin_cases i <;> simp
    have h3 : (!₂[0, portPlace l] - !₂[t, s] : EuclideanSpace ℝ (Fin 2)) =
        !₂[-t, portPlace l - s] := by
      ext i
      fin_cases i <;> simp
    rw [h2, h3] at h1
    exact congrArg Θ h1
  · intro f k hbe s hs
    exact hcomp (modelChart_smooth_of_mem (I := 𝓡 2) (D := D) hε hε' f (hwin k s hs)
      fun hb' => absurd ((hb f k).2 hb') hbe)
  · intro f k _ x hx0 hx1
    refine hcomp (modelChart_smooth_of_mem (I := 𝓡∂ 2) (D := D) hε hε' f (k := k)
      (fun i => ?_) fun _ y => y.2)
    fin_cases i
    · simp [hx0]
    · simpa using abs_lt.2 hx1

/-- **The faces of a smooth ideal triangulation have half-plane charts** which fit together near
one point of every edge. -/
theorem exists_isFaceCharts (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ κ : F → EuclideanSpace ℝ (Fin 2) → S, IsFaceCharts o lam κ := by
  have hs : Fact (SideLeTwo lam.side) := ⟨lam.side_le_two⟩
  obtain ⟨Θ, hΘo, hΘ⟩ := h.exists_diffeomorph_idealRealization_faceMap
  choose η hη hηfix using hΘ
  obtain ⟨ε, D, hε, hε', hDo, hDs, hD⟩ := exists_faceModel
  exact ⟨_, isFaceCharts_modelChart Θ.contMDiff hΘo hη hηfix hε hε' hDo hDs hD⟩

end FurtherTheorems.SLnInjective
