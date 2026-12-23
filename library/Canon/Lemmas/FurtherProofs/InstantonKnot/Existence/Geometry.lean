/-
Charts, metric and unit field of the auxiliary data of instanton homology.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.UnitField
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FrameChart
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CoordinateMatrix
import Mathlib.Algebra.Order.Star.Real

/-!
# The geometry of a closed three-manifold

Let a closed three-manifold have an oriented frame.  The charts in which the coordinate fields are
near those of the frame are an atlas without singular points.  The frame gives a metric on it: the
auxiliary data of instanton homology apart from the perturbation.  It also gives a field of length
one for each metric.

## Main results

* `FurtherProofs.InstantonKnot.nonempty_unitField`: each metric has a unit field.
* `FurtherProofs.InstantonKnot.exists_geometry`: charts and a metric exist.
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Metric InstantonWeb InstantonFloer.Admissible
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-! ### The charts of a frame -/

section Frame

private theorem eq_one_of_mem_signGroup {s : Fin 3 → ℤˣ} (h : s ∈ signGroup ∅) : s = 1 :=
  funext fun k => h.1 k (Finset.notMem_empty k)

private theorem signAct_one (x : Coord 3) : signAct 1 x = x := by
  ext k
  simp [signAct]

variable {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (Coord 3) ∞ e univ)

/-- The components of a tangent vector in a chart and in the frame. -/
private theorem frameCoeff_mulVec (p : Coord 3 → M) (x v : Coord 3) :
    frameCoeff he p x *ᵥ ⇑v = fun i => he.coeff i (p x) (mfderiv (𝓡 3) (𝓡 3) p x v) := by
  funext i
  let L : Coord 3 →ₗ[ℝ] ℝ := (he.coeff i (p x) : Coord 3 →ₗ[ℝ] ℝ) ∘ₗ
    (mfderiv (𝓡 3) (𝓡 3) p x : Coord 3 →L[ℝ] Coord 3).toLinearMap
  have h1 : L v = ∑ b, L (EuclideanSpace.single b 1) * v b := by
    conv_lhs => rw [show v = ∑ b, v b • EuclideanSpace.single b (1 : ℝ) by
      ext k
      simp [Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  exact h1.symm

variable {he} in
/-- The charts have the orientation of the frame. -/
private theorem det_frameCoeff_pos {p : Coord 3 → M} {r : M → Coord 3} {R θ : ℝ}
    (h : IsFrameChart he p r R θ) {x : Coord 3} (hx : x ∈ ball 0 R) :
    0 < (frameCoeff he p x).det := by
  linarith [(abs_le.1 (h.abs_det_sub_le x hx)).1]

/-- The bifold without singular points whose charts are nearly those of a frame. -/
private def frameAtlas : BifoldAtlas 3 (𝓡 3) M (∅ : Set M) where
  Index := {c : (Coord 3 → M) × (M → Coord 3) × ℝ // IsFrameChart he c.1 c.2.1 c.2.2 1}
  axes _ := ∅
  card_axes _ := by simp
  domain c := ball 0 c.1.2.2
  isOpen_domain _ := isOpen_ball
  stable_domain c s hs x hx := by rwa [eq_one_of_mem_signGroup hs, signAct_one]
  chart c := c.1.1
  continuousOn_chart c := c.2.contMDiffOn.continuousOn
  isOpen_image c U hU hUc := by
    have h1 := c.2.contMDiffOn_inv.continuousOn.isOpen_inter_preimage c.2.isOpen_image hU
    convert h1 using 1
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ (hUc hx), by rwa [mem_preimage, c.2.left_inv x (hUc hx)]⟩
    · rintro ⟨⟨x, hx, rfl⟩, h2⟩
      rw [mem_preimage, c.2.left_inv x hx] at h2
      exact ⟨x, h2, rfl⟩
  chart_eq_iff c x hx y hy := by
    constructor
    · intro h
      refine ⟨1, ⟨fun _ _ => rfl, by simp⟩, ?_⟩
      rw [signAct_one, ← c.2.left_inv x hx, ← c.2.left_inv y hy, h]
    · rintro ⟨s, hs, rfl⟩
      rw [eq_one_of_mem_signGroup hs, signAct_one]
  chart_mem_iff c x _ := by
    simp only [mem_empty_iff_false, false_iff, not_not]
    exact fun s hs _ => eq_one_of_mem_signGroup hs
  exists_chart p := by
    obtain ⟨f, r, R, h, hp, -⟩ := exists_isFrameChart he p Filter.univ_mem one_pos
    exact ⟨⟨(f, r, R), h⟩, 0, mem_ball_self h.pos, hp⟩
  contMDiffAt_chart c x hx _ := c.2.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hx)
  bijective_mfderiv c x hx _ := by
    let L : Coord 3 →ₗ[ℝ] Coord 3 := (mfderiv (𝓡 3) (𝓡 3) c.1.1 x).toLinearMap
    have h1 : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
      have h2 : frameCoeff he c.1.1 x *ᵥ ⇑v = 0 := by
        rw [frameCoeff_mulVec]
        exact funext fun i => (congrArg (he.coeff i (c.1.1 x)) hv).trans (map_zero _)
      exact WithLp.ofLp_injective 2
        (Matrix.eq_zero_of_mulVec_eq_zero (det_frameCoeff_pos c.2 hx).ne' h2)
    exact ⟨h1, (LinearMap.injective_iff_surjective (f := L)).1 h1⟩
  exists_lift c d x hx y hy h := by
    refine ⟨ball 0 c.1.2.2 ∩ c.1.1 ⁻¹' (d.1.1 '' ball 0 d.1.2.2), d.1.2.1 ∘ c.1.1,
      c.2.contMDiffOn.continuousOn.isOpen_inter_preimage isOpen_ball d.2.isOpen_image,
      ⟨hx, y, hy, h.symm⟩, inter_subset_left, ?_, ?_, ?_, ?_⟩
    · rw [Function.comp_apply, h, d.2.left_inv y hy]
    · rintro z ⟨-, w, hw, hz⟩
      rwa [Function.comp_apply, ← hz, d.2.left_inv w hw]
    · exact (d.2.contMDiffOn_inv.comp (c.2.contMDiffOn.mono inter_subset_left)
        fun z hz => hz.2).contDiffOn
    · rintro z ⟨-, w, hw, hz⟩
      rw [Function.comp_apply, ← hz, d.2.left_inv w hw]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The charts without singular points are free. -/
private theorem isFree (A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)) {c : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain c) : IsFree (A.axes c) x :=
  not_not.1 fun h => (A.chart_mem_iff c x hx).2 h

variable {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}

/-- The coordinate fields of a chart are a frame. -/
private theorem det_frameCoeff_ne_zero {c : A.Index} {x : Coord 3} (hx : x ∈ A.domain c) :
    (frameCoeff he (A.chart c) x).det ≠ 0 := fun h => by
  obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h2 := frameCoeff_mulVec he (A.chart c) x (WithLp.toLp 2 v)
  have h3 : mfderiv (𝓡 3) (𝓡 3) (A.chart c) x (WithLp.toLp 2 v) = 0 :=
    he.eq_of_coeff_eq
      (t := fun _ => (mfderiv (𝓡 3) (𝓡 3) (A.chart c) x (WithLp.toLp 2 v) : Coord 3))
      (t' := fun _ => (0 : Coord 3)) (mem_univ (A.chart c x)) fun i =>
        (congrFun (h2.symm.trans h1) i).trans (map_zero _).symm
  exact hv (congrArg WithLp.ofLp ((A.bijective_mfderiv c x hx (isFree A hx)).1
    (h3.trans (map_zero _).symm)))

variable {he} in
/-- The chain rule for changes of charts. -/
private theorem frameCoeff_mul_jacobian {c d : A.Index} {U : Set (Coord 3)}
    {ψ : Coord 3 → Coord 3} (h : A.IsLift c d U ψ) {x : Coord 3} (hx : x ∈ U) :
    frameCoeff he (A.chart d) (ψ x) * jacobian ψ x = frameCoeff he (A.chart c) x := by
  obtain ⟨hU, hUc, hm, hψ, ho⟩ := h
  have h1 : A.chart c =ᶠ[𝓝 x] A.chart d ∘ ψ := by
    filter_upwards [hU.mem_nhds hx] with z hz using (ho z hz).symm
  have h2 := h1.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3) |>.trans (mfderiv_comp x
    ((A.contMDiffAt_chart d _ (hm hx) (isFree A (hm hx))).mdifferentiableAt (by simp))
    ((hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).mdifferentiableAt)
  have h3 (v : Coord 3) : frameCoeff he (A.chart d) (ψ x) *ᵥ (jacobian ψ x *ᵥ ⇑v) =
      frameCoeff he (A.chart c) x *ᵥ ⇑v := by
    rw [GaugeAnalysis.BifoldCone.jacobian_mulVec, frameCoeff_mulVec, frameCoeff_mulVec]
    have h4 : (mfderiv (𝓡 3) (𝓡 3) (A.chart c) x v : Coord 3) =
        mfderiv (𝓡 3) (𝓡 3) (A.chart d) (ψ x) (fderiv ℝ ψ x v) := by
      rw [← mfderiv_eq_fderiv]
      exact congrArg (fun L : Coord 3 →L[ℝ] Coord 3 => L v) h2
    exact funext fun i => (congrArg (fun q => (he.coeff i q : Coord 3 →ₗ[ℝ] ℝ) _) (ho x hx)).trans
      (congrArg (he.coeff i (A.chart c x)) h4.symm)
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  exact h3 (WithLp.toLp 2 v)

/-- The components of the coordinate fields in the frame are smooth. -/
private theorem contDiffOn_frameCoeff (c : A.Index) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => frameCoeff he (A.chart c) x i j) (A.domain c) := by
  have h1 := (contDiffOn_formPullback (he := he) (A.isOpen_domain c)
    (fun x hx => (A.contMDiffAt_chart c x hx (isFree A hx)).contMDiffWithinAt)
    (A := fun k _ => if k = i then (1 : ℍ[ℝ]) else 0) fun k => contMDiff_const).clm_apply
      (contDiffOn_const (c := EuclideanSpace.single j 1))
  refine (realPart.contDiff.comp_contDiffOn h1).congr fun y _ => ?_
  rw [Function.comp_apply, formPullback_apply, realPart_apply]
  simp [frameCoeff]

/-- The metric for which the frame is orthonormal. -/
private def frameMetric : BifoldMetric (frameAtlas he) where
  gram c x :=
    (frameCoeff he ((frameAtlas he).chart c) x)ᵀ * frameCoeff he ((frameAtlas he).chart c) x
  contDiffOn_gram c μ ν := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun k _ =>
      (contDiffOn_frameCoeff he (A := frameAtlas he) c k μ).mul
        (contDiffOn_frameCoeff he (A := frameAtlas he) c k ν)
  posDef_gram c x hx := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact .conjTranspose_mul_self _ (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (det_frameCoeff_pos c.2 hx).ne'.isUnit))
  gram_lift c d U ψ h x hx := by
    rw [← frameCoeff_mul_jacobian h hx, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

private theorem isOriented_frameAtlas : (frameAtlas he).IsOriented := fun c d U ψ h x hx => by
  have h1 : 0 < (frameCoeff he ((frameAtlas he).chart c) x).det :=
    det_frameCoeff_pos c.2 (h.2.1 hx)
  rw [← frameCoeff_mul_jacobian h hx, Matrix.det_mul] at h1
  exact pos_of_mul_pos_right h1 (det_frameCoeff_pos d.2 (h.2.2.1 hx)).le

include he in
/-- Each metric has a field of length one, since the first field of the frame has no zeros. -/
private theorem nonempty_unitField_of_isLocalFrameOn (g : BifoldMetric A) :
    Nonempty (UnitField g) := by
  let ξ (c : A.Index) (x : Coord 3) : Coord 3 :=
    WithLp.toLp 2 ((frameCoeff he (A.chart c) x)⁻¹ *ᵥ Pi.single 0 1)
  have h0 (c : A.Index) {x : Coord 3} (hx : x ∈ A.domain c) :
      frameCoeff he (A.chart c) x *ᵥ ⇑(ξ c x) = Pi.single 0 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (det_frameCoeff_ne_zero he hx).isUnit,
      Matrix.one_mulVec]
  refine (GaugeAnalysis.TwistedLinkAtlas.nonempty_orbifoldField_of_ne_zero ξ (fun c => ?_)
    (fun c x hx h => ?_) (fun c d U ψ h x hx => ?_) g).map fun ξ =>
      ⟨ξ.toFun, ξ.contDiffOn_toFun, ξ.unit, ξ.fderiv_lift⟩
  · refine contDiffOn_euclidean.2 fun i => ?_
    simp only [ξ, Matrix.mulVec_single_one, Matrix.col_apply]
    exact contDiffOn_matrix_inv_apply (contDiffOn_frameCoeff he c)
      (fun x hx => det_frameCoeff_ne_zero he hx) i 0
  · have h1 := h0 c hx
    rw [h] at h1
    simpa using congrFun h1 0
  · have hd := h.2.2.1 hx
    refine WithLp.ofLp_injective 2 (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (det_frameCoeff_ne_zero he hd).isUnit) ?_)
    show _ *ᵥ ⇑(fderiv ℝ ψ x (ξ c x)) = _ *ᵥ ⇑(ξ d (ψ x))
    rw [h0 d hd, ← GaugeAnalysis.BifoldCone.jacobian_mulVec, Matrix.mulVec_mulVec,
      frameCoeff_mul_jacobian h hx, h0 c (h.2.1 hx)]

end Frame

/-! ### Oriented manifolds -/

/-- The charts are positive if the frame is so. -/
private theorem isPositiveAtlas_frameAtlas {o : Manifold.Orientation (𝓡 3) M}
    (e : InstantonFloer.Closed.OrientedFrame o) : IsPositiveAtlas o (frameAtlas e.isFrame) := by
  rintro ⟨⟨p, r, R⟩, h⟩
  refine ⟨convex_ball (0 : Coord 3) R, fun x hx => ?_⟩
  let σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  let B := (e.isFrame.toBasisAt (mem_univ (p x))).reindex σ.symm
  let v (k : Fin (Module.finrank ℝ (Coord 3))) : TangentSpace (𝓡 3) (p x) :=
    mfderiv (𝓡 3) (𝓡 3) p x (EuclideanSpace.single (σ k) 1)
  have h1 : 0 < B.det v := by
    refine (det_frameCoeff_pos h hx).trans_eq ?_
    rw [Module.Basis.det_apply, ← Matrix.det_submatrix_equiv_self σ]
    congr 1
    ext i k
    refine (e.isFrame.coeff_apply_of_mem (mem_univ (p x)) (fun _ => (v k : Coord 3)) (σ i)).trans ?_
    rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm]
  obtain ⟨h2, h3⟩ := B.is_basis_iff_det.2 h1.ne'.isUnit
  have h4 : ⇑(Module.Basis.mk h2 h3.ge) = v := Module.Basis.coe_mk _ _
  exact if_pos ⟨.mk h2 h3.ge, h4, ((Module.Basis.orientation_eq_iff_det_pos B _).2
    (h1.trans_eq (congrArg B.det h4).symm)).symm.trans (e.positive _)⟩

variable {o : Manifold.Orientation (𝓡 3) M} (e : InstantonFloer.Closed.OrientedFrame o)
include e

/-- **Unit fields.**  On a three-manifold with an oriented frame each metric has a vector
field of length one. -/
theorem nonempty_unitField {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} (g : BifoldMetric A) :
    Nonempty (UnitField g) :=
  nonempty_unitField_of_isLocalFrameOn e.isFrame g

/-- **The geometric part of the auxiliary data.**  A three-manifold with an oriented frame has
positive charts on convex sets that preserve orientation among themselves, and a metric on
them. -/
theorem exists_geometry : ∃ (A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)) (_ : BifoldMetric A),
    IsPositiveAtlas o A ∧ A.IsOriented :=
  ⟨_, frameMetric e.isFrame, isPositiveAtlas_frameAtlas e, isOriented_frameAtlas _⟩

end FurtherProofs.InstantonKnot
