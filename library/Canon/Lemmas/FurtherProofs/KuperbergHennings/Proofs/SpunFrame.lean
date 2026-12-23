/-
The quaternion frame of a spun planar domain.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunOrientation

/-!
# The quaternion frame of a spun planar domain

The spun domain `f p + ‖v‖² = 0` of a planar domain `f ≤ 0` lies in the space `ℝ² × ℝ²` of
quaternions, with the normal field `ν = (∇ f / 2, v)`.  Three unit quaternions orthogonal to `1`
give three vector fields on it, orthogonal to each other and of the length of `ν`.

## Main definitions

* `FurtherProofs.KuperbergHennings.spunVec f q a`: the combination of the three vectors at the
  point `q` with the coefficients `a`.
* `FurtherProofs.KuperbergHennings.spunFrame h`: the frame field.
* `FurtherProofs.KuperbergHennings.height h`: the last coordinate, as a function on the spun
  domain.

## Main results

* `FurtherProofs.KuperbergHennings.isFraming_spunFrame`: the frame field is a framing.
* `FurtherProofs.KuperbergHennings.frameGradient_spunFrame`: the derivatives of the last
  coordinate along it.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter Manifold Manifold.SpunDomain

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- Half of the partial derivative of a function on the plane. -/
def halfGrad (f : Plane → ℝ) (p : Plane) (i : Fin 2) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single i 1) / 2

/-- The scalar product of `ℝ² × ℝ²`. -/
def dot (a b : Ambient) : ℝ :=
  a.1 0 * b.1 0 + a.1 1 * b.1 1 + a.2 0 * b.2 0 + a.2 1 * b.2 1

/-- The combination, with the coefficients `a`, of the three vectors `(-v, ∇ f / 2)`,
`(J v, J ∇ f / 2)` and `(J ∇ f / 2, -J v)`, with `J (x, y) = (y, -x)`, at the point `(p, v)`. -/
def spunVec (f : Plane → ℝ) (q : Ambient) (a : Space) : Ambient :=
  (!₂[-q.2 0 * a 0 + q.2 1 * a 1 + halfGrad f q.1 1 * a 2,
      -q.2 1 * a 0 - q.2 0 * a 1 - halfGrad f q.1 0 * a 2],
    !₂[halfGrad f q.1 0 * a 0 + halfGrad f q.1 1 * a 1 - q.2 1 * a 2,
      halfGrad f q.1 1 * a 0 - halfGrad f q.1 0 * a 1 + q.2 0 * a 2])

/-- The square of the length of the normal `(∇ f / 2, v)` at the point `(p, v)`. -/
def spunNormSq (f : Plane → ℝ) (q : Ambient) : ℝ :=
  halfGrad f q.1 0 ^ 2 + halfGrad f q.1 1 ^ 2 + q.2 0 ^ 2 + q.2 1 ^ 2

variable {f : Plane → ℝ}

/-- The scalar products of the vectors of the frame. -/
theorem dot_spunVec_spunVec (q : Ambient) (a b : Space) :
    dot (spunVec f q a) (spunVec f q b) = spunNormSq f q * inner ℝ a b := by
  simp [dot, spunVec, spunNormSq, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The value of the differential of a function on the plane. -/
theorem fderiv_apply_plane (p w : Plane) :
    fderiv ℝ f p w = 2 * (halfGrad f p 0 * w 0 + halfGrad f p 1 * w 1) := by
  have hw : w = w 0 • EuclideanSpace.single 0 (1 : ℝ) + w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hw, map_add, map_smul, map_smul]
  simp only [halfGrad, smul_eq_mul]
  ring

variable (h : IsDefining f)

include h in
/-- The differential of the spinning function is the scalar product with twice the normal. -/
theorem fderiv_spinFun_eq (q w : Ambient) : fderiv ℝ (spinFun f) q w =
    2 * (halfGrad f q.1 0 * w.1 0 + halfGrad f q.1 1 * w.1 1 + q.2 0 * w.2 0 + q.2 1 * w.2 1) := by
  rw [h.fderiv_spinFun_apply, fderiv_apply_plane, PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

include h in
/-- The vectors of the frame are tangent to the level sets of the spinning function. -/
theorem fderiv_spinFun_spunVec (q : Ambient) (a : Space) :
    fderiv ℝ (spinFun f) q (spunVec f q a) = 0 := by
  rw [fderiv_spinFun_eq h]
  simp [spunVec]
  ring

/-- The normal does not vanish. -/
theorem spunNormSq_pos (x : h.Carrier) : 0 < spunNormSq f (h.val x) := by
  refine lt_of_le_of_ne (by unfold spunNormSq; positivity) fun h0 => ?_
  have hz : ∀ {a b c d : ℝ}, 0 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
    fun {a b c d} e => ⟨by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d],
      by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d],
      by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d],
      by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]⟩
  obtain ⟨h1, h2, h3, h4⟩ := hz h0
  have hp : f (h.val x).1 = 0 := by
    have := h.spinFun_val x
    rw [spinFun, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
    simpa [h3, h4] using this
  refine h.fderiv_ne_zero _ hp (ContinuousLinearMap.ext fun w => ?_)
  rw [fderiv_apply_plane, h1, h2]
  simp

/-- The differential of the inclusion of the spun domain, as a linear map to the ambient space. -/
def valDeriv (x : h.Carrier) : TangentSpace (𝓡 3) x →ₗ[ℝ] Ambient :=
  (show TangentSpace (𝓡 3) x →L[ℝ] Ambient from
    mfderiv (𝓡 3) 𝓘(ℝ, Ambient) h.val x).toLinearMap

/-- The differential of the inclusion is injective. -/
theorem injective_valDeriv (x : h.Carrier) : Function.Injective (valDeriv h x) :=
  h.injective_mfderiv_val x

/-- The tangent space of the spun domain is the kernel of the differential of the spinning
function. -/
theorem mem_range_valDeriv_iff (x : h.Carrier) {w : Ambient} :
    w ∈ LinearMap.range (valDeriv h x) ↔ fderiv ℝ (spinFun f) (h.val x) w = 0 := by
  set D := fderiv ℝ (spinFun f) (h.val x) with hD
  have hle : LinearMap.range (valDeriv h x) ≤ LinearMap.ker D.toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact h.fderiv_spinFun_mfderiv_val x v
  have hne : D.toLinearMap ≠ 0 := fun h0 => by
    have := h.fderiv_spinFun_normal_pos x
    rw [← hD] at this
    exact this.ne' (LinearMap.congr_fun h0 _)
  have heq : LinearMap.range (valDeriv h x) = LinearMap.ker D.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h1 := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, Module.finrank_self,
      IsDefining.finrank_ambient] at h1
    have h2 : finrank ℝ (LinearMap.range (valDeriv h x)) = finrank ℝ Space :=
      LinearMap.finrank_range_of_inj (injective_valDeriv h x)
    rw [h2, finrank_euclideanSpace_fin]
    omega
  rw [heq]
  exact Iff.rfl

/-- The vectors of the frame depend linearly on the coefficients. -/
def spunVecₗ (f : Plane → ℝ) (q : Ambient) : Space →ₗ[ℝ] Ambient where
  toFun := spunVec f q
  map_add' a b := by
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;>
      simp [spunVec] <;> ring
  map_smul' r a := by
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;>
      simp [spunVec] <;> ring

/-- The tangent vector of the spun domain whose image is the given combination of the three
vectors. -/
def spunFrameMap (x : h.Carrier) : Space →ₗ[ℝ] TangentSpace (𝓡 3) x :=
  (LinearEquiv.ofInjective _ (injective_valDeriv h x)).symm.toLinearMap ∘ₗ
    (spunVecₗ f (h.val x)).codRestrict _
      fun a => (mem_range_valDeriv_iff h x).2 (fderiv_spinFun_spunVec h _ a)

/-- The image of the tangent vector in the ambient space. -/
theorem valDeriv_spunFrameMap (x : h.Carrier) (a : Space) :
    valDeriv h x (spunFrameMap h x a) = spunVec f (h.val x) a :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective _ (injective_valDeriv h x)).apply_symm_apply
      ((spunVecₗ f (h.val x)).codRestrict _
        (fun a => (mem_range_valDeriv_iff h x).2 (fderiv_spinFun_spunVec h _ a)) a))

/-- The vectors of the frame are linearly independent. -/
theorem injective_spunFrameMap (x : h.Carrier) : Function.Injective (spunFrameMap h x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h1 : spunVec f (h.val x) a = 0 :=
    (valDeriv_spunFrameMap h x a).symm.trans (by rw [ha]; exact map_zero _)
  have h2 := dot_spunVec_spunVec (f := f) (h.val x) a a
  rw [h1, real_inner_self_eq_norm_sq, show dot 0 0 = 0 by simp [dot]] at h2
  simpa using (mul_eq_zero.1 h2.symm).resolve_left (spunNormSq_pos h x).ne'

/-- The frame of the three vector fields. -/
def spunFrame (x : h.Carrier) : Space ≃ₗ[ℝ] TangentSpace (𝓡 3) x :=
  LinearEquiv.ofInjectiveEndo (spunFrameMap h x) (injective_spunFrameMap h x)

/-- The image of the vectors of the frame in the ambient space. -/
theorem valDeriv_spunFrame (x : h.Carrier) (a : Space) :
    valDeriv h x (spunFrame h x a) = spunVec f (h.val x) a :=
  valDeriv_spunFrameMap h x a

/-- The coordinates of a tangent vector in the frame are given by scalar products. -/
theorem spunFrame_symm_apply (x : h.Carrier) (w : TangentSpace (𝓡 3) x) (i : Fin 3) :
    (spunFrame h x).symm w i =
      dot (valDeriv h x w) (spunVec f (h.val x) (EuclideanSpace.single i 1)) /
        spunNormSq f (h.val x) := by
  have hw : w = spunFrame h x ((spunFrame h x).symm w) :=
    ((spunFrame h x).apply_symm_apply w).symm
  conv_rhs => rw [hw]
  rw [valDeriv_spunFrame, dot_spunVec_spunVec, mul_div_cancel_left₀ _ (spunNormSq_pos h x).ne']
  simp [EuclideanSpace.inner_single_right]

/-- A family of tangent vectors of the spun domain is continuous if its image in the ambient space
is. -/
theorem continuous_tangent_of_val {X : Type*} [TopologicalSpace X] {c : X → h.Carrier}
    (hc : Continuous c) {w : (t : X) → TangentSpace (𝓡 3) (c t)}
    (hw : Continuous fun t => valDeriv h (c t) (w t)) :
    Continuous fun t => (⟨c t, w t⟩ : TangentBundle (𝓡 3) h.Carrier) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hc.continuousAt, ?_⟩
  set x₀ := c t₀ with hx₀
  set e := trivializationAt Space (TangentSpace (𝓡 3)) x₀ with he
  set d := Classical.choice
    (h.isRegularLevelSet.nonempty_sliceData (n := 3) IsDefining.finrank_ambient x₀) with hd
  have hchart : ⇑(extChartAt (𝓡 3) x₀) = d.proj ∘ h.val := rfl
  have hev : ∀ᶠ t in 𝓝 t₀, c t ∈ (chartAt Space x₀).source :=
    hc.continuousAt.eventually
      ((chartAt Space x₀).open_source.mem_nhds (mem_chart_source _ x₀))
  refine ((d.proj.continuous.comp hw).continuousAt (x := t₀)).congr ?_
  filter_upwards [hev] with t ht
  have h1 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 3) ht
  have hb : c t ∈ e.baseSet := ht
  have h2 : (e (⟨c t, w t⟩ : TangentBundle (𝓡 3) h.Carrier)).2 =
      e.continuousLinearMapAt ℝ (c t) (w t) := by
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hb]
  rw [h2, h1, hchart, mfderiv_comp (c t) d.proj.hasMFDerivAt.mdifferentiableAt
    ((h.contMDiff_val (c t)).mdifferentiableAt (by simp)), d.proj.hasMFDerivAt.mfderiv]
  rfl

/-! ### Orientation -/

/-- The coordinates of the normal. -/
theorem normal_eq (x : h.Carrier) : h.normal x =
    (!₂[2 * halfGrad f (h.val x).1 0, 2 * halfGrad f (h.val x).1 1], (h.val x).2) := by
  refine Prod.ext (PiLp.ext fun i => ?_) rfl
  have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
    (y := fderiv ℝ f (h.val x).1) (x := EuclideanSpace.single i 1)
  rw [EuclideanSpace.inner_single_right] at h1
  fin_cases i <;> simp [halfGrad, IsDefining.normal] at h1 ⊢ <;> linarith

include h in
/-- The partial derivatives are continuous. -/
theorem continuous_halfGrad (i : Fin 2) : Continuous fun p => halfGrad f p i :=
  ((h.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).div_const _

/-- **The frame is a framing** of the spun domain. -/
theorem isFraming_spunFrame : IsFraming h.orientation (spunFrame h) := by
  constructor
  · refine continuous_tangent_of_val h continuous_fst ?_
    simp only [valDeriv_spunFrame]
    have h1 : Continuous fun q : h.Carrier × Space => h.val q.1 :=
      h.isEmbedding_val.continuous.comp continuous_fst
    have h2 : ∀ i, Continuous fun q : h.Carrier × Space => halfGrad f (h.val q.1).1 i := fun i =>
      (continuous_halfGrad h i).comp h1.fst
    have h3 : ∀ i, Continuous fun q : h.Carrier × Space => (h.val q.1).2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h1.snd
    have h4 : ∀ i, Continuous fun q : h.Carrier × Space => q.2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
    have h5 := h2 0
    have h6 := h2 1
    have h7 := h3 0
    have h8 := h3 1
    have h9 := h4 0
    have h10 := h4 1
    have h11 := h4 2
    unfold spunVec
    fun_prop
  · intro x
    refine map_euclidean_eq_orientation h x (spunFrame h x) (w := ![h.normal x,
      spunVec f (h.val x) (EuclideanSpace.single 0 1),
      spunVec f (h.val x) (EuclideanSpace.single 1 1),
      spunVec f (h.val x) (EuclideanSpace.single 2 1)]) rfl
      (fun i => by fin_cases i <;> exact (valDeriv_spunFrame h x _).symm) ?_
    have h1 := spunNormSq_pos h x
    rw [spunNormSq] at h1
    set A := halfGrad f (h.val x).1 0
    set B := halfGrad f (h.val x).1 1
    set u := (h.val x).2 0
    set v := (h.val x).2 1
    refine lt_of_lt_of_eq (b := (A ^ 2 + B ^ 2 + u ^ 2 + v ^ 2) *
      (A ^ 2 + B ^ 2 + (A ^ 2 + B ^ 2 + u ^ 2 + v ^ 2))) (by positivity) ?_
    simp [normal_eq, spunVec, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring

/-- The function of the last coordinate on the spun domain. -/
def height (x : h.Carrier) : ℝ :=
  (h.val x).2 1

/-- The differential of a linear function on the spun domain. -/
theorem mfderiv_clm_comp_val (L : Ambient →L[ℝ] ℝ) (x : h.Carrier) (w : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => L (h.val y)) x w = L (valDeriv h x w) := by
  have h1 := mfderiv_comp x (L.mdifferentiableAt (x := h.val x))
    ((h.contMDiff_val x).mdifferentiableAt (by simp))
  rw [L.mfderiv_eq] at h1
  exact congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] ℝ => T w) h1

/-- The derivatives of the last coordinate along the vectors of the frame. -/
theorem frameGradient_spunFrame (x : h.Carrier) :
    Kuperberg.frameGradient (spunFrame h) (height h) x =
      ![halfGrad f (h.val x).1 1, -halfGrad f (h.val x).1 0, (h.val x).2 0] := by
  funext i
  have h1 := mfderiv_clm_comp_val h ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ Plane Plane)) x (spunFrame h x (EuclideanSpace.single i 1))
  refine h1.trans ?_
  rw [valDeriv_spunFrame]
  fin_cases i <;> simp [spunVec] <;> rfl

/-- The derivatives of the last coordinate along the vectors of the frame are continuous. -/
theorem continuous_frameGradient_spunFrame (i : Fin 3) :
    Continuous fun x => Kuperberg.frameGradient (spunFrame h) (height h) x i := by
  have h1 := h.isEmbedding_val.continuous
  simp only [frameGradient_spunFrame]
  fin_cases i
  · exact (continuous_halfGrad h 1).comp h1.fst
  · exact ((continuous_halfGrad h 0).comp h1.fst).neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h1.snd

end FurtherProofs.KuperbergHennings

end
