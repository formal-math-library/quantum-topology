/-
Frames of a bundle along a map from a vector space, and connections in these frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTurn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Value
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.UnitPair
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Bianchi
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame.Core

/-!
# Frames along maps

In a frame of a bundle of quaternion algebras along a map from a vector space a connection on the
bundle is a one-form on the vector space with values in the imaginary quaternions.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.covAlong`: covariant derivatives along a map.
* `FurtherProofs.InstantonKnot.QuaternionBundle.curvatureAlong`: the curvature along a map.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFormAt`: a connection in a frame, at a point.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFrameAlong`: smooth frames along a map.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFormAt.conj`: changes of the frame.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFrameAlong.exists_form`: the connection in a
  smooth frame.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP.Local (formCurvature gaugeForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Frames which differ by a conjugation. -/
theorem symm_eq_of_conj {U U' : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {g : ℍ[ℝ]} (hg : g ≠ 0)
    (h : ∀ p, U' p = U (g * p * g⁻¹)) (q : ℍ[ℝ]) : U'.symm q = g⁻¹ * U.symm q * g := by
  obtain ⟨p, rfl⟩ := U'.surjective q
  rw [h, LinearIsometryEquiv.symm_apply_apply, ← h, LinearIsometryEquiv.symm_apply_apply,
    mul_assoc g, inv_mul_cancel_left₀ hg, inv_mul_cancel_right₀ hg]

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {k : T.Index}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : P → M} {z : P}
  {V V' : P → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {L L' : P →L[ℝ] ℍ[ℝ]}

/-- The covariant derivative of the section `f` along the map `φ`. -/
def covAlong (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (f : M → ℍ[ℝ])
    (φ : P → M) (z v : P) : ℍ[ℝ] :=
  T.value (F.covForm A f (φ z)) (φ z) (mfderiv 𝓘(ℝ, P) I φ z v)

theorem covAlong_comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] {g : P' → P}
    {f : M → ℍ[ℝ]} {x : P'} (hφ : MDifferentiableAt 𝓘(ℝ, P) I φ (g x))
    (hg : DifferentiableAt ℝ g x) (v : P') :
    F.covAlong A f (φ ∘ g) x v = F.covAlong A f φ (g x) (fderiv ℝ g x v) := by
  rw [covAlong, covAlong, mfderiv_comp x hφ hg.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- Covariant derivatives along periodic maps. -/
theorem covAlong_add {f : M → ℍ[ℝ]} {e : P} (he : ∀ z, φ (z + e) = φ z)
    (hφ : MDifferentiable 𝓘(ℝ, P) I φ) (z v : P) :
    F.covAlong A f φ (z + e) v = F.covAlong A f φ z v := by
  have h := F.covAlong_comp (A := A) (f := f) (g := fun y => y + e) (hφ (z + e))
    (differentiableAt_id.add_const e) v
  rw [show φ ∘ (fun y => y + e) = φ from funext he, fderiv_add_const] at h
  simpa using h.symm

/-- The linear map `L` is the connection `A` at the point `z` in the frame `V` along the map `φ`. -/
structure IsFormAt (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (φ : P → M)
    (V : P → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (z : P) (L : P →L[ℝ] ℍ[ℝ]) : Prop where
  re_eq_zero (w : P) : (L w).re = 0
  exists_hasFDerivAt {f : M → ℍ[ℝ]} : F.IsDiffAt f (φ z) → ∃ D : P →L[ℝ] ℍ[ℝ],
    HasFDerivAt (fun y => (V y).symm (f (φ y))) D z ∧
      ∀ w, D w + ⁅L w, (V z).symm (f (φ z))⁆ = (V z).symm (F.covAlong A f φ z w)

namespace IsFormAt

/-- **Changes of the frame.** -/
theorem conj (h : F.IsFormAt A φ V z L) {g : P → ℍ[ℝ]} (hg : DifferentiableAt ℝ g z)
    (hV : ∀ᶠ y in 𝓝 z, ‖g y‖ = 1 ∧ ∀ p, V' y p = V y (g y * p * (g y)⁻¹)) :
    F.IsFormAt A φ V' z (gaugeForm g (fun _ => L) z) := by
  have h0 {y : P} (h : ‖g y‖ = 1) : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [h])
  have h1 {y : P} (hy : ‖g y‖ = 1 ∧ ∀ p, V' y p = V y (g y * p * (g y)⁻¹)) (q : ℍ[ℝ]) :=
    symm_eq_of_conj (h0 hy.1) hy.2 q
  have hz := hV.self_of_nhds
  have hz0 := h0 hz.1
  refine ⟨fun w => ?_, fun {f} hf => ?_⟩
  · have h2 := DFunLike.congr_fun (hg.hasFDerivAt.norm_sq.unique ((hasFDerivAt_const (1 : ℝ)
      z).congr_of_eventuallyEq (hV.mono fun x hx => by simp [hx.1]))) w
    have h3 : ((g z)⁻¹ * fderiv ℝ g z w).re = 0 := by
      simp only [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hz.1]
      simp [Quaternion.inner_def, Quaternion.re_mul] at h2 ⊢
      linarith
    rw [PropertyP.Local.gaugeForm_apply, Quaternion.re_add, h3, PropertyP.re_mul_comm,
      mul_inv_cancel_left₀ hz0, h.re_eq_zero, add_zero]
  obtain ⟨D, hD, hDw⟩ := h.exists_hasFDerivAt hf
  have h2 : (fun x => (V' x).symm (f (φ x))) =ᶠ[𝓝 z]
      fun x => (g x)⁻¹ * (V x).symm (f (φ x)) * g x := by
    filter_upwards [hV] with x hx using h1 hx _
  have h3 : DifferentiableAt ℝ (fun x => (V' x).symm (f (φ x))) z :=
    (((hg.inv hz0).mul hD.differentiableAt).mul hg).congr_of_eventuallyEq h2
  refine ⟨_, h3.hasFDerivAt, fun w => ?_⟩
  have h4 : (fun x => g x * (V' x).symm (f (φ x))) =ᶠ[𝓝 z] fun x => (V x).symm (f (φ x)) * g x := by
    filter_upwards [hV] with x hx
    rw [h1 hx, ← mul_assoc, mul_inv_cancel_left₀ (h0 hx.1)]
  have h5 := DFunLike.congr_fun (h4.fderiv_eq (𝕜 := ℝ)) w
  rw [Gauge.RadialGauge.fderiv_mul_apply hg h3,
    Gauge.RadialGauge.fderiv_mul_apply hD.differentiableAt hg, hD.fderiv, h1 hz] at h5
  rw [h1 hz, h1 hz, ← hDw, PropertyP.Local.gaugeForm_apply]
  refine mul_left_cancel₀ hz0 ?_
  rw [mul_add, eq_sub_of_add_eq h5]
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
    mul_inv_cancel_left₀ hz0]
  abel

/-- The form of a connection in a frame is unique. -/
theorem unique (h : F.IsFormAt A φ V z L) (h' : F.IsFormAt A φ V z L') : L = L' := by
  refine ContinuousLinearMap.ext fun w => sub_eq_zero.1 (eq_zero_of_forall_lie ?_ fun p => ?_)
  · rw [Quaternion.re_sub, h.re_eq_zero, h'.re_eq_zero, sub_zero]
  set k := T.index (φ z)
  have hk : φ z ∈ T.source k := T.mem_source_index _
  set q := F.turn k (φ z) (V z p)
  have hf : F.IsDiffAt (fun x => (F.turn k x).symm q) (φ z) :=
    (MetricBundle.isDiffAt_iff hk).2 ((mdifferentiableAt_const (c := q)).congr_of_eventuallyEq
      (.of_forall fun x => (F.turn k x).apply_symm_apply q))
  obtain ⟨D, hD, h1⟩ := h.exists_hasFDerivAt hf
  obtain ⟨D', hD', h2⟩ := h'.exists_hasFDerivAt hf
  have h3 := (h1 w).trans (h2 w).symm
  simp only [hD.unique hD', q, LinearIsometryEquiv.symm_apply_apply, Ring.lie_def] at h3
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, add_left_cancel h3, sub_self]

end IsFormAt

variable [FiniteDimensional ℝ E]

/-- The curvature of a connection along the map `φ`. -/
def curvatureAlong (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (φ : P → M)
    (z v w : P) : ℍ[ℝ] :=
  T.value (T.value (F.curvatureForm A (φ z)) (φ z) (mfderiv 𝓘(ℝ, P) I φ z v)) (φ z)
    (mfderiv 𝓘(ℝ, P) I φ z w)

theorem curvatureAlong_comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] {g : P' → P}
    {x : P'} (hφ : MDifferentiableAt 𝓘(ℝ, P) I φ (g x)) (hg : DifferentiableAt ℝ g x) (v w : P') :
    F.curvatureAlong A (φ ∘ g) x v w =
      F.curvatureAlong A φ (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  rw [curvatureAlong, curvatureAlong, mfderiv_comp x hφ hg.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- The curvature along periodic maps. -/
theorem curvatureAlong_add {e : P} (he : ∀ z, φ (z + e) = φ z)
    (hφ : MDifferentiable 𝓘(ℝ, P) I φ) (z v w : P) :
    F.curvatureAlong A φ (z + e) v w = F.curvatureAlong A φ z v w := by
  have h := F.curvatureAlong_comp (A := A) (g := fun y => y + e) (hφ (z + e))
    (differentiableAt_id.add_const e) v w
  rw [show φ ∘ (fun y => y + e) = φ from funext he, fderiv_add_const] at h
  simpa using h.symm

/-- The coefficients of a tangent vector in the frame of a gauge. -/
private theorem coeff_gaugeFrame (x : T.piece k) (v : E) (i : Fin n) :
    (T.isLocalFrameOn_gaugeFrame k).coeff i x v = (T.isLocalFrameOn k).coeff i (x : M) v := by
  have h := (T.isLocalFrameOn k).coeff_sum_eq (fun _ => v) x.2
  exact (congrArg ((T.isLocalFrameOn_gaugeFrame k).coeff i x) h).trans
    ((T.isLocalFrameOn_gaugeFrame k).coeff_sum_smul (mem_univ x) _ i)

variable [BoundarylessManifold I M]

/-- The curvature on two tangent vectors in a gauge. -/
private theorem turn_curvature (hA : F.forms.IsSmooth A) (x : T.piece k) (v w : E) :
    F.turn k x (T.value (T.value (F.curvatureForm A x) x v) x w) = ∑ i, ∑ j,
      ((T.isLocalFrameOn k).coeff i (x : M) v * (T.isLocalFrameOn k).coeff j (x : M) w) •
        PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i j x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := F.toMetricBundle.turn_value x.2 (fun _ => T.value (F.curvatureForm A x) (x : M) v) w
  have h2 := F.forms.turn_value x.2 (F.curvatureForm A) v
  refine h1.trans ?_
  simp only [MetricBundle.read] at h2 ⊢
  simp only [h2, ← forms_read_curvatureForm x (hA.isDiffAt x)]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]; rfl

/-- A connection along a map into the domain of a gauge. -/
private theorem exists_readForm (hA : F.IsConnection A) (hφ : ContMDiff 𝓘(ℝ, P) I ∞ φ)
    (hk : φ z ∈ T.source k) : ∃ b : P → P →L[ℝ] ℍ[ℝ], ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ b y ∧
      F.IsFormAt A φ (fun y => (F.turn k (φ y)).symm) y (b y) ∧
      ∀ v w, formCurvature b y v w = F.turn k (φ y) (F.curvatureAlong A φ y v w) := by
  classical
  set he := T.isLocalFrameOn_gaugeFrame k
  set W : Set P := φ ⁻¹' T.source k
  have hW : IsOpen W := (T.isOpen_source k).preimage hφ.continuous
  let p (y : P) : T.piece k := if h : φ y ∈ T.piece k then ⟨φ y, h⟩ else ⟨φ z, hk⟩
  have hp (y) (hy : y ∈ W) : (p y : M) = φ y := by
    have h : φ y ∈ T.piece k := hy
    simp only [p, dif_pos h]
  have hpφ (y) (hy : y ∈ W) : Subtype.val ∘ p =ᶠ[𝓝 y] φ := by
    filter_upwards [hW.mem_nhds hy] with x hx using hp x hx
  have hpW (y) (hy : y ∈ W) : ContMDiffAt 𝓘(ℝ, P) I ∞ p y :=
    (ContMDiffAt.subtypeVal_comp_iff (T.piece k) p y).1 ((hφ y).congr_of_eventuallyEq (hpφ y hy))
  have hpo : ContMDiffOn 𝓘(ℝ, P) I ∞ p W := fun y hy => (hpW y hy).contMDiffWithinAt
  -- the derivative in the frame of the gauge
  have hc (y) (hy : y ∈ W) (w : P) (i) : he.coeff i (p y) (mfderiv 𝓘(ℝ, P) I p y w) =
      (T.isLocalFrameOn k).coeff i (φ y) (mfderiv 𝓘(ℝ, P) I φ y w) := by
    have h1 := mfderiv_comp_apply y ((contMDiff_subtype_val (U := T.piece k) (I := I) (n := ∞)
      (p y)).mdifferentiableAt (by simp)) ((hpW y hy).mdifferentiableAt (by simp)) w
    rw [mfderiv_opens_subtype_val] at h1
    have h2 : (mfderiv 𝓘(ℝ, P) I (Subtype.val ∘ p) y w : E) = mfderiv 𝓘(ℝ, P) I φ y w :=
      congrArg (fun L : P →L[ℝ] E => L w) (hpφ y hy).mfderiv_eq
    refine (coeff_gaugeFrame (p y) _ i).trans ?_
    have h3 (x : M) (hx : x = φ y) (v : E) : (T.isLocalFrameOn k).coeff i x v =
        (T.isLocalFrameOn k).coeff i (φ y) v := by subst hx; rfl
    exact (h3 _ (hp y hy) _).trans (congrArg _ (h1.symm.trans h2))
  have hB := isConnection_iff.1 hA k
  refine ⟨PropertyP.formPullback he p (F.localForm k A), ?_⟩
  filter_upwards [hW.mem_nhds hk] with y hy
  refine ⟨(PropertyP.contDiffOn_formPullback hW hpo fun i x => (hB i).1 x).contDiffAt
    (hW.mem_nhds hy), ⟨fun w => PropertyP.re_formPullback (fun i x => (hB i).2.1 x) w,
      fun {f} hf => ?_⟩, fun v w => ?_⟩
  · have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hg := (MetricBundle.isDiffAt_iff hy).1 hf
    have h1 (v : TangentSpace I (φ y)) : mfderiv I 𝓘(ℝ, ℍ[ℝ]) (F.read k f) (φ y) v =
        ∑ i, T.coeff i (φ y) v • frameDeriv T.frame i (F.read k f) (φ y) := by
      conv_lhs => rw [← T.sum_coeff_smul (φ y) v]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    refine ⟨_, (hg.hasMFDerivAt.comp y ((hφ y).mdifferentiableAt
      (by simp)).hasMFDerivAt).hasFDerivAt, fun w => ?_⟩
    have h2 := F.toMetricBundle.turn_value hy (fun x => WithLp.toLp 2 fun i =>
      (F.turn k x).symm (F.potential k i x + F.turn k x (A x i))) (mfderiv 𝓘(ℝ, P) I φ y w)
    simp only [T.value_apply, map_sum, map_smul, LinearIsometryEquiv.apply_symm_apply] at h2
    have h3 : PropertyP.formPullback he p (F.localForm k A) y w =
        ∑ i, T.coeff i (φ y) (mfderiv 𝓘(ℝ, P) I φ y w) •
          (F.potential k i (φ y) + F.turn k (φ y) (A (φ y) i)) := by
      rw [PropertyP.formPullback_apply, h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc y hy, localForm, hp y hy, MetricBundle.read, F.forms_turn_apply]
      simp
    refine (congrArg (· + ⁅PropertyP.formPullback he p (F.localForm k A) y w, F.read k f (φ y)⁆)
      (h1 (mfderiv 𝓘(ℝ, P) I φ y w))).trans ?_
    rw [h3, covAlong, T.value_apply, LinearIsometryEquiv.symm_symm]
    simp only [map_sum, map_smul, covForm_apply, map_add, F.turn_deriv hy hf, F.form_apply,
      Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sub,
      F.turn_mul, MetricBundle.read]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← smul_sub, ← smul_add]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
    noncomm_ring
  · rw [PropertyP.curvature_formPullback hW hpo (fun i x => (hB i).1 x) hy]
    simp only [hc y hy]
    have h1 (x : T.piece k) (hx : (x : M) = φ y) (v w : E) : ∑ i, ∑ j,
        ((T.isLocalFrameOn k).coeff i (φ y) v * (T.isLocalFrameOn k).coeff j (φ y) w) •
          PropertyP.curvature he (F.localForm k A) i j x =
        F.turn k (φ y) (T.value (T.value (F.curvatureForm A (φ y)) (φ y) v) (φ y) w) := by
      rw [← hx]
      exact (turn_curvature hA.1 x v w).symm
    exact h1 (p y) (hp y hy) _ _

/-- The length of the covariant derivative of a section is continuous. -/
theorem continuous_norm_covAlong (hA : F.IsConnection A) (hφ : ContMDiff 𝓘(ℝ, P) I ∞ φ)
    {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) (v : P) : Continuous fun z => ‖F.covAlong A f φ z v‖ := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hk := T.mem_source_index (φ z)
  obtain ⟨b, hb⟩ := exists_readForm hA hφ hk
  have h1 : ContDiffAt ℝ ∞ (fun y => F.read (T.index (φ z)) f (φ y)) z :=
    ((hf.contMDiffAt hk).comp z (hφ z)).contDiffAt
  have h2 : ContinuousAt (fun y => fderiv ℝ (fun y => F.read (T.index (φ z)) f (φ y)) y v +
      ⁅b y v, F.read (T.index (φ z)) f (φ y)⁆) z := by
    have h3 := (h1.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := v))
    have h4 := hb.self_of_nhds.1.continuousAt.clm_apply (continuousAt_const (y := v))
    simp only [Ring.lie_def]
    exact h3.add ((h4.mul h1.continuousAt).sub (h1.continuousAt.mul h4))
  refine h2.norm.congr (hb.mono fun y hy => ?_)
  obtain ⟨D, hD, h3⟩ := hy.2.1.exists_hasFDerivAt (hf.isDiffAt (φ y))
  have h4 := h3 v
  rw [← hD.fderiv] at h4
  exact (congrArg norm h4).trans (LinearIsometryEquiv.norm_map _ _)

/-- The length of the curvature of a connection is continuous. -/
theorem continuous_norm_curvatureAlong (hA : F.IsConnection A) (hφ : ContMDiff 𝓘(ℝ, P) I ∞ φ)
    (v w : P) : Continuous fun z => ‖F.curvatureAlong A φ z v w‖ := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨b, hb⟩ := exists_readForm hA hφ (T.mem_source_index (φ z))
  obtain ⟨D, hD, -⟩ := PropertyP.Local.exists_hasFDerivAt_formCurvature
    (hb.self_of_nhds.1.of_le (WithTop.coe_le_coe.2 le_top)) v w
  exact hD.continuousAt.norm.congr (hb.mono fun y hy =>
    (congrArg norm (hy.2.2 v w)).trans (LinearIsometryEquiv.norm_map _ _))

/-- The isomorphisms `V z` are a smooth frame of the bundle along the map `φ`. -/
structure IsFrameAlong (F : QuaternionBundle T) (φ : P → M) (V : P → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  map_mul (z : P) (p q : ℍ[ℝ]) : V z (p * q) = V z p * V z q
  contDiffAt {z : P} {k : T.Index} (p : ℍ[ℝ]) : φ z ∈ T.source k →
    ContDiffAt ℝ ∞ (fun z => F.turn k (φ z) (V z p)) z

namespace IsFrameAlong

variable [FiniteDimensional ℝ P] (hV : F.IsFrameAlong φ V)
include hV

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- In a gauge the frame is the conjugation with a smooth unit quaternion. -/
private theorem exists_conj (hφ : Continuous φ) (hk : φ z ∈ T.source k) : ∃ g : P → ℍ[ℝ],
    ContDiffAt ℝ ∞ g z ∧
      ∀ᶠ y in 𝓝 z, ‖g y‖ = 1 ∧ ∀ p, V y p = (F.turn k (φ y)).symm (g y * p * (g y)⁻¹) := by
  obtain ⟨ε, hε, hU⟩ := Metric.isOpen_iff.1 ((T.isOpen_source k).preimage hφ) z hk
  obtain ⟨g, hg, hg1⟩ := exists_conj_of_map_mul Metric.isOpen_ball (convex_ball z ε)
    (τ := fun y => (V y).trans (F.turn k (φ y)))
    (fun y p q => by simp [hV.map_mul, F.turn_mul])
    fun p y hy => (hV.contDiffAt p (hU hy)).contDiffWithinAt
  refine ⟨g, hg.contDiffAt (Metric.ball_mem_nhds z hε), ?_⟩
  filter_upwards [Metric.ball_mem_nhds z hε] with y hy
  exact ⟨(hg1 y hy).1, fun p => by
    rw [← (hg1 y hy).2, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]⟩

/-- The form of a connection near a point. -/
private theorem exists_localForm (hA : F.IsConnection A) (hφ : ContMDiff 𝓘(ℝ, P) I ∞ φ) (z : P) :
    ∃ a : P → P →L[ℝ] ℍ[ℝ], ContDiffAt ℝ ∞ a z ∧ (∀ᶠ y in 𝓝 z, F.IsFormAt A φ V y (a y)) ∧
      ∀ v w, formCurvature a z v w = (V z).symm (F.curvatureAlong A φ z v w) := by
  have hk := T.mem_source_index (φ z)
  set k := T.index (φ z)
  obtain ⟨b, hb⟩ := exists_readForm hA hφ hk
  obtain ⟨g, hgs, hg⟩ := hV.exists_conj hφ.continuous hk
  obtain ⟨hbs, -, hbc⟩ := hb.self_of_nhds
  have hz0 : g z ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.self_of_nhds.1])
  refine ⟨gaugeForm g b, PropertyP.Local.contDiffAt_gaugeForm hgs hz0 hbs, ?_, fun v w => ?_⟩
  · filter_upwards [hb, hg.eventually_nhds, (hgs.of_le (m := 1) (by simp)).eventually (by simp)]
      with y hby hgy hgs
    exact hby.2.1.conj (hgs.differentiableAt one_ne_zero) hgy
  · rw [PropertyP.Local.formCurvature_gaugeForm (hgs.of_le (WithTop.coe_le_coe.2 le_top)) hz0
      (hbs.of_le (WithTop.coe_le_coe.2 le_top)), hbc, symm_eq_of_conj hz0 hg.self_of_nhds.2,
      LinearIsometryEquiv.symm_symm]

/-- **The form of a connection in a frame along a map.** -/
theorem exists_form (hA : F.IsConnection A) (hφ : ContMDiff 𝓘(ℝ, P) I ∞ φ) :
    ∃ a : P → P →L[ℝ] ℍ[ℝ], ContDiff ℝ ∞ a ∧ (∀ z, F.IsFormAt A φ V z (a z)) ∧
      ∀ z v w, formCurvature a z v w = (V z).symm (F.curvatureAlong A φ z v w) := by
  choose a ha ha1 ha2 using hV.exists_localForm hA hφ
  have h1 (z : P) : (fun y => a y y) =ᶠ[𝓝 z] a z := by
    filter_upwards [ha1 z] with y hy using (ha1 y).self_of_nhds.unique hy
  refine ⟨fun y => a y y, contDiff_iff_contDiffAt.2 fun z => (ha z).congr_of_eventuallyEq (h1 z),
    fun z => (ha1 z).self_of_nhds, fun z v w => ?_⟩
  rw [← ha2, formCurvature, formCurvature, (h1 z).fderiv_eq]

end IsFrameAlong

end QuaternionBundle

end FurtherProofs.InstantonKnot
