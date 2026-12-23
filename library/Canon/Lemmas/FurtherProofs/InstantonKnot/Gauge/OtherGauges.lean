/-
The same metric and the same bundle with other gauges.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry

/-!
# Other gauges

The gauges of a Riemannian manifold and of a bundle are a choice: any smooth frames on the sets of
an open cover which are turned against the given ones will do, and any smooth identifications of the
fibres over these sets.  The potential of the connection in a gauge is the derivative of the
sections which are constant in it.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.withGauges`: the metric with other gauges.
* `FurtherProofs.InstantonKnot.MetricBundle.withGauges`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.withGauges`: the bundle with other gauges.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmoothAt_withGauges`,
  `FurtherProofs.InstantonKnot.MetricBundle.deriv_withGauges`: the smooth sections and their
  derivatives are the same.
-/

open scoped Manifold ContDiff Topology Matrix MeasureTheory Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

namespace MetricFrame

variable {T : MetricFrame I M n} {C : FrameCover I M n}
  (h : C.toMetricFrame.IsIsometry T (.refl M))

/-- The rotations between the two frames. -/
private def withGaugesTurn (x : M) : Matrix (Fin n) (Fin n) ℝ := h.exists_regauge.choose x

private theorem frame_first (i : Fin n) (x : M) :
    C.frame (C.first x) i x = ∑ l, withGaugesTurn h x i l • T.frame l x := by
  have h1 := h.exists_regauge.choose_spec.choose_spec.choose_spec.1.mfderiv_frame i x (mem_univ x)
  exact (congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L (C.frame (C.first x) i x))
    mfderiv_id).symm.trans h1

private theorem frame_eq_sum {k : C.Index} {x : M} (hk : x ∈ C.source k) (i : Fin n) :
    C.frame k i x = ∑ l, (C.turn k x * withGaugesTurn h x) i l • T.frame l x := by
  rw [C.frame_eq_sum hk, sum_mul_smul]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (frame_first h j x)

/-- The metric with other gauges: smooth frames which are turned against the given ones. -/
def withGauges : MetricFrame I M n where
  frame := T.frame
  Index := C.Index
  countable_index := C.countable_index
  source := C.source
  isOpen_source := C.isOpen_source
  exists_mem_source := C.exists_mem_source
  turn k x := C.turn k x * withGaugesTurn h x
  turn_mem k x := mul_mem (C.turn_mem k x) (h.exists_regauge.choose_spec.choose x)
  measurable_turn k i j := by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ => (C.toMetricFrame.measurable_turn k i l).mul
      (h.exists_regauge.choose_spec.choose_spec.choose l j)
  isLocalFrameOn k := (C.isLocalFrameOn k).congr fun i _ hx => frame_eq_sum h hx i

theorem gauge_withGauges {k : C.Index} {x : M} (hk : x ∈ C.source k) (i : Fin n) :
    (withGauges h).gauge k i x = C.frame k i x := (frame_eq_sum h hk i).symm

end MetricFrame

namespace MetricBundle

variable {T T' : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The identifications `τ k` of the fibres over the domains of the gauges of `T'` are smooth for
the bundle `F`: their constant sections are. -/
def IsGauge (F : MetricBundle T V) (T' : MetricFrame I M n) (τ : T'.Index → M → V ≃ₗᵢ[ℝ] V) :
    Prop :=
  ∀ ⦃k x⦄, x ∈ T'.source k → ∀ p, F.IsSmoothAt (fun y => (τ k y).symm p) x

variable {F : MetricBundle T V} {τ : T'.Index → M → V ≃ₗᵢ[ℝ] V} (hτ : F.IsGauge T' τ)
  {k : T'.Index} {x : M} {f : M → V}

namespace IsGauge

/-- The map to a gauge of the bundle from one of the other gauges. -/
private def back (_ : F.IsGauge T' τ) (k : T'.Index) (l : T.Index) (y : M) : V →L[ℝ] V :=
  ((τ k y).symm.trans (F.turn l y)).toContinuousLinearEquiv

omit [FiniteDimensional ℝ V] in
private theorem back_apply (l : T.Index) (f : M → V) (y : M) :
    hτ.back k l y (τ k y (f y)) = F.read l f y :=
  congrArg (F.turn l y) ((τ k y).symm_apply_apply (f y))

omit [FiniteDimensional ℝ V] in
private theorem inverse_back (l : T.Index) (f : M → V) (y : M) :
    (hτ.back k l y).inverse (F.read l f y) = τ k y (f y) := by
  rw [back, ContinuousLinearMap.inverse_equiv]
  exact congrArg (τ k y) ((F.turn l y).symm_apply_apply (f y))

private theorem contMDiffAt_back (hk : x ∈ T'.source k) {l : T.Index} (hl : x ∈ T.source l) :
    ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (hτ.back k l) x :=
  contMDiffAt_clm_of_apply fun p => (MetricBundle.isSmoothAt_iff hl).1 (hτ hk p)

private theorem contMDiffAt_inverse_back (hk : x ∈ T'.source k) {l : T.Index}
    (hl : x ∈ T.source l) :
    ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (fun y => (hτ.back k l y).inverse) x := by
  have h : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V)
      (hτ.back k l x) := contDiffAt_map_inverse _
  exact h.comp_contMDiffAt (hτ.contMDiffAt_back hk hl)

include hτ

/-- Smooth sections in the other gauges. -/
theorem isSmoothAt_iff (hk : x ∈ T'.source k) :
    F.IsSmoothAt f x ↔ ContMDiffAt I 𝓘(ℝ, V) ∞ (fun y => τ k y (f y)) x := by
  have hl := T.mem_source_index x
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · simpa only [inverse_back] using (hτ.contMDiffAt_inverse_back hk hl).clm_apply hf
  · have h1 := (hτ.contMDiffAt_back hk hl).clm_apply hf
    simp only [back_apply] at h1
    exact h1

theorem isDiffAt_iff (hk : x ∈ T'.source k) :
    F.IsDiffAt f x ↔ MDifferentiableAt I 𝓘(ℝ, V) (fun y => τ k y (f y)) x := by
  have hl := T.mem_source_index x
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · simpa only [inverse_back] using
      ((hτ.contMDiffAt_inverse_back hk hl).mdifferentiableAt (by simp)).clm_apply hf
  · have h1 := ((hτ.contMDiffAt_back hk hl).mdifferentiableAt (by simp)).clm_apply hf
    simp only [back_apply] at h1
    exact h1

/-- The derivative of the sections which are constant in a gauge. -/
private theorem deriv_add (hk : x ∈ T'.source k) (hf : F.IsDiffAt f x) (i : Fin n) :
    τ k x (F.deriv i f x) = frameDeriv T.frame i (fun y => τ k y (f y)) x +
      τ k x (F.deriv i (fun y => (τ k y).symm (τ k x (f x))) x) := by
  have hl := T.mem_source_index x
  set l := T.index x
  set p := τ k x (f x)
  have hA := (hτ.contMDiffAt_back hk hl).mdifferentiableAt (n := ∞) (by simp)
  have hg := (hτ.isDiffAt_iff hk).1 hf
  have h1 := frameDeriv_fun_apply T.frame i hA hg
  simp only [back_apply] at h1
  have h2 := (hτ hk p).isDiffAt
  refine (τ k x).symm.injective ((F.turn l x).injective ?_)
  rw [map_add, map_add, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
    turn_deriv hl hf, turn_deriv hl h2]
  have h3 : F.read l (fun y => (τ k y).symm p) x = F.read l f x :=
    congrArg (F.turn l x) ((τ k x).symm_apply_apply (f x))
  have h4 : frameDeriv T.frame i (F.read l fun y => (τ k y).symm p) x =
      frameDeriv T.frame i (hτ.back k l) x p := frameDeriv_fun_apply_const T.frame i hA p
  rw [h3, h4, ← add_assoc, add_comm (F.turn l x _)]
  exact congrArg (· + _) h1

end IsGauge

omit [FiniteDimensional ℝ V] in
/-- The changes of gauge from `T` to `T'` are smooth. -/
private theorem contMDiffAt_turn_mul (hT : T'.frame = T.frame) (hk : x ∈ T'.source k) {l : T.Index}
    (hl : x ∈ T.source l) (i m : Fin n) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (T'.turn k y * (T.turn l y)ᵀ) i m) x := by
  have h1 := (MetricFrame.contMDiffOn_pushMatrix (T := T) (T' := T') (j := .refl M)
    contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn l k i m).contMDiffAt
      (((isOpen_univ.inter (T'.isOpen_source k)).inter (T.isOpen_source l)).mem_nhds
        ⟨⟨mem_univ x, hk⟩, hl⟩)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(T.isOpen_source l).mem_nhds hl] with y hy
  rw [MetricFrame.pushMatrix_eq k hy (B := 1) fun i => ?_, mul_one]
  · rfl
  · refine (push_apply (j := .refl M) (T'.frame i) (mem_univ y)).trans ?_
    show mfderiv I I id y (T'.frame i y) = _
    rw [mfderiv_id, hT]
    simp [Matrix.one_apply]

/-- Derivatives of smooth sections along the gauges are smooth. -/
private theorem isSmoothAt_sum_deriv [CompleteSpace E] (hT : T'.frame = T.frame)
    (hk : x ∈ T'.source k) (hf : F.IsSmoothAt f x) (i : Fin n) :
    F.IsSmoothAt (fun y => ∑ j, T'.turn k y i j • F.deriv j f y) x := by
  have hl := T.mem_source_index x
  have h1 : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun y => ∑ m, (T'.turn k y * (T.turn (T.index x) y)ᵀ) i m •
      F.forms.read (T.index x) (F.gradient f) y m) x :=
    contMDiffAt_finsetSum fun m _ => (contMDiffAt_turn_mul hT hk hl i m).smul
      ((PiLp.proj 2 (fun _ : Fin n => V) m : _ →L[ℝ] V).contMDiff.contMDiffAt.comp x hf.gradient)
  refine h1.congr_of_eventuallyEq (.of_forall fun y => ?_)
  have h2 (m : Fin n) : F.forms.read (T.index x) (F.gradient f) y m =
      ∑ j, T.turn (T.index x) y m j • F.turn (T.index x) y (F.deriv j f y) := rfl
  simp only [h2]
  rw [← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem _ y), mul_one, read,
    map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

open scoped Classical in
/-- The potential of the connection in a gauge: the derivative of the constant sections. -/
private def potential (hτ : F.IsGauge T' τ) (k : T'.Index) (i : Fin n) (x : M) : V →ₗ[ℝ] V :=
  if hk : x ∈ T'.source k then
    { toFun := fun p => τ k x (F.deriv i (fun y => (τ k y).symm p) x)
      map_add' := fun p q => by
        simp only [map_add]
        rw [MetricBundle.deriv_add (hτ hk p).isDiffAt (hτ hk q).isDiffAt,
          map_add]
      map_smul' := fun c p => by
        simp only [map_smul]
        rw [deriv_const_smul (hτ hk p).isDiffAt, map_smul, RingHom.id_apply] }
  else 0

private theorem potential_apply (hk : x ∈ T'.source k) (i : Fin n) (p : V) :
    potential hτ k i x p = τ k x (F.deriv i (fun y => (τ k y).symm p) x) := by
  rw [potential, dif_pos hk]
  rfl

open scoped Classical in
/-- The identifications over the domains of the gauges, and the trivial ones elsewhere. -/
private def cut (T' : MetricFrame I M n) (τ : T'.Index → M → V ≃ₗᵢ[ℝ] V) (k : T'.Index) (x : M) :
    V ≃ₗᵢ[ℝ] V :=
  if x ∈ T'.source k then τ k x else .refl ℝ V

omit [FiniteDimensional ℝ V] in
private theorem cut_of_mem (τ : T'.Index → M → V ≃ₗᵢ[ℝ] V) (hk : x ∈ T'.source k) :
    cut T' τ k x = τ k x := if_pos hk

omit [FiniteDimensional ℝ V] in
include hτ in
private theorem isGauge_cut : F.IsGauge T' (cut T' τ) := fun k x hk p =>
  (hτ hk p).congr_of_eventuallyEq (by
    filter_upwards [(T'.isOpen_source k).mem_nhds hk] with y hy
    rw [cut_of_mem τ hy])

include hτ in
private theorem measurable_cut (k : T'.Index) (p : V) :
    @Measurable M V (borel M) (borel V) fun x => cut T' τ k x p := by
  classical
  borelize M V
  have h1 : F.IsCovered (trivial T V) (.ofSet (T'.source k) (T'.isOpen_source k)) (τ k) :=
    fun _ l x hx _ hl => (hτ.contMDiffAt_inverse_back hx hl).congr_of_eventuallyEq
      (.of_forall fun y => (ContinuousLinearMap.inverse_equiv
        ((τ k y).symm.trans (F.turn l y)).toContinuousLinearEquiv).symm)
  obtain ⟨w, hw, h2⟩ := measurable_of_isCovered h1 p
  rw [← BorelSpace.measurable_eq (α := M), ← BorelSpace.measurable_eq (α := V)] at hw ⊢
  have h3 : (fun x => cut T' τ k x p) = (T'.source k).piecewise w fun _ => p := by
    funext x
    by_cases hk : x ∈ T'.source k
    · rw [cut_of_mem τ hk, piecewise_eq_of_mem _ _ _ hk]
      exact (h2 x hk).symm
    · rw [cut, if_neg hk, piecewise_eq_of_notMem _ _ _ hk]
      rfl
  rw [h3]
  exact hw.piecewise (T'.isOpen_source k).measurableSet measurable_const

variable [CompleteSpace E] (hT : T'.frame = T.frame)

/-- The bundle with other gauges. -/
def withGauges : MetricBundle T' V where
  turn := cut T' τ
  measurable_turn := measurable_cut hτ
  contMDiffOn_turn k l p x hx := (((isGauge_cut hτ).isSmoothAt_iff hx.1).1
    (isGauge_cut hτ hx.2 p)).contMDiffWithinAt
  form := potential (isGauge_cut hτ)
  contMDiffOn_form k i p x hx := by
    refine ContMDiffAt.contMDiffWithinAt ((((isGauge_cut hτ).isSmoothAt_iff hx).1
      (isSmoothAt_sum_deriv hT hx (isGauge_cut hτ hx p) i)).congr_of_eventuallyEq ?_)
    filter_upwards [(T'.isOpen_source k).mem_nhds hx] with y hy
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [potential_apply (isGauge_cut hτ) hy, map_smul]
  inner_form k i x p q := by
    by_cases hk : x ∈ T'.source k
    · have h1 := frameDeriv_inner (i := i) (isGauge_cut hτ hk p).isDiffAt
        (isGauge_cut hτ hk q).isDiffAt
      simp only [LinearIsometryEquiv.inner_map_map] at h1
      rw [frameDeriv_fun_const] at h1
      rw [potential_apply _ hk, potential_apply _ hk, ← (cut T' τ k x).symm.inner_map_map,
        ← (cut T' τ k x).symm.inner_map_map p, LinearIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.symm_apply_apply, h1]
    · rw [potential, dif_neg hk]
      simp
  turn_form k l i x p hk hl := by
    have h1 := (isGauge_cut hτ).deriv_add hk (isGauge_cut hτ hl p).isDiffAt i
    rw [potential_apply _ hl, potential_apply _ hk, LinearIsometryEquiv.symm_apply_apply, hT]
    exact h1

theorem turn_withGauges (hk : x ∈ T'.source k) : (withGauges hτ hT).turn k x = τ k x :=
  cut_of_mem τ hk

/-- The potential in a gauge is the derivative of the constant sections. -/
theorem form_withGauges (hk : x ∈ T'.source k) (i : Fin n) (p : V) :
    (withGauges hτ hT).form k i x p = τ k x (F.deriv i (fun y => (τ k y).symm p) x) := by
  refine (potential_apply (isGauge_cut hτ) hk i p).trans ?_
  rw [cut_of_mem τ hk]
  refine congrArg (τ k x) (deriv_congr_of_eventuallyEq ?_ i)
  filter_upwards [(T'.isOpen_source k).mem_nhds hk] with y hy
  rw [cut_of_mem τ hy]

/-- **The smooth sections are the same.** -/
theorem isSmoothAt_withGauges : (withGauges hτ hT).IsSmoothAt f x ↔ F.IsSmoothAt f x :=
  ((isGauge_cut hτ).isSmoothAt_iff (T'.mem_source_index x)).symm

theorem isDiffAt_withGauges : (withGauges hτ hT).IsDiffAt f x ↔ F.IsDiffAt f x :=
  ((isGauge_cut hτ).isDiffAt_iff (T'.mem_source_index x)).symm

/-- **The covariant derivatives are the same.** -/
theorem deriv_withGauges (hf : F.IsDiffAt f x) (i : Fin n) :
    (withGauges hτ hT).deriv i f x = F.deriv i f x := by
  have hk := T'.mem_source_index x
  refine (cut T' τ (T'.index x) x).injective ?_
  rw [(isGauge_cut hτ).deriv_add hk hf i, ← potential_apply (isGauge_cut hτ) hk, ← hT]
  exact (cut T' τ (T'.index x) x).apply_symm_apply _

end MetricBundle

/-- The bundle of quaternion algebras with other gauges. -/
def QuaternionBundle.withGauges [CompleteSpace E] {T T' : MetricFrame I M n}
    {F : QuaternionBundle T} {τ : T'.Index → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hτ : F.IsGauge T' τ)
    (hT : T'.frame = T.frame) (hmul : ∀ k x p q, τ k x (p * q) = τ k x p * τ k x q) :
    QuaternionBundle T' where
  toMetricBundle := MetricBundle.withGauges hτ hT
  turn_mul k x p q := by
    by_cases hk : x ∈ T'.source k
    · rw [MetricBundle.turn_withGauges hτ hT hk, hmul]
    · have h1 : (MetricBundle.withGauges hτ hT).turn k x = .refl ℝ ℍ[ℝ] := if_neg hk
      rw [h1]
      rfl
  form_mul k i x p q := by
    by_cases hk : x ∈ T'.source k
    · have h1 (y : M) : (τ k y).symm (p * q) = (τ k y).symm p * (τ k y).symm q :=
        (τ k y).injective (by simp [hmul])
      simp only [MetricBundle.form_withGauges hτ hT hk, h1]
      rw [deriv_mul (hτ hk p).isDiffAt (hτ hk q).isDiffAt, map_add, hmul, hmul,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    · have h1 : (MetricBundle.withGauges hτ hT).form k i x = 0 := dif_neg hk
      simp [h1]

end FurtherProofs.InstantonKnot
