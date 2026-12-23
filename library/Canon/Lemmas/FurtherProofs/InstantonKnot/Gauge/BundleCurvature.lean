/-
The curvature of a metric bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Commutator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reading
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion

/-!
# The curvature of a metric bundle

The curvature of the connection of a metric bundle on two vectors of the frame is an endomorphism of
the fibre.  It is computed from the potentials in a gauge, and it is the antisymmetric part of the
second covariant derivative.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.gaugeCurvature`: the curvature in a gauge.
* `FurtherProofs.InstantonKnot.MetricBundle.curvatureMap`: the curvature.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.extDeriv_gradient`: the curvature as the antisymmetric
  part of the second covariant derivative.
* `FurtherProofs.InstantonKnot.MetricBundle.sum_turn_curvatureMap`: the curvature in any gauge.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {x : M} {k : T.Index}
  {V : Type*} [NormedAddCommGroup V]

omit [CompleteSpace E] [IsManifold I ∞ M] in
/-- A field of linear maps on a finite-dimensional space is smooth at a point if its values on every
vector are. -/
theorem contMDiffAt_clm_of_apply [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {A : M → V →L[ℝ] W}
    (h : ∀ v, ContMDiffAt I 𝓘(ℝ, W) ∞ (fun x => A x v) x) :
    ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) ∞ A x := by
  set b := Module.finBasis ℝ V
  have hA : A = fun x => ∑ j, ((b.coord j).toContinuousLinearMap).smulRight (A x (b j)) := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [hA]
  exact contMDiffAt_finsetSum fun j _ => (ContinuousLinearMap.smulRightL ℝ V W
    (b.coord j).toContinuousLinearMap).contMDiff.contMDiffAt.comp x (h _)

omit [CompleteSpace E] in
/-- The structure functions of a gauge are the coefficients of the commutators of derivatives. -/
theorem MetricFrame.frameDeriv_gauge_frameDeriv_sub [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [NormedSpace ℝ V] {f : M → V} (hk : x ∈ T.source k)
    (hf : ContMDiffAt I 𝓘(ℝ, V) 2 f x) (i j : Fin n) :
    frameDeriv (T.gauge k) i (frameDeriv (T.gauge k) j f) x -
        frameDeriv (T.gauge k) j (frameDeriv (T.gauge k) i f) x =
      ∑ m, T.bracket k i j m x • frameDeriv (T.gauge k) m f x := by
  rw [← mfderiv_mlieBracket_apply_of_contMDiffAt (fun i =>
    (T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk i) i j hf]
  conv_lhs => rw [(T.isLocalFrameOn_gauge k).coeff_sum_eq
    (VectorField.mlieBracket I (T.gauge k i) (T.gauge k j)) hk]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => map_smul _ _ _

namespace MetricBundle

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) {u : M → V}

omit [CompleteSpace E] in
theorem contMDiffAt_gaugeForm (hk : x ∈ T.source k) (i : Fin n) :
    ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (F.gaugeForm k i) x := by
  refine contMDiffAt_clm_of_apply fun p => ?_
  simp only [gaugeForm_apply]
  exact (F.contMDiffOn_form k i p).contMDiffAt ((T.isOpen_source k).mem_nhds hk)

/-- The curvature in a gauge, on two vectors of the frame of the gauge. -/
def gaugeCurvature (k : T.Index) (i j : Fin n) (x : M) : V →L[ℝ] V :=
  frameDeriv (T.gauge k) i (F.gaugeForm k j) x - frameDeriv (T.gauge k) j (F.gaugeForm k i) x +
    ⁅F.gaugeForm k i x, F.gaugeForm k j x⁆ - ∑ m, T.bracket k i j m x • F.gaugeForm k m x

/-- The curvature on two vectors of the frame, as an endomorphism of the fibre. -/
def curvatureMap (i j : Fin n) (x : M) : V →L[ℝ] V :=
  ((F.turn (T.index x) x).symm.toContinuousLinearEquiv : V →L[ℝ] V) ∘L
    (∑ a, ∑ b, (T.turn (T.index x) x a i * T.turn (T.index x) x b j) •
      F.gaugeCurvature (T.index x) a b x) ∘L
    ((F.turn (T.index x) x).toContinuousLinearEquiv : V →L[ℝ] V)

variable {F}

/-- The covariant derivative of a section in a gauge, along the frame of the gauge. -/
theorem forms_read_gradient (hk : x ∈ T.source k) (hu : F.IsDiffAt u x) (i : Fin n) :
    F.forms.read k (F.gradient u) x i =
      frameDeriv (T.gauge k) i (F.read k u) x + F.gaugeForm k i x (F.read k u x) := by
  have h : frameDeriv (T.gauge k) i (F.read k u) x =
      ∑ p, T.turn k x i p • frameDeriv T.frame p (F.read k u) x :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun p _ => map_smul _ _ _)
  rw [h, gaugeForm_apply, ← Finset.sum_add_distrib]
  refine (F.forms_turn_apply k x _ i).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [gradient_apply, turn_deriv hk hu, smul_add]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- The antisymmetric part of the second covariant derivative in a gauge. -/
theorem sum_turn_extDeriv_gradient (hk : x ∈ T.source k) (hu : F.IsSmoothAt u x) (i j : Fin n) :
    ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) • F.turn k x (F.extDeriv (F.gradient u) p q x) =
      F.gaugeCurvature k i j x (F.read k u x) := by
  have hv : ContMDiffAt I 𝓘(ℝ, V) 2 (F.read k u) x :=
    ((isSmoothAt_iff hk).1 hu).of_le ENat.LEInfty.out
  have hv1 : MDifferentiableAt I 𝓘(ℝ, V) (F.read k u) x := hv.mdifferentiableAt (by simp)
  have hφ (i : Fin n) := (F.contMDiffAt_gaugeForm hk i).mdifferentiableAt (by simp)
  have hd (i : Fin n) : MDifferentiableAt I 𝓘(ℝ, V) (frameDeriv (T.gauge k) i (F.read k u)) x :=
    mdifferentiableAt_frameDeriv
      ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk i) hv
  have hφv (i : Fin n) : MDifferentiableAt I 𝓘(ℝ, V)
      (fun y => F.gaugeForm k i y (F.read k u y)) x := (hφ i).clm_apply hv1
  -- the covariant derivative near the point
  have h1 (i : Fin n) : (fun y => F.forms.read k (F.gradient u) y i) =ᶠ[𝓝 x] fun y =>
      frameDeriv (T.gauge k) i (F.read k u) y + F.gaugeForm k i y (F.read k u y) := by
    have h : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, V) 2 (F.read k u) y :=
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hv
    filter_upwards [h, (T.isOpen_source k).mem_nhds hk] with y hy hy'
    exact forms_read_gradient hy' ((isDiffAt_iff hy').2 (hy.mdifferentiableAt (by simp))) i
  have h2 (i j : Fin n) : frameDeriv (T.gauge k) i (fun y => F.forms.read k (F.gradient u) y j) x =
      frameDeriv (T.gauge k) i (frameDeriv (T.gauge k) j (F.read k u)) x +
        (frameDeriv (T.gauge k) i (F.gaugeForm k j) x (F.read k u x) +
          F.gaugeForm k j x (frameDeriv (T.gauge k) i (F.read k u) x)) := by
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] V => L (T.gauge k i x))
      (h1 j).mfderiv_eq).trans ((frameDeriv_fun_add _ _ (hd j) (hφv j)).trans (congrArg _ ?_))
    exact frameDeriv_fun_bilin _ _ (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (hφ j) hv1
  have ha : F.forms.IsDiffAt (F.gradient u) x := by
    let L (i : Fin n) : V →L[ℝ] PiLp 2 fun _ : Fin n => V :=
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm :
        (Fin n → V) →L[ℝ] PiLp 2 fun _ : Fin n => V) ∘L
          ContinuousLinearMap.single ℝ (fun _ : Fin n => V) i
    have h3 := MDifferentiableAt.sum (t := Finset.univ) fun i _ =>
      ((L i).contMDiff.mdifferentiable (n := ∞) (by simp) _).comp x ((hd i).add (hφv i))
    refine (isDiffAt_iff hk).2 (h3.congr_of_eventuallyEq ?_)
    filter_upwards [Filter.eventually_all.2 h1] with y hy
    refine PiLp.ext fun i => (hy i).trans ?_
    simp [L, Pi.single_apply, Finset.sum_add_distrib]
  have h4 (i : Fin n) (p : V) : ∑ p_1, T.turn k x i p_1 • F.form k p_1 x p = F.gaugeForm k i x p :=
    (F.gaugeForm_apply k i x p).symm
  have h5 (i : Fin n) : F.forms.read k (F.gradient u) x i = _ := (h1 i).self_of_nhds
  have hc := T.frameDeriv_gauge_frameDeriv_sub hk hv i j
  rw [sum_turn_extDeriv hk ha, h2, h2, h4, h4]
  simp only [h5, smul_add, Finset.sum_add_distrib, ← hc, map_add, gaugeCurvature, Ring.lie_def]
  simp only [sub_apply, add_apply, mul_apply_eq_comp, sum_apply, smul_apply]
  abel

/-- **The curvature as a commutator.**  The antisymmetric part of the second covariant derivative of
a section is its image under the curvature. -/
theorem extDeriv_gradient (hu : F.IsSmoothAt u x) (i j : Fin n) :
    F.extDeriv (F.gradient u) i j x = F.curvatureMap i j x (u x) := by
  set k := T.index x with hk
  set X : Fin n → Fin n → V := fun p q => F.turn k x (F.extDeriv (F.gradient u) p q x) with hX
  have h0 (v : Fin n → V) (i : Fin n) : ∑ a, T.turn k x a i • ∑ p, T.turn k x a p • v p = v i := by
    have h := sum_smul_sum_smul (T.turn k x).transpose (T.turn k x) v i
    rw [T.transpose_mul_turn] at h
    simpa [Matrix.one_apply] using h
  have h1 : ∑ a, ∑ b, (T.turn k x a i * T.turn k x b j) •
      ∑ p, ∑ q, (T.turn k x a p * T.turn k x b q) • X p q = X i j := by
    have h2 (a : Fin n) : ∑ b, (T.turn k x a i * T.turn k x b j) •
        ∑ p, ∑ q, (T.turn k x a p * T.turn k x b q) • X p q =
        T.turn k x a i • ∑ p, T.turn k x a p • X p j := by
      rw [← h0 (fun j => ∑ p, T.turn k x a p • X p j) j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_smul]
      congr 2
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    simp only [h2]
    exact h0 (fun p => X p j) i
  apply (F.turn k x).injective
  refine h1.symm.trans ?_
  have h3 (a b : Fin n) := sum_turn_extDeriv_gradient (T.mem_source_index x) hu a b
  simp only [hX, hk, h3, curvatureMap]
  simp [read]

/-- **The curvature in any gauge.** -/
theorem sum_turn_curvatureMap (hk : x ∈ T.source k) (i j : Fin n) (p : V) :
    ∑ a, ∑ b, (T.turn k x i a * T.turn k x j b) • F.turn k x (F.curvatureMap a b x p) =
      F.gaugeCurvature k i j x (F.turn k x p) := by
  have hu : F.IsSmoothAt (fun y => (F.turn k y).symm (F.turn k x p)) x := by
    refine (isSmoothAt_iff hk).2 (contMDiffAt_const (c := F.turn k x p) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_))
    exact (F.turn k y).apply_symm_apply _
  have h1 := sum_turn_extDeriv_gradient hk hu i j
  simp only [extDeriv_gradient hu, LinearIsometryEquiv.symm_apply_apply] at h1
  rw [h1, read, LinearIsometryEquiv.apply_symm_apply]

end MetricBundle

end FurtherProofs.InstantonKnot
