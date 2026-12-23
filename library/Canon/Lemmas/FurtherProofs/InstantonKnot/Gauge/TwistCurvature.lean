/-
The curvature of a connection changed by a real form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Twist

/-!
# Connections changed by a real form

A parallel skew map of the fibres, for instance the complex structure of a Hermitian bundle, gives
for every real one-form another connection.  The curvature changes by the exterior derivative.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.forms_deriv_twist_eq`: the derivatives of forms.
* `FurtherProofs.InstantonKnot.MetricBundle.isSkewForm_smul`: the product of a form and a map.
* `FurtherProofs.InstantonKnot.MetricBundle.curvatureMap_twist`: the curvature.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {b : Fin n → M → V →ₗ[ℝ] V} {J : V →ₗ[ℝ] V}
  {a : M → PiLp 2 fun _ : Fin n => ℝ} {x : M}

/-- The covariant derivative of a form for another connection. -/
theorem forms_deriv_twist_eq (hb : F.IsSkewForm b) (i : Fin n) (c : M → PiLp 2 fun _ : Fin n => V)
    (x : M) : (F.twist hb).forms.deriv i c x = F.forms.deriv i c x + mapForm n (b i x) (c x) := by
  set k := T.index x
  apply (F.forms.turn k x).injective
  have h1 : F.forms.turn k x ((F.twist hb).forms.deriv i c x) =
      frameDeriv T.frame i (F.forms.read k c) x +
        (F.twist hb).forms.form k i x (F.forms.read k c x) := (F.forms.turn k x).apply_symm_apply _
  have h2 : F.forms.turn k x (F.forms.deriv i c x) =
      frameDeriv T.frame i (F.forms.read k c) x + F.forms.form k i x (F.forms.read k c x) :=
    (F.forms.turn k x).apply_symm_apply _
  rw [h1, map_add, h2, add_assoc]
  refine congrArg (_ + ·) ?_
  ext j
  have h3 : (F.twist hb).form k i x (F.forms.read k c x j) = F.form k i x (F.forms.read k c x j) +
      F.turn k x (b i x ((F.turn k x).symm (F.forms.read k c x j))) := rfl
  have h4 : F.forms.read k c x j = ∑ m, T.turn k x j m • F.turn k x (c x m) := rfl
  rw [forms_form_apply, h3, PiLp.add_apply, forms_form_apply, forms_turn_apply, h4]
  simp only [map_sum, map_smul, LinearIsometryEquiv.symm_apply_apply, mapForm_apply]
  abel

omit [FiniteDimensional ℝ V] in
/-- A real form times a parallel skew map. -/
theorem isSkewForm_smul (hJ : IsParallel F F J) (hJ' : ∀ p q, ⟪J p, q⟫ + ⟪p, J q⟫ = 0)
    (ha : (trivial T ℝ).forms.IsSmooth a) : F.IsSkewForm fun i x => a x i • J where
  contMDiffOn k i p := by
    refine ((isSmooth_forms_iff.1 ha k i).smul (contMDiffOn_const (c := J p))).congr fun x hx => ?_
    have h (j : Fin n) : F.turn k x ((a x j • J) ((F.turn k x).symm p)) = a x j • J p := by
      rw [LinearMap.smul_apply, map_smul, hJ.turn hx, LinearIsometryEquiv.apply_symm_apply]
    simp only [h, smul_smul]
    exact Finset.sum_smul.symm
  inner i x p q := by
    simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, ← mul_add, hJ',
      mul_zero]

omit [CompleteSpace E] [FiniteDimensional ℝ V] in
/-- The potential of the connection that differs by a real form times a parallel map. -/
theorem twist_form_apply (hJ : IsParallel F F J) (hb : F.IsSkewForm fun i x => a x i • J)
    {k : T.Index} (hk : x ∈ T.source k) (i : Fin n) (p : V) :
    (F.twist hb).form k i x p = F.form k i x p + a x i • J p := by
  have h : F.turn k x ((a x i • J) ((F.turn k x).symm p)) = a x i • J p := by
    rw [LinearMap.smul_apply, map_smul, hJ.turn hk, LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (F.form k i x p + ·) h

/-- **The curvature of another connection** which differs by a real form times a parallel map. -/
theorem curvatureMap_twist [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (hJ : IsParallel F F J) (ha : (trivial T ℝ).forms.IsSmoothAt a x)
    (hb : F.IsSkewForm fun i x => a x i • J) (i j : Fin n) (p : V) :
    (F.twist hb).curvatureMap i j x p =
      F.curvatureMap i j x p + (trivial T ℝ).extDeriv a i j x • J p := by
  set k := T.index x
  set f : M → V := fun y => (F.turn k y).symm (F.turn k x p)
  have hf : F.IsSmoothAt f x := (contMDiffAt_const (c := F.turn k x p)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => (F.turn k y).apply_symm_apply _)
  have hf' : (F.twist hb).IsSmoothAt f x := hf
  have hfx : f x = p := (F.turn k x).symm_apply_apply p
  have hB : IsParallelPairing F (trivial T ℝ) F ((LinearMap.lsmul ℝ V).flip ∘ₗ J) :=
    ⟨fun hk p c => by simp [hJ.turn hk], fun hk i p c => by simp [hJ.form hk]⟩
  have h1 : (F.twist hb).gradient f = fun y => F.gradient f y +
      mapForm n (((LinearMap.lsmul ℝ V).flip ∘ₗ J) (f y)) (a y) := by
    funext y
    ext i
    simp [deriv_twist]
  have h2 := hf.gradient.isDiffAt
  have h3 : F.forms.IsDiffAt
      (fun y => mapForm n (((LinearMap.lsmul ℝ V).flip ∘ₗ J) (f y)) (a y)) x :=
    hB.forms.isDiffAt hf.isDiffAt ha.isDiffAt
  have h4 := hB.extDeriv hf.isDiffAt ha.isDiffAt (i := i) (j := j)
  rw [← hfx, ← extDeriv_gradient hf', ← extDeriv_gradient hf]
  simp only [extDeriv, forms_deriv_twist_eq, h1] at h4 ⊢
  have h5 (i : Fin n) := deriv_add (F := F.forms) (i := i) h2 h3
  simp only [h5]
  simp only [PiLp.add_apply, PiLp.smul_apply, mapForm_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, LinearMap.lsmul_apply, LinearMap.smul_apply, map_add, map_smul,
    gradient_apply] at h4 ⊢
  linear_combination (norm := module) h4

end FurtherProofs.InstantonKnot.MetricBundle
