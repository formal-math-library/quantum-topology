/-
The identity of Bianchi in any dimension.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Riemann
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.CurvatureFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Bianchi

/-!
# The identity of Bianchi

The cyclic sums of the covariant derivatives of the curvature are zero.  This is proved for the
reference connection of a bundle; every connection can be made the reference connection.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.deriv_curvatureForm_add`: the identity of Bianchi.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {n : ℕ} {T : MetricFrame I M n}

/-- The derivative of the curvature in a gauge. -/
private theorem forms_read_gradient_curvatureForm (F : QuaternionBundle T) {k : T.Index}
    (x : T.piece k) (i j l : Fin n) :
    F.forms.forms.forms.read k (F.forms.forms.gradient (F.curvatureForm 0)) x i j l =
      frameDeriv (T.gaugeFrame k) i (PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
        (F.localForm k 0) j l) x +
      ⁅F.localForm k 0 i x, PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
        (F.localForm k 0) j l x⁆ -
      ∑ m, T.leviCivita k i l m x • PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
        (F.localForm k 0) j m x -
      ∑ m, T.leviCivita k i j m x • PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
        (F.localForm k 0) m l x := by
  have h0 : F.forms.IsSmooth 0 := MetricBundle.isSmooth_zero
  have hW : F.forms.forms.IsSmooth (F.curvatureForm 0) := isSmooth_curvatureForm h0
  have hr (y : T.piece k) (j l : Fin n) := forms_read_curvatureForm y (h0.isDiffAt y) j l
  have hd : MDifferentiableAt I 𝓘(ℝ, PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ])
      (F.forms.forms.read k (F.curvatureForm 0)) x :=
    (MetricBundle.isDiffAt_iff x.2).1 (hW.isDiffAt _)
  have h1 : frameDeriv (T.gauge k) i (F.forms.forms.read k (F.curvatureForm 0)) x j l =
      frameDeriv (T.gaugeFrame k) i (PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
        (F.localForm k 0) j l) x := by
    let L : (PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
      (PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) l : _ →L[ℝ] ℍ[ℝ]) ∘L
        PiLp.proj 2 (fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ]) j
    have h2 := frameDeriv_clm_apply (T.gauge k) i L hd
    refine h2.symm.trans ?_
    rw [← MetricFrame.frameDeriv_gaugeFrame_eq (f := fun y => L (F.forms.forms.read k
      (F.curvatureForm 0) y)) (L.differentiableAt.comp_mdifferentiableAt hd)]
    exact congrArg (fun f => frameDeriv (T.gaugeFrame k) i f x) (funext fun y => hr y j l)
  have h2 (v : ℍ[ℝ]) : F.gaugeForm k i x v = ⁅F.localForm k 0 i x, v⁆ := by
    simp only [MetricBundle.gaugeForm_apply, F.form_apply, localForm, Ring.lie_def, smul_sub,
      Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    simp
  rw [MetricBundle.forms_read_gradient x.2 (hW.isDiffAt _)]
  simp only [PiLp.add_apply, h1, MetricBundle.forms_gaugeForm_apply, PiLp.sub_apply, hr]
  simp [hr, h2]
  abel

omit [BoundarylessManifold I M] in
/-- Cyclic sums in a gauge. -/
private theorem cyclic_sum_eq_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (F : MetricBundle T V) {k : T.Index} {x : M} (hk : x ∈ T.source k)
    {D : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V}
    (h : ∀ i j l, F.forms.forms.forms.turn k x D i j l + F.forms.forms.forms.turn k x D j l i +
      F.forms.forms.forms.turn k x D l i j = 0) (i j l : Fin n) :
    D i j l + D j l i + D l i j = 0 := by
  let C : (PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V) →ₗ[ℝ]
    PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V :=
      swapForm ∘ₗ mapForm n swapForm
  have hC (D) : F.forms.forms.forms.turn k x (C D) = C (F.forms.forms.forms.turn k x D) :=
    (F.forms.isParallel_swapForm.comp F.isParallel_swapForm.forms).turn hk D
  have h1 : D + C D + C (C D) = 0 := by
    apply (F.forms.forms.forms.turn k x).injective
    rw [map_zero, map_add, map_add, hC, hC, hC]
    exact PiLp.ext fun i => PiLp.ext fun j => PiLp.ext fun l => h i j l
  exact congrArg (fun b : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V
    => b i j l) h1

/-- **The identity of Bianchi** for the reference connection. -/
theorem deriv_curvatureForm_add (F : QuaternionBundle T) (i j l : Fin n) (x : M) :
    F.forms.forms.deriv i (F.curvatureForm 0) x j l +
      F.forms.forms.deriv j (F.curvatureForm 0) x l i +
        F.forms.forms.deriv l (F.curvatureForm 0) x i j = 0 := by
  let k := T.index x
  let y : T.piece k := ⟨x, T.mem_source_index x⟩
  refine cyclic_sum_eq_zero F.toMetricBundle y.2 (D := F.forms.forms.gradient (F.curvatureForm 0) x)
    (fun i j l => ?_) i j l
  have hr := forms_read_gradient_curvatureForm F y
  have hb := PropertyP.bianchi (T.isLocalFrameOn_gaugeFrame k) (A := F.localForm k 0)
    (fun i x => isSmoothAt_forms_iff.1 ((MetricBundle.isSmooth_zero (F := F.forms)).isSmoothAt x) i)
      i j l y
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hr i j l) (hr j l i)) (hr l i j)).trans ?_
  simp only [T.structureFunction_gaugeFrame, ← T.leviCivita_sub k, sub_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib] at hb
  have hs (i j l : Fin n) : ∑ m, T.leviCivita k i l m x • PropertyP.curvature
      (T.isLocalFrameOn_gaugeFrame k) (F.localForm k 0) j m y = -∑ m, T.leviCivita k i l m x •
        PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k 0) m j y := by
    simp only [← Finset.sum_neg_distrib, ← smul_neg, ← PropertyP.curvature_neg]
  rw [hs i j l, hs j l i, hs l i j]
  linear_combination (norm := abel) hb

end FurtherProofs.InstantonKnot.QuaternionBundle

end
