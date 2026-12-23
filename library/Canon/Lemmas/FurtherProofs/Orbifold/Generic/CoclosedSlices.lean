/-
The slices of forms in the cokernel of the linearised equation of anti-self-duality, over an
orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.SliceGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothCongr

/-!
# Coclosed slices over orbifolds

A square integrable form orthogonal to the range of the linearised equation of anti-self-duality is
self-dual, so it is a path of one-forms on the slices of a neck or an end.  The first component of
the adjoint equation says that these one-forms are coclosed.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.divergence_timeSlice_add`: the slices are
  coclosed.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (ImaginaryForm imaginaryBracket imaginaryPart imaginarySymbol mapForm symbolMatrix timeSlice
  toForm toForm_imaginaryBracket toForm_imaginaryPart toForm_imaginarySymbol valueSymbol_apply)
open FurtherProofs.PropertyP (FormSpace formBracket_apply_succ)

noncomputable section

namespace FurtherProofs.Orbifold

/-- An imaginary quaternion as the first component of a pair. -/
private def headPair (q : ℍ[ℝ]) : ImaginaryForm 4 := imaginaryPart (WithLp.toLp 2 (Pi.single 0 q))

private theorem toForm_headPair {q : ℍ[ℝ]} (hq : q.re = 0) :
    toForm (headPair q) = WithLp.toLp 2 (Pi.single 0 q) :=
  toForm_imaginaryPart fun i => by
    show (Pi.single (M := fun _ => ℍ[ℝ]) 0 q i).re = 0
    by_cases h : i = 0
    · rw [h, Pi.single_eq_same, hq]
    · rw [Pi.single_eq_of_ne h, Quaternion.re_zero]

/-- The first component of the adjoint of the symbol. -/
private theorem inner_adjoint_imaginarySymbol (i : Fin 4) (d : ImaginaryForm 4) {q : ℍ[ℝ]}
    (hq : q.re = 0) : ⟪ContinuousLinearMap.adjoint (imaginarySymbol i) d, headPair q⟫ =
      if i = 0 then ⟪toForm d 0, q⟫ else -⟪toForm d i, q⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_left, ← toForm.inner_map_map, toForm_imaginarySymbol,
    toForm_headPair hq, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [valueSymbol_apply, Pi.single_apply]
  fin_cases i <;> simp [symbolMatrix]

/-- The first component of the adjoint of the bracket. -/
private theorem inner_adjoint_imaginaryBracket {a : FormSpace} (ha : ∀ i, (a i).re = 0)
    {b : ImaginaryForm 4} (hb : toForm b 0 = 0) {q : ℍ[ℝ]} (hq : q.re = 0) :
    ⟪ContinuousLinearMap.adjoint (imaginaryBracket (imaginaryPart a)) b, headPair q⟫ =
      ⟪∑ i : Fin 3, ⁅a i.succ, toForm b i.succ⁆, q⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_left, ← toForm.inner_map_map, toForm_imaginaryBracket,
    toForm_headPair hq, toForm_imaginaryPart ha, PiLp.inner_apply, Fin.sum_univ_succ, hb,
    inner_zero_left, zero_add, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (p : ℍ[ℝ]) : ⁅p, (0 : ℍ[ℝ])⁆ = 0 := by rw [Ring.lie_def, mul_zero, zero_mul, sub_zero]
  rw [formBracket_apply_succ, PropertyP.inner_lie_left (ha i.succ), ← inner_neg_right]
  simp [PropertyP.selfDual, h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : M → FormSpace} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] [J.Boundaryless] {T' : MetricFrame J N 3}
  {G : QuaternionBundle T'} {j : OpenPartialHomeomorph (ℝ × N) M} {w : M → ImaginaryForm 4}
  (hj : G.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
include hj

/-- The covariant derivatives of self-dual forms on a neck are those of one-forms on the
cylinder. -/
private theorem toForm_deriv_apply (hw : F.imaginaryValues.IsSmooth w) {p : ℝ × N}
    (hp : p ∈ j.source) (i : Fin 4) : toForm (F.imaginaryValues.deriv i w (j p)) =
      G.toMetricBundle.cylinder.forms.deriv i (fun p => toForm (w (j p))) p := by
  have h1 := QuaternionBundle.isParallel_toForm_values.isSmooth hw
  rw [← G.toMetricBundle.cylinder_values]
  exact (QuaternionBundle.isParallel_toForm_values.deriv (hw.isDiffAt _) i).symm.trans
    (hj.values.deriv_comp hp (h1.isDiffAt _) i).symm

/-- The adjoint equation, paired with a quaternion. -/
private theorem inner_divergence_slice_add (hA : F.IsConnection A)
    (hw' : F.imaginaryValues.IsSmooth w) (h0 : ∀ x, toForm (w x) 0 = 0) {t : ℝ} {y : N}
    (hp : (t, y) ∈ j.source) {v : ImaginaryForm 4} (hv : toForm v 0 = 0)
    (h : ∑ i, ContinuousLinearMap.adjoint (imaginarySymbol i)
        (F.imaginaryValues.deriv i w (j (t, y))) =
      ContinuousLinearMap.adjoint (imaginaryBracket (imaginaryPart (A (j (t, y)))))
        (w (j (t, y))) + v) {q : ℍ[ℝ]} (hq : q.re = 0) :
    ⟪G.divergence (timeSlice (fun p => toForm (w (j p))) t) y +
      ∑ i, ⁅timeSlice (A ∘ j) t y i, timeSlice (fun p => toForm (w (j p))) t y i⁆, q⟫ = 0 := by
  set a : ℝ × N → FormSpace := fun p => toForm (w (j p))
  have ha : G.toMetricBundle.cylinder.forms.IsDiffAt a (t, y) := by
    have h1 : F.values.IsSmooth fun x => toForm (w x) :=
      QuaternionBundle.isParallel_toForm_values.isSmooth hw'
    rw [← G.toMetricBundle.cylinder_values]
    exact (hj.values.isDiffAt_comp_iff (f := fun x => toForm (w x)) hp).2 (h1.isDiffAt _)
  have h1 := congrArg (fun p => ⟪p, headPair q⟫) h
  simp only [sum_inner, inner_add_left, inner_adjoint_imaginarySymbol _ _ hq,
    inner_adjoint_imaginaryBracket (hA.2 _) (h0 _) hq, toForm_deriv_apply hj hw' hp] at h1
  have h2 : ⟪v, headPair q⟫ = 0 := by
    rw [← toForm.inner_map_map, toForm_headPair hq, PiLp.inner_apply, Fin.sum_univ_four]
    simp [hv]
  have h3 : (fun p => a p 0) = 0 := funext fun p => h0 _
  have h4 : G.toMetricBundle.cylinder.forms.deriv 0 a (t, y) 0 = 0 := by
    rw [MetricBundle.deriv_forms_cylinder_left ha, h3]
    exact MetricBundle.deriv_eq_zero_of_notMem_tsupport 0 (by simp)
  have h5 := MetricBundle.divergence_cylinder ha
  have h6 : deriv (fun s => a (s, y) 0) t = 0 := by
    rw [show (fun s => a (s, y) 0) = fun _ => 0 from funext fun s => h0 _]
    exact deriv_const _ _
  rw [MetricBundle.divergence, Fin.sum_univ_succ, h4, zero_add, h6, zero_add] at h5
  rw [Fin.sum_univ_succ, if_pos rfl, h4, h2, inner_zero_left, zero_add, add_zero] at h1
  simp only [Fin.succ_ne_zero, if_false, Finset.sum_neg_distrib, ← sum_inner] at h1
  rw [h5] at h1
  rw [inner_add_left]
  exact (congrArg (_ + ·) h1.symm).trans (add_neg_cancel _)

omit hj [I.Boundaryless] in
/-- The divergence of an imaginary form is imaginary. -/
private theorem re_divergence {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : F.IsConnection b) (x : M) :
    (F.divergence b x).re = 0 := by
  have h1 := F.isParallel_im.divergence (hb.1.isDiffAt x)
  have h2 : (fun y => mapForm n (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (b y)) = b := by
    funext y
    ext i : 1
    exact (Quaternion.sub_re_self (b y i)).symm.trans (by simp [hb.2 y i])
  rw [← h2, h1]
  rfl

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]

/-- **The slices of self-dual forms in the cokernel** of the linearised equation are coclosed. -/
theorem QuaternionBundle.divergence_timeSlice_add (hA : F.IsConnection A)
    (hw : F.imaginaryForms.IsSmooth w) (hw' : F.imaginaryValues.IsSmooth w)
    (h0 : ∀ x, toForm (w x) 0 = 0) {t : ℝ} (ht : ∀ y, (t, y) ∈ j.source)
    (h : ∀ᵐ y ∂T'.volume, ∃ v : ImaginaryForm 4, toForm v 0 = 0 ∧
      ∑ i, ContinuousLinearMap.adjoint (imaginarySymbol i)
        (F.imaginaryValues.deriv i w (j (t, y))) =
      ContinuousLinearMap.adjoint (imaginaryBracket (imaginaryPart (A (j (t, y)))))
        (w (j (t, y))) + v) (y : N) :
    G.divergence (timeSlice (fun p => toForm (w (j p))) t) y +
      ∑ i, ⁅timeSlice (A ∘ j) t y i, timeSlice (fun p => toForm (w (j p))) t y i⁆ = 0 := by
  have hB : G.IsConnection (timeSlice (A ∘ j) t) := isConnection_slice hj ht hA
  have hc : G.IsConnection (timeSlice (fun p => toForm (w (j p))) t) :=
    isConnection_slice hj ht (a := fun x => toForm (w x)) (isConnection_toForm hw)
  have hc' : (G.recentre hB.1).IsConnection (timeSlice (fun p => toForm (w (j p))) t) :=
    ⟨(isSmooth_forms_recentre hB.1).2 hc.1, hc.2⟩
  have h1 : (G.recentre hB.1).IsSmooth ((G.recentre hB.1).divergence _) :=
    (G.recentre hB.1).isParallel_traceForm.isSmooth (MetricBundle.isSmooth_gradient hc'.1)
  have h2 : (fun y => ‖(G.recentre hB.1).divergence (timeSlice (fun p => toForm (w (j p))) t) y‖)
      =ᵐ[T'.volume] fun _ => 0 := by
    filter_upwards [h] with y ⟨v, hv, hy⟩
    have h3 := re_divergence hc' y
    rw [QuaternionBundle.divergence_recentre] at h3 ⊢
    rw [norm_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    exact inner_divergence_slice_add hj hA hw' h0 (ht y) hv hy h3
  rw [← QuaternionBundle.divergence_recentre hB.1]
  exact norm_eq_zero.1 (congrFun ((h1.continuous_norm.ae_eq_iff_eq _ continuous_const).1 h2) y)

end FurtherProofs.Orbifold
