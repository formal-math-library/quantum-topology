/-
The covariant divergence of one-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Restrict
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.CurvatureFamily

/-!
# The covariant divergence

The divergence of one-forms with respect to a connection `A` of a bundle of quaternion algebras, the
rules of Leibniz for it and for the covariant derivative, and the derivatives in the parameters of
smooth families.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.covDivergence`: the covariant divergence.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.covForm_lie`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.covDivergence_lie`: the rules of Leibniz.
* `FurtherProofs.InstantonKnot.QuaternionBundle.fderiv_covForm`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.fderiv_covDivergence`: derivatives in parameters.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- The covariant divergence of the one-form `a`. -/
def covDivergence (F : QuaternionBundle T) (A a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) :
    ℍ[ℝ] :=
  F.divergence a x + ∑ i, ⁅A x i, a x i⁆

variable {F : QuaternionBundle T} {A a b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f g : M → ℍ[ℝ]}
  {x : M}

theorem covDivergence_add (ha : F.forms.IsDiffAt a x) (hb : F.forms.IsDiffAt b x) :
    F.covDivergence A (a + b) x = F.covDivergence A a x + F.covDivergence A b x := by
  have h (i : Fin n) : F.forms.deriv i (a + b) x = F.forms.deriv i a x + F.forms.deriv i b x :=
    F.forms.deriv_add ha hb
  simp only [covDivergence, MetricBundle.divergence, h, ← Finset.sum_add_distrib, Ring.lie_def,
    Pi.add_apply, PiLp.add_apply]
  exact Finset.sum_congr rfl fun i _ => by noncomm_ring

theorem covDivergence_sub (ha : F.forms.IsDiffAt a x) (hb : F.forms.IsDiffAt b x) :
    F.covDivergence A (a - b) x = F.covDivergence A a x - F.covDivergence A b x := by
  have h (i : Fin n) : F.forms.deriv i (a - b) x = F.forms.deriv i a x - F.forms.deriv i b x :=
    F.forms.deriv_sub ha hb
  simp only [covDivergence, MetricBundle.divergence, h, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Ring.lie_def, Pi.sub_apply, PiLp.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by noncomm_ring

theorem covDivergence_smul (ha : F.forms.IsDiffAt a x) (c : ℝ) :
    F.covDivergence A (c • a) x = c • F.covDivergence A a x := by
  have h (i : Fin n) : F.forms.deriv i (c • a) x = c • F.forms.deriv i a x :=
    F.forms.deriv_const_smul ha c
  simp only [covDivergence, MetricBundle.divergence, h, ← Finset.sum_add_distrib, Ring.lie_def,
    Pi.smul_apply, PiLp.smul_apply, Finset.smul_sum, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    ← smul_add]

theorem covExtDeriv_smul (ha : F.forms.IsDiffAt a x) (c : ℝ) (i j : Fin n) :
    F.covExtDeriv A (c • a) i j x = c • F.covExtDeriv A a i j x := by
  have h (i : Fin n) : F.forms.deriv i (c • a) x = c • F.forms.deriv i a x :=
    F.forms.deriv_const_smul ha c
  simp only [covExtDeriv, MetricBundle.extDeriv, h, Ring.lie_def, Pi.smul_apply, PiLp.smul_apply,
    mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]

/-- The covariant divergence of an imaginary form is imaginary. -/
theorem re_covDivergence (ha : F.forms.IsDiffAt a x) (h0 : ∀ x i, (a x i).re = 0) :
    (F.covDivergence A a x).re = 0 := by
  have h1 : (fun y => mapForm n (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (a y)) = a :=
    funext fun y => PiLp.ext fun i => by
      show (a y i).im = a y i
      ext <;> simp [h0 y i]
  have h2 := F.isParallel_im.divergence ha
  rw [h1] at h2
  have h3 (p q : ℍ[ℝ]) : ⁅p, q⁆ ∈ imaginary := by
    show (p * q - q * p).re = 0
    rw [Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul]
    ring
  have h4 : F.divergence a x ∈ imaginary :=
    (congrArg (fun q : ℍ[ℝ] => q.re) h2).trans (Quaternion.re_im _)
  exact add_mem h4 (sum_mem fun i _ => h3 _ _)

omit [FiniteDimensional ℝ E] in
/-- **The Leibniz rule for the covariant derivative of a bracket.** -/
theorem covForm_lie (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) (i : Fin n) :
    F.covForm A (fun y => ⁅f y, g y⁆) x i =
      ⁅F.covForm A f x i, g x⁆ + ⁅f x, F.covForm A g x i⁆ := by
  rw [covForm_apply, deriv_lie hf hg, covForm_apply, covForm_apply]
  simp only [Ring.lie_def]
  noncomm_ring

/-- **The Leibniz rule for the covariant divergence of a bracket.** -/
theorem covDivergence_lie (hf : F.IsDiffAt f x) (ha : F.forms.IsDiffAt a x) :
    F.covDivergence A (fun y => WithLp.toLp 2 fun i => ⁅f y, a y i⁆) x =
      ∑ i, ⁅F.covForm A f x i, a x i⁆ + ⁅f x, F.covDivergence A a x⁆ := by
  have h1 := F.isParallelPairing_mul.forms
  have h2 := F.isParallelPairing_mul.flip.forms
  have h (i j : Fin n) : F.forms.deriv i (fun y => WithLp.toLp 2 fun i => ⁅f y, a y i⁆) x j =
      ⁅F.deriv i f x, a x j⁆ + ⁅f x, F.forms.deriv i a x j⁆ := by
    refine (congrArg (fun b : PiLp 2 fun _ : Fin n => ℍ[ℝ] => b j) ((F.forms.deriv_sub
      (h1.isDiffAt hf ha) (h2.isDiffAt hf ha)).trans (congrArg₂ (· - ·) (h1.deriv hf ha i)
        (h2.deriv hf ha i)))).trans ?_
    show F.deriv i f x * a x j + f x * F.forms.deriv i a x j -
      (a x j * F.deriv i f x + F.forms.deriv i a x j * f x) = _
    rw [Ring.lie_def, Ring.lie_def]
    abel
  have h1 : F.divergence (fun y => WithLp.toLp 2 fun i => ⁅f y, a y i⁆) x =
      ∑ i, ⁅F.deriv i f x, a x i⁆ + ⁅f x, F.divergence a x⁆ := by
    simp only [MetricBundle.divergence, h]
    simp only [Finset.sum_add_distrib, Ring.lie_def, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_sub_distrib]
  rw [covDivergence, h1, covDivergence]
  simp only [covForm_apply, Ring.lie_def, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, sub_mul, mul_assoc]
  abel

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {p : P}
  {B a : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : P → M → ℍ[ℝ]}

/-- The covariant derivatives of a smooth family of sections. -/
theorem isSmoothFamily_covForm (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hf : F.IsSmoothFamily U f) :
    F.forms.IsSmoothFamily U fun p => F.covForm (B p) (f p) := by
  have h := (hf.gradient hU).add ((F.isParallelPairing_mul.flip.forms.isSmoothFamily hf hB).sub
    (F.isParallelPairing_mul.forms.isSmoothFamily hf hB))
  exact h

/-- The covariant divergences of a smooth family of forms. -/
theorem isSmoothFamily_covDivergence (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (ha : F.forms.IsSmoothFamily U a) :
    F.IsSmoothFamily U fun p => F.covDivergence (B p) (a p) := by
  have hm := F.isParallelPairing_mul.forms.flip.forms.flip
  refine ((F.isParallel_traceForm.isSmoothFamily (ha.gradient hU)).add
    ((F.isParallel_traceForm.isSmoothFamily (hm.isSmoothFamily hB ha)).sub
      (F.isParallel_traceForm.isSmoothFamily (hm.isSmoothFamily ha hB)))).congr fun p hp x => ?_
  show F.divergence (a p) x + ∑ i, ⁅B p x i, a p x i⁆ =
    F.divergence (a p) x + (∑ i, B p x i * a p x i - ∑ i, a p x i * B p x i)
  simp only [Ring.lie_def, Finset.sum_sub_distrib]

/-- The covariant divergence of a smooth form is smooth. -/
theorem isSmooth_covDivergence {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsSmooth A)
    (ha : F.forms.IsSmooth a) : F.IsSmooth (F.covDivergence A a) :=
  (isSmoothFamily_covDivergence (P := ℝ) isOpen_univ hA.isSmoothFamily ha.isSmoothFamily).isSmooth
    (mem_univ 0)

/-- The components of a smooth family of forms are differentiable in the parameters. -/
private theorem hasFDerivAt_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {G : MetricBundle T V} {b : P → M → PiLp 2 fun _ : Fin n => V}
    (hU : IsOpen U) (hb : G.forms.IsSmoothFamily U b) (hp : p ∈ U) (x : M) (i : Fin n) :
    HasFDerivAt (fun q => b q x i)
      ((PiLp.proj 2 (fun _ : Fin n => V) i).comp (fderiv ℝ (fun q => b q x) p)) p :=
  (PiLp.proj 2 (fun _ : Fin n => V) i : _ →L[ℝ] V).hasFDerivAt.comp p
    (((hb.contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt

variable [I.Boundaryless]

/-- **The derivative of a covariant derivative** in the parameters. -/
theorem fderiv_covForm (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B) (hf : F.IsSmoothFamily U f)
    (hp : p ∈ U) (v : P) (x : M) (i : Fin n) :
    fderiv ℝ (fun q => F.covForm (B q) (f q) x) p v i =
      F.covForm (B p) (fun y => fderiv ℝ (fun q => f q y) p v) x i +
        ⁅fderiv ℝ (fun q => B q x) p v i, f p x⁆ := by
  refine (congrArg (· v) (hasFDerivAt_apply hU (isSmoothFamily_covForm hU hB hf) hp x
    i).fderiv).symm.trans ?_
  have h1 := (hasFDerivAt_apply hU (hf.gradient hU) hp x i).differentiableAt.hasFDerivAt
  have h2 := (((hf.contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt
  have h3 := hasFDerivAt_apply hU hB hp x i
  have h4 : fderiv ℝ (fun q => F.gradient (f q) x i) p v =
      F.deriv i (fun y => fderiv ℝ (fun q => f q y) p v) x := hf.fderiv_deriv hU hp v i x
  have h : HasFDerivAt (fun q => F.covForm (B q) (f q) x i) _ p :=
    h1.add ((h3.mul' h2).sub (h2.mul' h3))
  refine (congrArg (· v) h.fderiv).trans ?_
  simp only [_root_.add_apply, _root_.sub_apply, h4, covForm_apply, Ring.lie_def,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  abel

/-- **The derivative of a covariant divergence** in the parameters. -/
theorem fderiv_covDivergence (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (ha : F.forms.IsSmoothFamily U a) (hp : p ∈ U) (v : P) (x : M) :
    fderiv ℝ (fun q => F.covDivergence (B q) (a q) x) p v =
      F.covDivergence (B p) (fun y => fderiv ℝ (fun q => a q y) p v) x +
        ∑ i, ⁅fderiv ℝ (fun q => B q x) p v i, a p x i⁆ := by
  have h1 (i : Fin n) : HasFDerivAt (fun q => F.forms.gradient (a q) x i i)
      ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i).comp
        (fderiv ℝ (fun q => F.forms.gradient (a q) x i) p)) p :=
    (PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i : _ →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp p
      (hasFDerivAt_apply hU (ha.gradient hU) hp x i).differentiableAt.hasFDerivAt
  have h2 (i : Fin n) := hasFDerivAt_apply hU hB hp x i
  have h3 (i : Fin n) := hasFDerivAt_apply hU ha hp x i
  have h4 (i : Fin n) : fderiv ℝ (fun q => F.forms.gradient (a q) x i) p v =
      F.forms.deriv i (fun y => fderiv ℝ (fun q => a q y) p v) x := ha.fderiv_deriv hU hp v i x
  have h : HasFDerivAt (fun q => F.covDivergence (B q) (a q) x) _ p :=
    (HasFDerivAt.fun_sum fun i _ => h1 i).add (HasFDerivAt.fun_sum fun i _ =>
      ((h2 i).mul' (h3 i)).sub ((h3 i).mul' (h2 i)))
  rw [h.fderiv]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.sum_apply, h4, covDivergence,
    MetricBundle.divergence, Ring.lie_def, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

end FurtherProofs.InstantonKnot.QuaternionBundle
