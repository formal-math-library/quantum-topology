/-
Primitives of Chern-Weil forms on families of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Bivector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.CurvatureFamily

/-!
# Forms of degree `n - 3` with compact support

On an oriented Riemannian manifold of dimension `n` the forms of degree `n - 3` correspond to the
antisymmetric fields `ζ i j k`, and their exterior derivative corresponds to the divergence.  The
integral of the product with `⟪b ∧ F_B⟫`, for the derivatives `b` of a family `B` of connections, is
a one-form on the parameters.  Its exterior derivative is the integral of the product of the
divergence with `⟪b ∧ c⟫`.

## Main definitions

* `FurtherProofs.InstantonKnot.IsTrivector`: antisymmetric fields with compact support.
* `FurtherProofs.InstantonKnot.QuaternionBundle.trivectorForm`: the one-form.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.fderiv_trivectorForm_sub`: its derivative.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- The field `ζ` is smooth with compact support and antisymmetric in its three indices. -/
structure IsTrivector (T : MetricFrame I M n)
    (ζ : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) : Prop where
  isSmooth : (MetricBundle.trivial T ℝ).forms.forms.forms.IsSmooth ζ
  hasCompactSupport : HasCompactSupport ζ
  swap_left (x : M) (i j k : Fin n) : ζ x j i k = -ζ x i j k
  swap_right (x : M) (i j k : Fin n) : ζ x i k j = -ζ x i j k

namespace IsTrivector

variable {T : MetricFrame I M n} {F : QuaternionBundle T}
  {ζ : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}

/-- Sums against an antisymmetric field. -/
theorem sum_mul_swap_left (hζ : IsTrivector T ζ) (x : M) (u : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ζ x i j k * u j i k = -∑ i, ∑ j, ∑ k, ζ x i j k * u i j k := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib, ← neg_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by rw [hζ.swap_left]

theorem sum_mul_swap_right (hζ : IsTrivector T ζ) (x : M) (u : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ζ x i j k * u i k j = -∑ i, ∑ j, ∑ k, ζ x i j k * u i j k := by
  simp only [← Finset.sum_neg_distrib, ← neg_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hζ.swap_right]

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M]

/-- **Integration by parts.** -/
theorem integral_covExtDeriv (hζ : IsTrivector T ζ) {a c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.forms.IsSmooth a) (hc : F.forms.IsSmooth c) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ∫ x, ∑ i, ∑ j, ∑ k, ζ x i j k *
      (⟪c x i, F.covExtDeriv A a j k x⟫ - ⟪a x i, F.covExtDeriv A c j k x⟫) ∂T.volume =
      -2 * ∫ x, ∑ i, ∑ j, (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x i j *
        ⟪a x i, c x j⟫ ∂T.volume := by
  have hq := F.isParallelPairing_innerForm.flip.forms.flip
  have h := MetricBundle.integral_inner_divergence _ (hq.isSmooth ha hc) hζ.isSmooth
    (.inr hζ.hasCompactSupport)
  have h1 (x : M) : ∑ i, ∑ j, ∑ k, ζ x i j k *
      (⟪c x i, F.covExtDeriv A a j k x⟫ - ⟪a x i, F.covExtDeriv A c j k x⟫) =
      2 * ⟪(MetricBundle.trivial T ℝ).forms.forms.gradient
        (fun x => (mapForm n ∘ₗ (innerForm n ℍ[ℝ]).flip).flip (a x) (c x)) x, ζ x⟫ := by
    have h2 (i j k : Fin n) : (MetricBundle.trivial T ℝ).forms.forms.gradient
        (fun x => (mapForm n ∘ₗ (innerForm n ℍ[ℝ]).flip).flip (a x) (c x)) x i j k =
          ⟪F.forms.deriv i a x j, c x k⟫ + ⟪a x j, F.forms.deriv i c x k⟫ := by
      rw [MetricBundle.gradient_apply, hq.deriv (ha.isDiffAt x) (hc.isDiffAt x)]
      rfl
    have h3 : ⟪(MetricBundle.trivial T ℝ).forms.forms.gradient
        (fun x => (mapForm n ∘ₗ (innerForm n ℍ[ℝ]).flip).flip (a x) (c x)) x, ζ x⟫ =
        ∑ i, ∑ j, ∑ k, ζ x i j k * (⟪F.forms.deriv i a x j, c x k⟫ +
          ⟪a x j, F.forms.deriv i c x k⟫) := by
      simp only [← h2]
      simp [PiLp.inner_apply]
    rw [h3]
    let u (i j k : Fin n) : ℝ := ⟪F.forms.deriv i a x j + ⁅A x i, a x j⁆, c x k⟫
    let v (i j k : Fin n) : ℝ := ⟪a x j, F.forms.deriv i c x k + ⁅A x i, c x k⁆⟫
    have e1 := hζ.sum_mul_swap_left x u
    have e2 := hζ.sum_mul_swap_right x fun i j k => u j i k
    have e3 := hζ.sum_mul_swap_left x fun i j k => u k i j
    have e4 := hζ.sum_mul_swap_right x fun i j k => u k j i
    have f1 := hζ.sum_mul_swap_left x v
    have f2 := hζ.sum_mul_swap_right x fun i j k => v j i k
    have h4 (i j k : Fin n) : ζ x i j k * (⟪c x i, F.covExtDeriv A a j k x⟫ -
        ⟪a x i, F.covExtDeriv A c j k x⟫) = ζ x i j k * u j k i - ζ x i j k * u k j i -
          ζ x i j k * v j i k + ζ x i j k * v k i j := by
      simp only [u, v, QuaternionBundle.covExtDeriv, MetricBundle.extDeriv, inner_sub_right,
        inner_add_right, inner_add_left, real_inner_comm (c x i)]
      ring
    have h5 (i j k : Fin n) : ζ x i j k * (⟪F.forms.deriv i a x j, c x k⟫ +
        ⟪a x j, F.forms.deriv i c x k⟫) = ζ x i j k * u i j k + ζ x i j k * v i j k := by
      simp only [u, v, inner_add_right, inner_add_left, inner_lie_left]
      ring
    simp only [h4, h5, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linear_combination e4 - 2 * e3 + 2 * e2 - 2 * e1 + f2 - 2 * f1
  rw [integral_congr_ae (ae_of_all _ h1), integral_const_mul, ← neg_eq_iff_eq_neg.2 h, mul_neg,
    neg_mul]
  refine congrArg (fun r : ℝ => -(2 * r)) (integral_congr_ae (ae_of_all _ fun x => ?_))
  beta_reduce
  rw [real_inner_comm, inner_eq_sum_mul]
  rfl

end IsTrivector

namespace QuaternionBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M n} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (F : QuaternionBundle T)
  (ζ : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ)
  (B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ])

/-- The one-form on the parameters: the integral of the product of `ζ` with the derivative of the
connection and the curvature. -/
def trivectorForm (p v : P) : ℝ :=
  ∫ x, ∑ i, ∑ j, ∑ k, ζ x i j k *
    ⟪fderiv ℝ (fun q => B q x) p v i, F.curvature (B p) j k x⟫ ∂T.volume

variable {F ζ B} [BoundarylessManifold I M] [T2Space M] {U : Set P} {p : P}

/-- **The derivative of the one-form.** -/
theorem fderiv_trivectorForm_sub [FiniteDimensional ℝ P] [I.Boundaryless] [SigmaCompactSpace M]
    (hζ : IsTrivector T ζ) (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B) (hp : p ∈ U)
    (v w : P) : fderiv ℝ (fun q => F.trivectorForm ζ B q w) p v -
      fderiv ℝ (fun q => F.trivectorForm ζ B q v) p w =
      -2 * ∫ x, ∑ i, ∑ j, (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x i j *
        ⟪fderiv ℝ (fun q => B q x) p v i, fderiv ℝ (fun q => B q x) p w j⟫ ∂T.volume := by
  have hF := isSmoothFamily_curvatureForm hU hB
  have hq := F.isParallelPairing_innerForm.forms.flip.forms.flip
  have h1 (w : P) := hq.isSmoothFamily (hB.fderiv hU w) hF
  have ha (v : P) := (hB.fderiv hU v).isSmooth hp
  have h2 (w : P) : (fun q => F.trivectorForm ζ B q w) = fun q => ∫ x, ⟪ζ x,
      (mapForm n ∘ₗ (mapForm n ∘ₗ innerForm n ℍ[ℝ]).flip).flip (fderiv ℝ (fun q => B q x) q w)
        (F.curvatureForm (B q) x)⟫ ∂T.volume := by
    refine funext fun q => integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [PiLp.inner_apply]
    simp only [inner_eq_sum_mul]
    rfl
  rw [← hζ.integral_covExtDeriv (ha v) (ha w) (B p), h2, h2,
    (h1 w).fderiv_integral_inner hU hζ.isSmooth hζ.hasCompactSupport hp v,
    (h1 v).fderiv_integral_inner hU hζ.isSmooth hζ.hasCompactSupport hp w,
    ← integral_sub (hζ.isSmooth.integrable_inner hζ.hasCompactSupport
      (((h1 w).fderiv hU v).isSmooth hp)) (hζ.isSmooth.integrable_inner hζ.hasCompactSupport
        (((h1 v).fderiv hU w).isSmooth hp))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h3 : fderiv ℝ (fun q => fderiv ℝ (fun q => B q x) q w) p v =
      fderiv ℝ (fun q => fderiv ℝ (fun q => B q x) q v) p w := by
    have h : ContDiffAt ℝ 2 (fun q => B q x) p :=
      ((hB.contDiffOn x).contDiffAt (hU.mem_nhds hp)).of_le ENat.LEInfty.out
    have h4 : DifferentiableAt ℝ (fderiv ℝ fun q => B q x) p :=
      (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h5 (v w : P) : fderiv ℝ (fun q => fderiv ℝ (fun q => B q x) q w) p v =
        fderiv ℝ (fderiv ℝ fun q => B q x) p v w := by
      rw [fderiv_clm_apply h4 (differentiableAt_const w)]
      simp
    rw [h5, h5, (h.isSymmSndFDerivAt (by simp)).eq]
  beta_reduce
  rw [(hB.fderiv hU w).fderiv_pairing hU hF hp, (hB.fderiv hU v).fderiv_pairing hU hF hp, h3,
    ← inner_sub_right, add_sub_add_left_eq_sub, PiLp.inner_apply]
  simp only [inner_eq_sum_mul, ← fderiv_curvatureForm hU hB hp]
  rfl

end QuaternionBundle

end FurtherProofs.InstantonKnot
