/-
The exterior derivative of the slant product of the universal form with any form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.MixedCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointForm

/-!
# The slant product of the universal form with any form

On an oriented Riemannian manifold of dimension `n` the forms of degree `n - 2` correspond to the
antisymmetric fields `β i j`, and their exterior derivative corresponds to the divergence.  The
slant product of the universal form with such a form is a two-form on the parameters of a family of
connections.  Its exterior derivative is the slant product with the divergence.

## Main definition

* `FurtherProofs.InstantonKnot.IsBivector`: antisymmetric fields with compact support.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.contDiffOn_slantForm`: the two-form is smooth.
* `FurtherProofs.InstantonKnot.QuaternionBundle.fderiv_slantForm`: its exterior derivative.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- The antisymmetric field `β` is smooth with compact support. -/
structure IsBivector (T : MetricFrame I M n)
    (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) : Prop where
  isSmooth : (MetricBundle.trivial T ℝ).forms.forms.IsSmooth β
  hasCompactSupport : HasCompactSupport β
  swap (x : M) (i j : Fin n) : β x j i = -β x i j

variable {T : MetricFrame I M n} {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
  {F : QuaternionBundle T}

theorem IsClosedBivector.isBivector (hβ : IsClosedBivector T β) : IsBivector T β :=
  ⟨hβ.isSmooth, hβ.hasCompactSupport, hβ.swap⟩

namespace IsBivector

/-- Symmetric sums against an antisymmetric field. -/
theorem sum_mul_swap (hβ : IsBivector T β) (x : M) (u : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, β x i j * (u i j + u j i) = 0 := by
  have h : ∑ i, ∑ j, β x i j * u j i = -∑ i, ∑ j, β x i j * u i j := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib, ← neg_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hβ.swap]
  simp only [mul_add, Finset.sum_add_distrib, h, add_neg_cancel]

/-- The product with the derivative of `⟪θ, a⟫`. -/
theorem sum_mul_deriv (hβ : IsBivector T β) {θ : M → ℍ[ℝ]} (hθ : F.IsSmooth θ)
    {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : F.forms.IsSmooth a)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) :
    2 * ∑ i, ∑ j, β x i j * (MetricBundle.trivial T ℝ).forms.deriv i
      (fun y => innerForm n ℍ[ℝ] (θ y) (a y)) x j =
    ∑ i, ∑ j, β x i j * (⟪θ x, F.covExtDeriv A a i j x⟫ + 2 * ⟪F.covForm A θ x i, a x j⟫) := by
  have h1 (i j : Fin n) : (MetricBundle.trivial T ℝ).forms.deriv i
      (fun y => innerForm n ℍ[ℝ] (θ y) (a y)) x j =
        ⟪F.deriv i θ x, a x j⟫ + ⟪θ x, F.forms.deriv i a x j⟫ := by
    rw [F.isParallelPairing_innerForm.deriv (hθ.isDiffAt x) (ha.isDiffAt x)]
    rfl
  have h2 := hβ.sum_mul_swap x fun i j => ⟪θ x, F.forms.deriv i a x j + ⁅A x i, a x j⁆⟫
  have h3 (i j : Fin n) : β x i j * (⟪θ x, F.covExtDeriv A a i j x⟫ +
      2 * ⟪F.covForm A θ x i, a x j⟫) =
      2 * (β x i j * (⟪F.deriv i θ x, a x j⟫ + ⟪θ x, F.forms.deriv i a x j⟫)) -
      β x i j * (⟪θ x, F.forms.deriv i a x j + ⁅A x i, a x j⁆⟫ +
        ⟪θ x, F.forms.deriv j a x i + ⁅A x j, a x i⁆⟫) := by
    have h4 := inner_lie_left (A x i) (θ x) (a x j)
    simp only [QuaternionBundle.covExtDeriv, QuaternionBundle.covForm_apply, MetricBundle.extDeriv,
      inner_sub_right, inner_add_right, inner_add_left, h4]
    ring
  simp only [h3, Finset.sum_sub_distrib, h2, ← Finset.mul_sum, h1, sub_zero]

end IsBivector

namespace QuaternionBundle

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {Θ : P → M → P →L[ℝ] ℍ[ℝ]} {U : Set P} {p : P}
  [I.Boundaryless]

/-- The identity of Bianchi for one direction of the parameters and two of the manifold. -/
private theorem covExtDeriv_mixedCurvature (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hΘ : ∀ v, F.IsSmoothFamily U fun p x => Θ p x v) (hp : p ∈ U) (v : P) (i j : Fin n) (x : M) :
    F.covExtDeriv (B p) (F.mixedCurvature B Θ p v) i j x =
      fderiv ℝ (fun q => F.curvatureForm (B q) x) p v i j + ⁅Θ p x v, F.curvature (B p) i j x⁆ := by
  have h1 := ((hB.fderiv hU v).isSmooth hp).isDiffAt x
  have h2 := (isSmooth_covForm (hB.isSmooth hp) ((hΘ v).isSmooth hp)).isDiffAt x
  have h3 (k : Fin n) : F.forms.deriv k (F.mixedCurvature B Θ p v) x = _ :=
    MetricBundle.deriv_sub h1 h2
  have h4 := covExtDeriv_covForm ((hB.isSmooth hp).isDiffAt x)
    (((hΘ v).isSmooth hp).isSmoothAt x) i j
  rw [fderiv_curvatureForm hU hB hp]
  simp only [covExtDeriv, MetricBundle.extDeriv, h3, mixedCurvature, PiLp.sub_apply,
    Ring.lie_def] at h4 ⊢
  linear_combination (norm := noncomm_ring) -h4

variable (F B Θ) in
/-- The integrand of the two-form. -/
private def slantIntegrand (v w p : P) (x : M) :
    PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ :=
  (mapForm n ∘ₗ innerForm n ℍ[ℝ]) (localCurvature (fun q => Θ q x) univ p v w)
      (F.curvatureForm (B p) x) -
    (2 : ℝ) • (mapForm n ∘ₗ (innerForm n ℍ[ℝ]).flip)
      (F.mixedCurvature B Θ p w x) (F.mixedCurvature B Θ p v x)

variable [FiniteDimensional ℝ P]

private theorem isSmoothFamily_slantIntegrand (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hΘ : ∀ v, F.IsSmoothFamily U fun p x => Θ p x v) (v w : P) :
    (MetricBundle.trivial T ℝ).forms.forms.IsSmoothFamily U (F.slantIntegrand B Θ v w) := by
  have hm := isSmoothFamily_mixedCurvature hU hB hΘ
  exact (F.isParallelPairing_innerForm.forms.isSmoothFamily
    (isSmoothFamily_localCurvature hU hΘ v w) (isSmoothFamily_curvatureForm hU hB)).sub
      ((F.isParallelPairing_innerForm.flip.forms.isSmoothFamily (hm w) (hm v)).const_smul 2)

/-- The derivative of the integrand. -/
private theorem fderiv_slantIntegrand (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hΘ : ∀ v, F.IsSmoothFamily U fun p x => Θ p x v) (hp : p ∈ U) (u v w : P) (x : M)
    (i j : Fin n) : fderiv ℝ (fun q => F.slantIntegrand B Θ v w q x) p u i j =
      ⟪fderiv ℝ (fun p => localCurvature (fun q => Θ q x) univ p v w) p u,
          F.curvature (B p) i j x⟫ +
        ⟪localCurvature (fun q => Θ q x) univ p v w,
          fderiv ℝ (fun q => F.curvatureForm (B q) x) p u i j⟫ -
        2 * (⟪F.mixedCurvature B Θ p v x i, fderiv ℝ (fun q => F.mixedCurvature B Θ q w x) p u j⟫ +
          ⟪fderiv ℝ (fun q => F.mixedCurvature B Θ q v x) p u i,
            F.mixedCurvature B Θ p w x j⟫) := by
  have hm := isSmoothFamily_mixedCurvature hU hB hΘ
  have hK := isSmoothFamily_localCurvature hU hΘ v w
  have hF := isSmoothFamily_curvatureForm hU hB
  have h1 := (((F.isParallelPairing_innerForm.forms.isSmoothFamily hK hF).contDiffOn x).contDiffAt
    (hU.mem_nhds hp)).differentiableAt (by simp)
  have h2 := (((F.isParallelPairing_innerForm.flip.forms.isSmoothFamily (hm w) (hm v)).contDiffOn
    x).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have h3 : fderiv ℝ (fun q => F.slantIntegrand B Θ v w q x) p u = _ :=
    congrArg (· u) (h1.hasFDerivAt.sub (h2.hasFDerivAt.const_smul (2 : ℝ))).fderiv
  rw [h3, sub_apply, smul_apply, hK.fderiv_pairing hU hF hp, (hm w).fderiv_pairing hU (hm v) hp]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [I.Boundaryless] [FiniteDimensional ℝ P] in
private theorem slantForm_eq_integral (p v w : P) : F.slantForm β B Θ p v w =
    ∫ x, ⟪β x, F.slantIntegrand B Θ v w p x⟫ ∂T.volume := by
  simp only [inner_eq_sum_mul]
  rfl

variable [T2Space M] (hβ : IsBivector T β) (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
  (hΘ : ∀ v, F.IsSmoothFamily U fun p x => Θ p x v)
include hβ hU hB hΘ

/-- The two-form is smooth. -/
theorem contDiffOn_slantForm (v w : P) :
    ContDiffOn ℝ ∞ (fun p => F.slantForm β B Θ p v w) U := by
  simp only [slantForm_eq_integral]
  exact (isSmoothFamily_slantIntegrand hU hB hΘ v w).contDiffOn_integral_inner hU hβ.isSmooth
    hβ.hasCompactSupport

variable [SigmaCompactSpace M]

/-- **The exterior derivative of the two-form.** -/
theorem fderiv_slantForm (hp : p ∈ U) (u v w : P) :
    fderiv ℝ (fun q => F.slantForm β B Θ q v w) p u -
      fderiv ℝ (fun q => F.slantForm β B Θ q u w) p v +
        fderiv ℝ (fun q => F.slantForm β B Θ q u v) p w =
      -2 * ∫ x, ∑ j, (MetricBundle.trivial T ℝ).forms.divergence β x j *
        (⟪localCurvature (fun q => Θ q x) univ p v w, F.mixedCurvature B Θ p u x j⟫ -
          ⟪localCurvature (fun q => Θ q x) univ p u w, F.mixedCurvature B Θ p v x j⟫ +
            ⟪localCurvature (fun q => Θ q x) univ p u v, F.mixedCurvature B Θ p w x j⟫)
              ∂T.volume := by
  have hm (v : P) := (isSmoothFamily_mixedCurvature hU hB hΘ v).isSmooth hp
  have hK (v w : P) := (isSmoothFamily_localCurvature hU hΘ v w).isSmooth hp
  have hG := isSmoothFamily_slantIntegrand hU hB hΘ
  have hc (u v w : P) := F.isParallelPairing_innerForm.isSmooth (hK v w) (hm u)
  have hi (u v w : P) := hβ.isSmooth.integrable_inner hβ.hasCompactSupport
    (((hG v w).fderiv hU u).isSmooth hp)
  have h1 (u v w : P) := (hG v w).fderiv_integral_inner hU hβ.isSmooth hβ.hasCompactSupport hp u
  have h2 := MetricBundle.integral_inner_divergence _ (((hc u v w).sub (hc v u w)).add (hc w u v))
    hβ.isSmooth (.inr hβ.hasCompactSupport)
  have h3 : ∫ x, ∑ j, (MetricBundle.trivial T ℝ).forms.divergence β x j *
        (⟪localCurvature (fun q => Θ q x) univ p v w, F.mixedCurvature B Θ p u x j⟫ -
          ⟪localCurvature (fun q => Θ q x) univ p u w, F.mixedCurvature B Θ p v x j⟫ +
            ⟪localCurvature (fun q => Θ q x) univ p u v, F.mixedCurvature B Θ p w x j⟫)
              ∂T.volume = _ :=
    (integral_congr_ae (ae_of_all _ fun x => (PiLp.inner_apply _ _).symm)).trans h2
  simp only [slantForm_eq_integral, h1]
  rw [h3, neg_mul_neg, ← integral_const_mul, ← integral_sub (hi u v w) (hi v u w)]
  refine (integral_add ((hi u v w).sub (hi v u w)) (hi w u v)).symm.trans
    (integral_congr_ae (ae_of_all _ fun x => ?_))
  have h4 (i : Fin n) : (MetricBundle.trivial T ℝ).forms.deriv i (fun x =>
      innerForm n ℍ[ℝ] (localCurvature (fun q => Θ q x) univ p v w) (F.mixedCurvature B Θ p u x) -
        innerForm n ℍ[ℝ] (localCurvature (fun q => Θ q x) univ p u w) (F.mixedCurvature B Θ p v x) +
          innerForm n ℍ[ℝ] (localCurvature (fun q => Θ q x) univ p u v)
            (F.mixedCurvature B Θ p w x)) x = _ :=
    (MetricBundle.deriv_add (((hc u v w).sub (hc v u w)).isDiffAt x) ((hc w u v).isDiffAt x)).trans
      (congrArg (· + _) (MetricBundle.deriv_sub ((hc u v w).isDiffAt x) ((hc v u w).isDiffAt x)))
  let D (u v : P) (i : Fin n) : ℍ[ℝ] :=
    fderiv ℝ (fun q => F.mixedCurvature B Θ q v x) p u i + ⁅Θ p x u, F.mixedCurvature B Θ p v x i⁆
  have h5 := hβ.sum_mul_swap x fun i j => 2 * (⟪F.mixedCurvature B Θ p u x i, D w v j⟫ +
    ⟪F.mixedCurvature B Θ p v x i, D u w j⟫ - ⟪F.mixedCurvature B Θ p u x i, D v w j⟫)
  beta_reduce
  rw [real_inner_comm (β x)]
  simp only [Pi.sub_apply, inner_eq_sum_mul, MetricBundle.gradient_apply, h4, PiLp.add_apply,
    PiLp.sub_apply, mul_add (β x _ _), mul_sub (β x _ _), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_add (2 : ℝ), mul_sub (2 : ℝ),
    hβ.sum_mul_deriv (hK _ _) (hm _) (B p) x]
  rw [← add_zero (_ + _), ← h5]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hθ : ContDiffAt ℝ 2 (fun q => Θ q x) p :=
    ((contDiffOn_clm_apply.2 fun v => (hΘ v).contDiffOn x).contDiffAt (hU.mem_nhds hp)).of_le
      ENat.LEInfty.out
  have h6 := congrArg (⟪·, F.curvature (B p) i j x⟫) (fderiv_localCurvature_add hθ u v w)
  have h7 (u v w : P) (i j : Fin n) : ⟪F.mixedCurvature B Θ p v x i,
      fderiv ℝ (fun q => F.mixedCurvature B Θ q w x) p u j⟫ +
        ⟪fderiv ℝ (fun q => F.mixedCurvature B Θ q v x) p u i, F.mixedCurvature B Θ p w x j⟫ =
      ⟪F.mixedCurvature B Θ p v x i, D u w j⟫ + ⟪D u v i, F.mixedCurvature B Θ p w x j⟫ := by
    simp only [D, inner_add_left, inner_add_right, inner_lie_left]
    ring
  have h8 (v w : P) (i : Fin n) : F.covForm (B p)
      (fun y => localCurvature (fun q => Θ q y) univ p v w) x i = D w v i - D v w i :=
    covForm_localCurvature hU hB hΘ hp v w x i
  simp only [fderiv_slantIntegrand hU hB hΘ hp, covExtDeriv_mixedCurvature hU hB hΘ hp, h7, h8]
  clear_value D
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_lie_left, inner_zero_left]
    at h6 ⊢
  linear_combination β x i j * (h6 +
    2 * real_inner_comm (F.mixedCurvature B Θ p u x j) (D v w i) -
    2 * real_inner_comm (F.mixedCurvature B Θ p u x j) (D w v i) -
    2 * real_inner_comm (F.mixedCurvature B Θ p v x j) (D u w i))

end QuaternionBundle

end FurtherProofs.InstantonKnot
