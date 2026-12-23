/-
Gradients of linear combinations of functions of connections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Kernels

/-!
# Linear combinations of slice terms

The function of a slice term determines its gradient and the extended Hessian.  So, if the function
is a linear combination of functions of slice terms, the gradient and the Hessian are the same
combinations.  So small combinations have small gradients and Hessians.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsNear`: terms with near gradients and near Hessians.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.inner_gradientPair`: the gradient as an integral.
* `FurtherProofs.Orbifold.SliceTerm.toFun_eq_add_sum`: the gradient of a linear combination.
* `FurtherProofs.Orbifold.SliceTerm.deriv_eq_add_sum`: the derivative of the gradient.
* `FurtherProofs.Orbifold.SliceTerm.hessian_eq_add_sum`: the extended Hessian.
* `FurtherProofs.Orbifold.SliceTerm.isNear_of_sum_le`,
  `FurtherProofs.Orbifold.SliceTerm.exists_isNear`: small combinations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

section Sum

omit [MeasurableSpace N] [BorelSpace N]

variable {ι : Type*} (s : Finset ι) (u : ι → SmoothSection F.imaginaryPairs) (x : N)

/-- The section of a sum of pairs. -/
theorem SmoothSection.fst_sum : ((∑ j ∈ s, u j) x).1.fst = ∑ j ∈ s, (u j x).1.fst :=
  map_sum (AddMonoidHom.mk' (fun v : SmoothSection F.imaginaryPairs => (v x).1.fst) fun _ _ => rfl)
    u s

/-- The one-form of a sum of pairs. -/
theorem SmoothSection.snd_sum : ((∑ j ∈ s, u j) x).1.snd = ∑ j ∈ s, (u j x).1.snd :=
  map_sum (AddMonoidHom.mk' (fun v : SmoothSection F.imaginaryPairs => (v x).1.snd) fun _ _ => rfl)
    u s

end Sum

namespace SliceTerm

/-- The pairing of a pair with the gradient is an integral. -/
theorem inner_gradientPair (S : SliceTerm F) (hA : F.IsConnection A)
    (v : SmoothSection F.imaginaryPairs) :
    ⟪S.gradientPair hA, v⟫ = ∫ x, ⟪S.toFun A x, (v x).1.snd⟫ ∂T.volume := by
  rw [SmoothSection.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => (WithLp.prod_inner_apply _ _).trans ?_)
  show ⟪(0 : ℍ[ℝ]), (v x).1.fst⟫ + ⟪S.toFun A x, (v x).1.snd⟫ = _
  rw [inner_zero_left, zero_add]

/-- The derivative of the function in the direction of a pair. -/
theorem hasDerivAt_function_pair (S : SliceTerm F) (hA : F.IsConnection A)
    (v : SmoothSection F.imaginaryPairs) :
    HasDerivAt (fun s : ℝ => S.function (A + s • fun x => (v x).1.snd)) ⟪S.gradientPair hA, v⟫
      0 := by
  have h := S.hasDerivAt_function 0 (hA.line (isConnection_snd v))
  have h1 (x : N) : _root_.deriv (fun s : ℝ => (A + s • fun x => (v x).1.snd) x) 0 =
      (v x).1.snd :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (v x).1.snd).const_add (A x)).deriv.trans (one_smul ℝ _)
  simp only [h1, zero_smul, add_zero] at h
  exact h.congr_deriv (S.inner_gradientPair hA v).symm

/-- At all connections the gradients and the extended Hessians of two terms differ by at most
`r`. -/
def IsNear (P S : SliceTerm F) (r : ℝ) : Prop :=
  ∀ A (hA : F.IsConnection A), (∀ x, ‖P.toFun A x - S.toFun A x‖ ≤ r) ∧
    ∀ u, ‖P.hessian hA u - S.hessian hA u‖ ≤ r * ‖u‖

/-- The triangle inequality. -/
theorem IsNear.trans {P Q S : SliceTerm F} {r s t : ℝ} (h : P.IsNear Q r) (h' : Q.IsNear S s)
    (hr : r + s ≤ t) : P.IsNear S t := fun A hA =>
  ⟨fun x => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add ((h A hA).1 x) ((h' A hA).1 x)).trans hr),
    fun u => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add ((h A hA).2 u) ((h' A hA).2 u)).trans (by rw [← add_mul]; gcongr))⟩

variable {ι : Type*} [Fintype ι] {c : ι → ℝ} {P S : SliceTerm F} {R : ι → SliceTerm F}
  (h : ∀ A, F.IsConnection A → P.function A = S.function A + ∑ j, c j * (R j).function A)
include h

/-- **The gradient of a linear combination.** -/
theorem toFun_eq_add_sum (hA : F.IsConnection A) :
    P.toFun A = S.toFun A + ∑ j, c j • (R j).toFun A := by
  have h1 : P.gradientPair hA = S.gradientPair hA + ∑ j, c j • (R j).gradientPair hA := by
    refine ext_inner_right ℝ fun v => ?_
    have h2 := (S.hasDerivAt_function_pair hA v).add (HasDerivAt.fun_sum fun j
      (_ : j ∈ Finset.univ) => ((R j).hasDerivAt_function_pair hA v).const_mul (c j))
    rw [inner_add_left, sum_inner]
    simp only [real_inner_smul_left]
    exact (P.hasDerivAt_function_pair hA v).unique (h2.congr_of_eventuallyEq
      (.of_forall fun s => h _ ((hA.line (isConnection_snd v)).isConnection s)))
  funext x
  rw [Pi.add_apply, Finset.sum_apply]
  exact (congrArg (fun v : SmoothSection F.imaginaryPairs => (v x).1.snd) h1).trans
    (congrArg (S.toFun A x + ·) (SmoothSection.snd_sum _ _ x))

/-- **The derivative of the gradient of a linear combination.** -/
theorem deriv_eq_add_sum (hA : F.IsConnection A) (ha : F.IsConnection a) :
    P.deriv A a = S.deriv A a + ∑ j, c j • (R j).deriv A a := by
  have h1 (Q : SliceTerm F) (x : N) :
      HasDerivAt (fun s : ℝ => Q.toFun (A + s • a) x) (Q.deriv A a x) 0 := by
    have h2 := Q.hasDerivAt 0 x (hA.line ha)
    have h3 : (fun y => _root_.deriv (fun s : ℝ => (A + s • a) y) 0) = a := funext fun y =>
      (((hasDerivAt_id (0 : ℝ)).smul_const (a y)).const_add (A y)).deriv.trans (one_smul ℝ _)
    rwa [h3, zero_smul, add_zero] at h2
  funext x
  have h2 := (h1 S x).add (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    (h1 (R j) x).const_smul (c j))
  rw [Pi.add_apply, Finset.sum_apply]
  refine (h1 P x).unique (h2.congr_of_eventuallyEq (.of_forall fun s => ?_))
  simp [toFun_eq_add_sum h ((hA.line ha).isConnection s), Finset.sum_apply]

/-- **The extended Hessian of a linear combination.** -/
theorem hessian_eq_add_sum (hA : F.IsConnection A) :
    P.hessian hA = S.hessian hA + ∑ j, c j • (R j).hessianTerm hA := by
  have h1 : P.hessianTerm hA = S.hessianTerm hA + ∑ j, c j • (R j).hessianTerm hA := by
    refine LinearMap.ext fun u => DFunLike.ext _ _ fun x =>
      Subtype.ext (WithLp.ofLp_injective 2 ?_)
    rw [LinearMap.add_apply, LinearMap.sum_apply]
    set w := fun j => (c j • (R j).hessianTerm hA) u
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (congrArg (0 + ·) (SmoothSection.fst_sum _ w x)).symm
      show (0 : ℍ[ℝ]) = 0 + ∑ j, c j • 0
      simp
    · refine (congrFun (deriv_eq_add_sum h hA (isConnection_snd u)) x).trans ?_
      rw [Pi.add_apply, Finset.sum_apply]
      exact (congrArg (_ + ·) (SmoothSection.snd_sum _ w x)).symm
  rw [hessian, hessian, h1, add_assoc]

/-- **Small combinations** have small gradients and Hessians: a bound for given coefficients. -/
theorem isNear_of_sum_le {r : ℝ}
    (hr : ∑ j, |c j| * ((R j).bound + (R j).majorant.bound : ℝ) ≤ r) : P.IsNear S r := by
  refine fun A hA => ⟨fun x => ?_, fun u => ?_⟩
  · rw [toFun_eq_add_sum h hA, Pi.add_apply, add_sub_cancel_left, Finset.sum_apply]
    refine (norm_sum_le_of_le _ fun j _ => (norm_smul_le (c j) ((R j).toFun A x)).trans ?_).trans hr
    rw [Real.norm_eq_abs]
    gcongr
    exact le_add_of_le_of_nonneg (enorm_le_coe.1 ((R j).enorm_le x hA)) (NNReal.coe_nonneg _)
  · rw [hessian_eq_add_sum h hA, LinearMap.add_apply, add_sub_cancel_left, LinearMap.sum_apply]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (norm_nonneg u))
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => (norm_smul_le (c j) ((R j).hessianTerm hA u)).trans ?_
    rw [mul_assoc, Real.norm_eq_abs]
    gcongr
    refine ((R j).norm_hessianTerm_le hA u).trans ?_
    gcongr
    exact le_add_of_nonneg_left (NNReal.coe_nonneg _)

omit h in
/-- **Small combinations** have small gradients and Hessians. -/
theorem exists_isNear (R : ι → SliceTerm F) : ∃ K > 0, ∀ (c : ι → ℝ) (P S : SliceTerm F),
    (∀ A, F.IsConnection A → P.function A = S.function A + ∑ j, c j * (R j).function A) →
      ∀ r, ‖c‖ * K ≤ r → P.IsNear S r := by
  refine ⟨1 + ∑ j, ((R j).bound + (R j).majorant.bound : ℝ), by positivity,
    fun c P S h r hr => isNear_of_sum_le h (le_trans ?_ hr)⟩
  rw [mul_add, Finset.mul_sum]
  refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun j _ => ?_)
  gcongr
  exact norm_le_pi_norm c j

end SliceTerm

end FurtherProofs.Orbifold
