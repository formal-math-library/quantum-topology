/-
The kernel of the extended Hessian at a critical connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.NewtonStep

/-!
# The kernel at a critical connection

At a critical connection the extended Hessian of a perturbed Chern-Simons function carries the
covariant derivative of a section to a section, without a one-form.  So the kernel of the Hessian is
the sum of the parallel sections and of the one-forms in the kernel.  Each one-form which keeps the
connection critical, to first order, is the sum of a form in the kernel and of the covariant
derivative of a section.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsCritical.covForm_eq_zero`: the two parts of the kernel.
* `FurtherProofs.Orbifold.SliceTerm.IsCritical.exists_hessian_eq_zero`: the form in the kernel.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {A b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] in
/-- The covariant derivative of the section of a pair. -/
private theorem isConnection_covForm_fst (hA : F.IsConnection A)
    (u : SmoothSection F.imaginaryPairs) : F.IsConnection (F.covForm A fun x => (u x).1.fst) :=
  hA.covForm (QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth).1 fun x => (u x).2.1

/-- The Hessian on the one-form of a pair. -/
private theorem hessian_formPair (hA : F.IsConnection A) (u : SmoothSection F.imaginaryPairs) :
    S.hessian hA (formPair (isConnection_snd u)) =
      S.hessian hA u + formPair (isConnection_covForm_fst hA u) := by
  refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_
    (PiLp.ext fun i => ?_)))
  · refine (S.hessian_formPair_fst hA (isConnection_snd u) x).trans (Eq.symm ?_)
    exact (add_zero _).trans ((add_zero _).trans (QuaternionBundle.hessian_fst _ _ _))
  · refine (S.hessian_formPair_snd hA (isConnection_snd u) x i).trans (Eq.symm ?_)
    show (F.hessian hA.1 u x).1.snd i + S.deriv A (fun y => (u y).1.snd) x i +
      F.covForm A (fun x => (u x).1.fst) x i = _
    rw [QuaternionBundle.hessian_snd]
    show _ - F.covForm A (fun x => (u x).1.fst) x i + _ + _ = _
    abel

/-- The inner product with a one-form depends on the one-form of a pair only. -/
private theorem inner_formPair_congr (hb : F.IsConnection b) {u v : SmoothSection F.imaginaryPairs}
    (h : ∀ x, (u x).1.snd = (v x).1.snd) : ⟪formPair hb, u⟫ = ⟪formPair hb, v⟫ := by
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h1 (u : SmoothSection F.imaginaryPairs) : ⟪formPair hb x, u x⟫ = ⟪b x, (u x).1.snd⟫ :=
    (WithLp.prod_inner_apply _ _).trans ((congrArg (· + _) (inner_zero_left _)).trans (zero_add _))
  exact (h1 u).trans ((congrArg _ (h x)).trans (h1 v).symm)

namespace SliceTerm.IsCritical

variable [T2Space N] (hA : S.IsCritical A)
include hA

omit [T2Space N] in
/-- The Hessian on the covariant derivative of a section. -/
private theorem hessian_covForm (u : SmoothSection F.imaginaryPairs) (x : N) :
    (S.hessian hA.1 (formPair (isConnection_covForm_fst hA.1 u)) x).1.snd = 0 := by
  have hξ := (QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth).1
  refine PiLp.ext fun i => ?_
  rw [S.hessian_formPair_snd, QuaternionBundle.covExtDeriv_covForm (hA.1.1.isDiffAt x)
    (hξ.isSmoothAt x), S.deriv_covForm hA.1 hξ (fun x => (u x).2.1), Ring.lie_def, Ring.lie_def,
    ← add_sub_add_comm, ← add_mul, ← mul_add, hA.2 i x, zero_mul, mul_zero, sub_zero]
  rfl

/-- If the Hessian carries a pair to a section, the section of the pair is parallel. -/
private theorem formPair_eq_zero {u : SmoothSection F.imaginaryPairs}
    (hu : ∀ x, (S.hessian hA.1 u x).1.snd = 0) :
    formPair (isConnection_covForm_fst hA.1 u) = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ), inner_formPair_congr (isConnection_covForm_fst hA.1 u)
    (v := S.hessian hA.1 (formPair (isConnection_snd u))) fun x => ?_,
    ← S.isSymmetric_hessian hA.1, real_inner_comm,
    inner_formPair_congr _ (v := 0) (hA.hessian_covForm u), inner_zero_right]
  rw [hessian_formPair]
  exact (zero_add _).symm.trans (congrArg (· + _) (hu x).symm)

/-- **The kernel of the Hessian at a critical connection**: its sections are parallel, and its
one-forms are in the kernel themselves. -/
theorem covForm_eq_zero {u : SmoothSection F.imaginaryPairs} (hu : S.hessian hA.1 u = 0) :
    F.covForm A (fun x => (u x).1.fst) = 0 ∧
      S.hessian hA.1 (formPair (isConnection_snd u)) = 0 := by
  have h := hA.formPair_eq_zero (u := u) fun x => by rw [hu]; rfl
  exact ⟨funext fun x => congrArg (fun w : SmoothSection F.imaginaryPairs => (w x).1.snd) h,
    by rw [hessian_formPair, hu, h, add_zero]⟩

/-- **Harmonic representatives** of the one-forms which keep a connection critical, to first
order. -/
theorem exists_hessian_eq_zero (hb : F.IsConnection b)
    (h0 : ∀ x i, F.covExtDeriv A b (i + 1) (i + 2) x + S.deriv A b x i = 0) :
    ∃ f, F.IsSmooth f ∧ (∀ x, (f x).re = 0) ∧ ∃ u : SmoothSection F.imaginaryPairs,
      S.hessian hA.1 u = 0 ∧ ∀ x, (u x).1.snd = b x + F.covForm A f x := by
  set D := S.hessian hA.1
  have hs := S.isSymmetric_hessian hA.1
  have h1 (x : N) : (D (formPair hb) x).1.snd = 0 :=
    PiLp.ext fun i => (S.hessian_formPair_snd hA.1 hb x i).trans (h0 x i)
  obtain ⟨v, hv, hv'⟩ := (solvableOperator_hessian (S := S) hA.1).exists_apply_sub_eq 0
    (f := D (formPair hb)) fun z hz => by
      rw [hs, hz, zero_smul, inner_zero_right]
  obtain ⟨w, hw, -⟩ := (solvableOperator_hessian (S := S) hA.1).exists_apply_sub_eq 0 hv'
  rw [zero_smul, sub_zero] at hv hw
  have hv2 : D (formPair (isConnection_snd v)) = D (formPair hb) := by
    rw [hessian_formPair, hA.formPair_eq_zero fun x => by rw [hv, h1], add_zero, hv]
  -- the form of `v` is the covariant derivative of the section of `- w`
  set y := D (formPair (isConnection_snd w))
  have hy1 (x : N) : (y x).1.snd = (v x).1.snd + F.covForm A (fun x => (w x).1.fst) x :=
    congrArg (fun z : SmoothSection F.imaginaryPairs => (z x).1.snd)
      ((hessian_formPair hA.1 w).trans (congrArg (· + _) hw))
  have hy2 : formPair (isConnection_snd y) =
      formPair (isConnection_snd v) + formPair (isConnection_covForm_fst hA.1 w) :=
    DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm
      (hy1 x)))
  have hy0 : formPair (isConnection_snd y) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), inner_formPair_congr _
      (u := formPair (isConnection_snd y)) (v := y) fun _ => rfl, ← hs, real_inner_comm,
      inner_formPair_congr _ (v := 0) fun x => ?_, inner_zero_right]
    rw [hy2, map_add, hv2]
    exact (congrArg₂ (· + ·) (h1 x) (hA.hessian_covForm w x)).trans (add_zero _)
  refine ⟨_, (QuaternionBundle.isSmooth_imaginaryPairs.1 w.isSmooth).1, fun x => (w x).2.1,
    formPair hb - formPair (isConnection_snd v), by rw [map_sub, hv2, sub_self], fun x => ?_⟩
  exact (sub_eq_add_neg _ _).trans (congrArg (b x + ·) (neg_eq_of_add_eq_zero_right
    ((hy1 x).symm.trans (congrArg (fun z : SmoothSection F.imaginaryPairs => (z x).1.snd) hy0))))

end SliceTerm.IsCritical

end FurtherProofs.Orbifold
