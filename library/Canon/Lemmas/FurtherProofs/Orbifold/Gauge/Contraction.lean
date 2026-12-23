/-
The contraction of forms with values in a bundle over an orbifold with a function.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.CurvatureForm

/-!
# Contractions with gradients

A one-form with values in a bundle can be contracted with the gradient of a function.  The
contraction is parallel.  For a connection and a function the contraction of the curvature is a
one-form again.

## Main definitions

* `FurtherProofs.Orbifold.contractForm`: the contraction at a point.
* `FurtherProofs.Orbifold.QuaternionBundle.contraction`: the contraction of the curvature.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isParallelPairing_contractForm`: it is parallel.
* `FurtherProofs.Orbifold.QuaternionBundle.IsConnection.contraction`: the contraction of the
  curvature is smooth, with imaginary values.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

section Pairing

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The contraction of a covector and a one-form. -/
def contractForm : (PiLp 2 fun _ : Fin n => ℝ) →ₗ[ℝ] (PiLp 2 fun _ : Fin n => V) →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun p a => ∑ i, p i • a i)
    (fun p q a => by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib])
    (fun c p a => by simp only [PiLp.smul_apply, smul_assoc, Finset.smul_sum])
    (fun p a b => by simp only [PiLp.add_apply, smul_add, Finset.sum_add_distrib])
    fun c p a => by simp only [PiLp.smul_apply, smul_comm _ c, Finset.smul_sum]

theorem contractForm_apply (p : PiLp 2 fun _ : Fin n => ℝ) (a : PiLp 2 fun _ : Fin n => V) :
    contractForm p a = ∑ i, p i • a i := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : InstantonKnot.MetricFrame I M n}
  [FiniteDimensional ℝ V]

/-- The contraction commutes with the gauges and the connections. -/
private theorem isParallelPairing_contractForm (F : InstantonKnot.MetricBundle T V) :
    InstantonKnot.IsParallelPairing (InstantonKnot.MetricBundle.trivial T ℝ).forms F.forms F
      contractForm where
  turn {k x} hk p a := by
    have h1 (j l : Fin n) : ∑ i, T.turn k x i j * T.turn k x i l = if j = l then 1 else 0 := by
      have h := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
        (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).1
      exact (congrFun (congrFun h j) l).trans Matrix.one_apply
    have h2 (i : Fin n) : (InstantonKnot.MetricBundle.trivial T ℝ).forms.turn k x p i =
        ∑ j, T.turn k x i j * p j := rfl
    simp only [contractForm_apply, InstantonKnot.MetricBundle.forms_turn_apply, map_sum, map_smul,
      h2, Finset.sum_smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    have h3 (l : Fin n) : ∑ i, (T.turn k x i j * p j * T.turn k x i l) • F.turn k x (a l) =
        if j = l then p j • F.turn k x (a l) else 0 := by
      rw [← Finset.sum_smul]
      have h4 : ∑ i, T.turn k x i j * p j * T.turn k x i l = if j = l then p j else 0 := by
        rw [← mul_one (p j), ← mul_ite_zero, ← h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h4, ite_smul, zero_smul]
    simp [h3]
  form {k x} hk i p a := by
    have h2 (j : Fin n) : (InstantonKnot.MetricBundle.trivial T ℝ).forms.form k i x p j =
        -∑ m, T.connection k i x j m * p m := zero_sub _
    simp only [contractForm_apply, InstantonKnot.MetricBundle.forms_form_apply, map_sum, map_smul,
      h2, smul_sub, Finset.sum_sub_distrib, neg_smul, Finset.sum_neg_distrib, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    have h3 : ∑ j, ∑ m, (p j * T.connection k i x j m) • a m =
        -∑ j, ∑ m, (T.connection k i x j m * p m) • a j := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [T.connection_swap k i m j x, ← neg_smul]
      congr 1
      ring
    rw [h3]
    abel

end Pairing

open InstantonKnot (imaginary)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **The contraction is parallel.** -/
theorem MetricBundle.isParallelPairing_contractForm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    IsParallelPairing (MetricBundle.trivial T ℝ).forms F.forms F contractForm :=
  Orbifold.isParallelPairing_contractForm F.cover

namespace QuaternionBundle

variable {F : QuaternionBundle T} {t : X → ℝ} {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The curvature of the connection `A`, contracted with the gradient of the function `t`. -/
def contraction (F : QuaternionBundle T) (t : X → ℝ) (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (x : X) : PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  ∑ i, T.frameDeriv i t x • F.curvatureForm A x i

/-- **The contraction of the curvature** is a one-form with values in the bundle. -/
theorem IsConnection.contraction [I.Boundaryless] (hA : F.IsConnection A)
    (ht : IsSmoothFunction I t) : F.IsConnection (F.contraction t A) := by
  have h0 (x : X) : F.contraction t A x = contractForm ((MetricBundle.trivial T ℝ).gradient t x)
      (F.curvatureForm A x) := by
    simp only [contractForm_apply, MetricBundle.gradient_apply,
      MetricBundle.deriv_trivial]
    rfl
  refine ⟨?_, fun x i => ?_⟩
  · rw [funext h0]
    exact F.forms.isParallelPairing_contractForm.isSmooth
      (MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2 ht))
      (isSmooth_curvatureForm hA.1)
  · have h1 : F.contraction t A x i = ∑ j, T.frameDeriv j t x • F.curvature A j i x := by
      rw [QuaternionBundle.contraction, WithLp.ofLp_sum, Finset.sum_apply]
      rfl
    rw [h1]
    exact imaginary.sum_mem fun j _ =>
      imaginary.smul_mem _ (re_curvature hA.2 (hA.1.isDiffAt x) j i)

end QuaternionBundle

end FurtherProofs.Orbifold
