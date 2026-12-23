/-
Bundles of quaternion algebras: products of sections and their covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Quaternion

/-!
# Sections of bundles of quaternion algebras

Products, conjugates and brackets of sections are taken point by point.  They are smooth for smooth
sections, and the covariant derivative satisfies the Leibniz rule.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.deriv_mul`: the Leibniz rule.
* `FurtherProofs.InstantonKnot.QuaternionBundle.re_deriv`: derivatives and real parts.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} (Q : QuaternionBundle T)
  {f g : M → ℍ[ℝ]} {x : M} {k : T.Index} {i : Fin n}

theorem form_one (k : T.Index) (i : Fin n) (x : M) : Q.form k i x 1 = 0 := by
  have h := Q.form_mul k i x 1 1
  rw [mul_one, mul_one, one_mul] at h
  exact left_eq_add.1 h

theorem re_form (k : T.Index) (i : Fin n) (x : M) (p : ℍ[ℝ]) : (Q.form k i x p).re = 0 := by
  have h := Q.inner_form k i x p 1
  rw [form_one, inner_zero_right, add_zero] at h
  simpa [Quaternion.inner_def] using h

private theorem star_eq (p : ℍ[ℝ]) : star p = (2 * p.re) • (1 : ℍ[ℝ]) - p := by
  ext <;> simp [two_mul]

theorem form_star (k : T.Index) (i : Fin n) (x : M) (p : ℍ[ℝ]) :
    Q.form k i x (star p) = star (Q.form k i x p) := by
  rw [star_eq, star_eq, map_sub, map_smul, form_one, re_form, mul_zero, zero_smul, smul_zero]

theorem isParallelPairing_mul : IsParallelPairing Q.toMetricBundle Q.toMetricBundle
    Q.toMetricBundle (LinearMap.mul ℝ ℍ[ℝ]) where
  turn {k x} _ p q := Q.turn_mul k x p q
  form {k x} _ i p q := Q.form_mul k i x p q

theorem isParallel_star : IsParallel Q.toMetricBundle Q.toMetricBundle
    { toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul } where
  turn {k x} _ p := Q.turn_star k x p
  form {k x} _ i p := Q.form_star k i x p

/-- The real part of a section. -/
theorem isParallel_re : IsParallel Q.toMetricBundle (MetricBundle.trivial T ℝ)
    ((innerₗ ℍ[ℝ]) 1) where
  turn {k x} _ p := by simp [Quaternion.inner_def, re_turn]
  form {k x} _ i p := by simp [Quaternion.inner_def, re_form]

variable {Q}

theorem isSmooth_one : Q.IsSmooth fun _ => 1 := fun k =>
  (contMDiffOn_const (c := 1)).congr fun x _ => Q.turn_one k x

theorem deriv_one : Q.deriv i (fun _ => 1) x = 0 := by
  have h : Q.read (T.index x) (fun _ => 1) = fun _ => 1 := funext fun y => Q.turn_one _ y
  rw [MetricBundle.deriv, h, Manifold.frameDeriv_fun_const, Q.form_one, add_zero, map_zero]

theorem isSmooth_mul (hf : Q.IsSmooth f) (hg : Q.IsSmooth g) : Q.IsSmooth fun x => f x * g x :=
  Q.isParallelPairing_mul.isSmooth hf hg

theorem isDiffAt_mul (hf : Q.IsDiffAt f x) (hg : Q.IsDiffAt g x) :
    Q.IsDiffAt (fun x => f x * g x) x := Q.isParallelPairing_mul.isDiffAt hf hg

/-- **The Leibniz rule for products.** -/
theorem deriv_mul (hf : Q.IsDiffAt f x) (hg : Q.IsDiffAt g x) :
    Q.deriv i (fun y => f y * g y) x = Q.deriv i f x * g x + f x * Q.deriv i g x :=
  Q.isParallelPairing_mul.deriv hf hg i

theorem isSmooth_star (hf : Q.IsSmooth f) : Q.IsSmooth fun x => star (f x) :=
  Q.isParallel_star.isSmooth hf

theorem isDiffAt_star (hf : Q.IsDiffAt f x) : Q.IsDiffAt (fun x => star (f x)) x :=
  Q.isParallel_star.isDiffAt hf

theorem deriv_star (hf : Q.IsDiffAt f x) :
    Q.deriv i (fun y => star (f y)) x = star (Q.deriv i f x) := Q.isParallel_star.deriv hf i

theorem isSmooth_lie (hf : Q.IsSmooth f) (hg : Q.IsSmooth g) : Q.IsSmooth fun x => ⁅f x, g x⁆ :=
  (isSmooth_mul hf hg).sub (isSmooth_mul hg hf)

/-- **The Leibniz rule for brackets.** -/
theorem deriv_lie (hf : Q.IsDiffAt f x) (hg : Q.IsDiffAt g x) :
    Q.deriv i (fun y => ⁅f y, g y⁆) x = ⁅Q.deriv i f x, g x⁆ + ⁅f x, Q.deriv i g x⁆ := by
  simp only [Ring.lie_def]
  rw [MetricBundle.deriv_sub (isDiffAt_mul hf hg) (isDiffAt_mul hg hf), deriv_mul hf hg,
    deriv_mul hg hf]
  abel

theorem re_deriv (hf : Q.IsDiffAt f x) :
    (Q.deriv i f x).re = frameDeriv T.frame i (fun y => (f y).re) x := by
  have h := Q.isParallel_re.deriv hf i
  rw [MetricBundle.deriv_trivial] at h
  simpa [Quaternion.inner_def] using h.symm

/-- The derivative of an imaginary section is imaginary. -/
theorem re_deriv_eq_zero (hf : Q.IsDiffAt f x) (h0 : ∀ x, (f x).re = 0) :
    (Q.deriv i f x).re = 0 := by
  simp [re_deriv hf, h0, frameDeriv_fun_const]

end FurtherProofs.InstantonKnot.QuaternionBundle
