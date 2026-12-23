/-
Products of sections and one-forms, and their divergence.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion

/-!
# The divergence of products

The Leibniz rule for the divergence of the product of a function and a one-form, and for the vector
field of the inner products of a section with the components of a one-form.

## Main definition

* `FurtherProofs.InstantonKnot.innerForm`: the inner products with the components.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.divergence_smul`,
  `FurtherProofs.InstantonKnot.MetricBundle.divergence_innerForm`: the Leibniz rules.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {x : M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The inner products of a vector with the components of a one-form. -/
def innerForm (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    V →ₗ[ℝ] (PiLp 2 fun _ : Fin n => V) →ₗ[ℝ] PiLp 2 fun _ : Fin n => ℝ :=
  LinearMap.mk₂ ℝ (fun p q => WithLp.toLp 2 fun i => ⟪p, q i⟫)
    (fun p p' q => by ext i; simp [inner_add_left])
    (fun c p q => by ext i; simp [inner_smul_left])
    (fun p q q' => by ext i; simp [inner_add_right])
    fun c p q => by ext i; simp [inner_smul_right]

namespace MetricBundle

variable [FiniteDimensional ℝ V] (F : MetricBundle T V) {a : M → PiLp 2 fun _ : Fin n => V}

/-- The Leibniz rule. -/
theorem divergence_smul {φ : M → ℝ} (hφ : MDifferentiableAt I 𝓘(ℝ) φ x)
    (ha : F.forms.IsDiffAt a x) : F.divergence (fun y => φ y • a y) x =
      φ x • F.divergence a x + ∑ i, frameDeriv T.frame i φ x • a x i := by
  simp only [divergence, deriv_smul hφ ha, PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib,
    Finset.smul_sum]
  exact add_comm _ _

/-- The inner product of a section and a one-form. -/
theorem isParallelPairing_innerForm :
    IsParallelPairing F F.forms (trivial T ℝ).forms (innerForm n V) where
  turn {k x} _ p q := by
    ext i
    have h : ⟪F.turn k x p, F.forms.turn k x q i⟫ = ∑ j, T.turn k x i j * ⟪p, q j⟫ := by
      rw [F.forms_turn_apply, inner_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [inner_smul_right, (F.turn k x).inner_map_map]
    exact h.symm
  form {k x} _ i p q := by
    ext j
    have h := F.inner_form k i x p (q j)
    have h1 : ⟪F.form k i x p, q j⟫ + ⟪p, F.forms.form k i x q j⟫ =
        0 - ∑ m, T.connection k i x j m * ⟪p, q m⟫ := by
      rw [F.forms_form_apply, inner_sub_right, inner_sum, ← add_sub_assoc, h]
      simp only [inner_smul_right]
    exact h1.symm

/-- The divergence of the inner product of a section and a one-form. -/
theorem divergence_innerForm {f : M → V} (hf : F.IsDiffAt f x) (ha : F.forms.IsDiffAt a x) :
    (trivial T ℝ).divergence (fun y => innerForm n V (f y) (a y)) x =
      ∑ i, ⟪F.deriv i f x, a x i⟫ + ⟪f x, F.divergence a x⟫ := by
  simp only [divergence, F.isParallelPairing_innerForm.deriv hf ha, inner_sum,
    ← Finset.sum_add_distrib]
  rfl

end MetricBundle

end FurtherProofs.InstantonKnot
