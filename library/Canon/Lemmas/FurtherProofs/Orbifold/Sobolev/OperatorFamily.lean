/-
Smooth families of operators of order one between bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.OperatorFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.FieldFamily

/-!
# Smooth families of operators of order one over orbifolds

Let operators of order one between two bundles over an orbifold carry each smooth section on the
manifold over the orbifold to a smooth family of sections.  Then their coefficients are smooth
families of fields of linear maps.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.isFieldFamily_of_operator`: the coefficients.
-/

open scoped Manifold ContDiff
open Set Manifold

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : MetricBundle T V}
  {F' : MetricBundle T W} {K : Set X} {A : P → X → V →L[ℝ] W}
  {Z : P → X → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}

/-- **The coefficients** of operators of order one which carry each smooth section to a smooth
family are smooth families of fields. -/
theorem isFieldFamily_of_operator (hK : IsCompact K) (hA : ∀ p, ∀ x ∉ K, A p x = 0)
    (hZ : ∀ p, ∀ x ∉ K, Z p x = 0) (h : ∀ w : Cover I X → V, F.cover.IsSmooth w →
      F'.cover.IsSmoothFamily univ fun p y =>
        A p (proj y) (w y) + Z p (proj y) (F.cover.gradient w y)) :
    F.IsFieldFamily F' K A ∧ F.forms.IsFieldFamily F' K Z := by
  have key (θ : Cover I X → ℝ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hc : HasCompactSupport θ) :=
    InstantonKnot.MetricBundle.isFieldFamily_of_operator (F := F.cover) (F' := F'.cover)
      (A := fun p y => θ y • A p (proj y)) (Z := fun p y => θ y • Z p (proj y)) hc
      (fun p y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul])
      (fun p y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]) fun w hw =>
        (F'.cover.isParallelPairing_smul.isSmoothFamily
          (InstantonKnot.MetricBundle.isSmooth_trivial.2 hθ).isSmoothFamily (h w hw)).congr
            fun p _ y => (smul_add _ _ _).symm
  exact ⟨⟨hK, fun p x hx => hA p x hx, fun hw =>
      InstantonKnot.MetricBundle.isSmoothFamily_of_smul fun θ hθ hc =>
        (key θ hθ hc).1.isSmoothFamily hw⟩,
    ⟨hK, fun p x hx => hZ p x hx, fun hw =>
      InstantonKnot.MetricBundle.isSmoothFamily_of_smul fun θ hθ hc =>
        (key θ hθ hc).2.isSmoothFamily hw⟩⟩

end FurtherProofs.Orbifold.MetricBundle
