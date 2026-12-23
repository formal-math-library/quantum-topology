/-
Series of perturbations of the Chern-Simons function over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm

/-!
# Series of slice terms

A perturbation of the Chern-Simons function is the sum of countably many others with given
coefficients if its function, its gradient and the derivative of its gradient are the sums of theirs
at every connection.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsSeries R c W`: the term `W` is the sum of the terms `R i`
  with the coefficients `c i`.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {W : SliceTerm F} {R : ℕ → SliceTerm F}
  {c : ℕ → ℝ} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The term `W` is the sum of the terms `R i` with the coefficients `c i`. -/
structure IsSeries (R : ℕ → SliceTerm F) (c : ℕ → ℝ) (W : SliceTerm F) : Prop where
  hasSum_function {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : F.IsConnection A →
    HasSum (fun i => c i * (R i).function A) (W.function A)
  hasSum_toFun {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (x : N) : F.IsConnection A →
    HasSum (fun i => c i • (R i).toFun A x) (W.toFun A x)
  hasSum_deriv {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (x : N) : F.IsConnection A →
    F.IsConnection a → HasSum (fun i => c i • (R i).deriv A a x) (W.deriv A a x)

/-- A series of terms which vanish at a connection vanishes there. -/
theorem IsSeries.toFun_eq_zero (hW : IsSeries R c W) (hA : F.IsConnection A)
    (h : ∀ i, (R i).toFun A = 0) : W.toFun A = 0 :=
  funext fun x => (hW.hasSum_toFun x hA).unique (by simp [h, hasSum_zero])

end FurtherProofs.Orbifold.SliceTerm
