/-
Slice terms whose gradients have derivatives of all orders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family

/-!
# Smooth slice terms

The gradient of a slice term is smooth if it carries smooth families of connections to smooth
families of forms, and if its derivatives of all orders along lines are bounded, together with their
first covariant derivatives, by powers of the averages of the direction.  The averages of a form of
class `L²_2` are bounded.  So on forms of class `L²_2` the gradient is a smooth map.

## Main definition

* `FurtherProofs.InstantonKnot.SliceField.IsSmoothTerm S`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T}

/-- The field is a smooth function of the connection.  Its derivatives of all orders are bounded by
the averages of the direction. -/
structure IsSmoothTerm (S : SliceField F) : Prop where
  isSmoothFamily {d : ℕ} {A : (Fin d → ℝ) → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    F.forms.IsSmoothFamily univ A → (∀ c, F.IsConnection (A c)) →
      F.forms.IsSmoothFamily univ fun c => S.toFun (A c)
  exists_iteratedDeriv_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (x : N),
    F.IsConnection A → F.IsConnection a →
      ‖iteratedDeriv (m + 1) (fun s : ℝ => S.toFun (A + s • a) x) 0‖ₑ ≤
        C * S.majorant.toFun (fun y => ‖a y‖ₑ) x ^ (m + 1)
  exists_gradient_iteratedDeriv_le (m : ℕ) : ∃ C : ℝ≥0,
    ∀ (A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (t : ℝ) (x : N),
      F.IsConnectionPath A → F.IsConnectionPath a →
        ‖F.forms.cylinder.gradient (fun p : ℝ × N =>
            iteratedDeriv (m + 1) (fun s : ℝ => S.toFun (A p.1 + s • a p.1) p.2) 0) (t, x)‖ₑ ≤
          C * S.majorant.toFun (fun y => ‖a t y‖ₑ) x ^ m *
            (S.majorant.toFun (fun y => F.forms.cylinder.orderSize 1 (fun p => a p.1 p.2) (t, y)) x +
              S.majorant.toFun
                  (fun y => F.forms.cylinder.orderSize 1 (fun p => A p.1 p.2) (t, y)) x *
                S.majorant.toFun (fun y => ‖a t y‖ₑ) x)
  exists_majorant_le : ∃ C : ℝ≥0, ∀ (a : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (p : ℝ × N),
    F.cylinder.IsConnection a → S.majorant.toFun (fun y => ‖a (p.1, y)‖ₑ) p.2 ≤
      C * eLpNorm (F.cylinder.forms.orderSize 2 a) 2 T.cylinder.volume

end FurtherProofs.InstantonKnot.SliceField
