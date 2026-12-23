/-
Bounds of the constants of a smooth field that depends on a connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SmoothTerm

/-!
# Bounds of smooth fields

The estimates of a smooth field of one-forms that depends on a connection hold with some constants.
For infinitely many fields one asks how fast these constants grow.

## Main definition

* `FurtherProofs.InstantonKnot.SliceField.IsBound S m C`: a bound of the constants of the order `m`.

## Main results

* `FurtherProofs.InstantonKnot.SliceField.IsBound.mono`: larger bounds.
* `FurtherProofs.InstantonKnot.SliceField.IsSmoothTerm.exists_isBound`: smooth fields have bounds.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- The constants in the estimates of the field and of its derivatives of the order `m` are at
most `C`. -/
structure IsBound (S : SliceField F) (m : ℕ) (C : ℝ≥0) : Prop where
  majorant_bound_le : S.majorant.bound ≤ C
  bound_le : S.bound ≤ C
  majorant_le {a : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (p : ℝ × N) : F.cylinder.IsConnection a →
    S.majorant.toFun (fun y => ‖a (p.1, y)‖ₑ) p.2 ≤
      C * eLpNorm (F.cylinder.forms.orderSize 2 a) 2 T.cylinder.volume
  orderSize_le {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (t : ℝ) (x : N) {R : ℝ≥0} :
    F.IsConnectionPath A → 1 ≤ R → (∀ i, 1 ≤ i → i ≤ m → S.majorant.toFun
      (fun y => F.forms.cylinder.orderSize i (fun p => A p.1 p.2) (t, y)) x ≤ R ^ i) →
      F.forms.cylinder.orderSize m (fun p => S.toFun (A p.1) p.2) (t, x) ≤ C * R ^ m
  orderSize_deriv_le {A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (t : ℝ) (x : N) {R B : ℝ≥0} :
    F.IsConnectionPath A → F.IsConnectionPath a → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → S.majorant.toFun
      (fun y => F.forms.cylinder.orderSize i (fun p => A p.1 p.2) (t, y)) x ≤ R ^ i) →
    (∀ i ≤ m, S.majorant.toFun
      (fun y => F.forms.cylinder.orderSize i (fun p => a p.1 p.2) (t, y)) x ≤ B * R ^ i) →
      F.forms.cylinder.orderSize m (fun p => S.deriv (A p.1) (a p.1) p.2) (t, x) ≤ C * B * R ^ m
  iteratedDeriv_le {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (x : N) : F.IsConnection A →
    F.IsConnection a → ‖iteratedDeriv (m + 1) (fun s : ℝ => S.toFun (A + s • a) x) 0‖ₑ ≤
      C * S.majorant.toFun (fun y => ‖a y‖ₑ) x ^ (m + 1)
  gradient_iteratedDeriv_le {A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (t : ℝ) (x : N) :
    F.IsConnectionPath A → F.IsConnectionPath a →
      ‖F.forms.cylinder.gradient (fun p : ℝ × N =>
          iteratedDeriv (m + 1) (fun s : ℝ => S.toFun (A p.1 + s • a p.1) p.2) 0) (t, x)‖ₑ ≤
        C * S.majorant.toFun (fun y => ‖a t y‖ₑ) x ^ m *
          (S.majorant.toFun (fun y => F.forms.cylinder.orderSize 1 (fun p => a p.1 p.2) (t, y)) x +
            S.majorant.toFun
                (fun y => F.forms.cylinder.orderSize 1 (fun p => A p.1 p.2) (t, y)) x *
              S.majorant.toFun (fun y => ‖a t y‖ₑ) x)

variable {S : SliceField F} {m : ℕ} {C D : ℝ≥0}

/-- Larger constants are bounds, too. -/
theorem IsBound.mono (hS : S.IsBound m C) (h : C ≤ D) : S.IsBound m D :=
  have h' : (C : ℝ≥0∞) ≤ D := ENNReal.coe_le_coe.2 h
  { majorant_bound_le := hS.majorant_bound_le.trans h
    bound_le := hS.bound_le.trans h
    majorant_le := fun p ha => (hS.majorant_le p ha).trans (mul_le_mul_left h' _)
    orderSize_le := fun t x _ hA hR h1 =>
      (hS.orderSize_le t x hA hR h1).trans (mul_le_mul_left h' _)
    orderSize_deriv_le := fun t x _ _ hA ha hR h1 h2 =>
      (hS.orderSize_deriv_le t x hA ha hR h1 h2).trans
        (mul_le_mul_left (mul_le_mul_left h' _) _)
    iteratedDeriv_le := fun x hA ha => (hS.iteratedDeriv_le x hA ha).trans (mul_le_mul_left h' _)
    gradient_iteratedDeriv_le := fun t x hA ha =>
      (hS.gradient_iteratedDeriv_le t x hA ha).trans (mul_le_mul_left (mul_le_mul_left h' _) _) }

/-- The estimates of a smooth field have a bound in each order. -/
theorem IsSmoothTerm.exists_isBound (hS : S.IsSmoothTerm) (m : ℕ) : ∃ C : ℝ≥0, S.IsBound m C := by
  obtain ⟨C₁, h₁⟩ := hS.exists_majorant_le
  obtain ⟨C₂, h₂⟩ := S.orderSize_le m
  obtain ⟨C₃, h₃⟩ := S.orderSize_deriv_le m
  obtain ⟨C₄, h₄⟩ := hS.exists_iteratedDeriv_le m
  obtain ⟨C₅, h₅⟩ := hS.exists_gradient_iteratedDeriv_le m
  obtain ⟨C, hC⟩ := Finset.exists_le {S.majorant.bound, S.bound, C₁, C₂, C₃, C₄, C₅}
  have h {c : ℝ≥0} (hc : c ∈ ({S.majorant.bound, S.bound, C₁, C₂, C₃, C₄, C₅} : Finset ℝ≥0)) :
      (c : ℝ≥0∞) ≤ C := ENNReal.coe_le_coe.2 (hC c hc)
  exact ⟨C,
    { majorant_bound_le := hC _ (by simp)
      bound_le := hC _ (by simp)
      majorant_le := fun p ha => (h₁ _ p ha).trans (mul_le_mul_left (h (by simp)) _)
      orderSize_le := fun t x _ hA hR h3 =>
        (h₂ _ t x _ hA hR h3).trans (mul_le_mul_left (h (by simp)) _)
      orderSize_deriv_le := fun t x _ _ hA ha hR h3 h4 => (h₃ _ _ t x _ _ hA ha hR h3 h4).trans
        (mul_le_mul_left (mul_le_mul_left (h (by simp)) _) _)
      iteratedDeriv_le := fun x hA ha =>
        (h₄ _ _ x hA ha).trans (mul_le_mul_left (h (by simp)) _)
      gradient_iteratedDeriv_le := fun t x hA ha => (h₅ _ _ t x hA ha).trans
        (mul_le_mul_left (mul_le_mul_left (h (by simp)) _) _) }⟩

end FurtherProofs.InstantonKnot.SliceField
