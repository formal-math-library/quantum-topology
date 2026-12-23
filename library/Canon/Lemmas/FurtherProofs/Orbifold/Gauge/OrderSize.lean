/-
The size of a section over an orbifold with its covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gradient

/-!
# Covariant derivatives of all orders over an orbifold

The covariant derivative of a section over an orbifold is a section of the bundle of one-forms with
values in it, so it can be differentiated again.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.orderSize`: the sum of the norms of the covariant
  derivatives up to a given order.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsSmooth.orderSize_proj`: for smooth sections it is
  the size on the manifold over the orbifold.
-/

open scoped ENNReal

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- The sum of the norms of a section and of its covariant derivatives up to the order `m`. -/
def orderSize : ℕ → ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V], MetricBundle T V → (X → V) → X → ℝ≥0∞
  | 0, _, _, _, _, _, f, x => ‖f x‖ₑ
  | m + 1, _, _, _, _, F, f, x => ‖f x‖ₑ + orderSize m F.forms (F.gradient f) x

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {f : X → V} {x : X}

theorem orderSize_zero (F : MetricBundle T V) (f : X → V) (x : X) : F.orderSize 0 f x = ‖f x‖ₑ :=
  rfl

theorem orderSize_succ (F : MetricBundle T V) (m : ℕ) (f : X → V) (x : X) :
    F.orderSize (m + 1) f x = ‖f x‖ₑ + F.forms.orderSize m (F.gradient f) x := rfl

theorem enorm_le_orderSize (F : MetricBundle T V) (m : ℕ) (f : X → V) (x : X) :
    ‖f x‖ₑ ≤ F.orderSize m f x := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact le_self_add

/-- The size grows with the order. -/
theorem orderSize_le_orderSize {m m' : ℕ} (h : m ≤ m') :
    F.orderSize m f x ≤ F.orderSize m' f x := by
  induction m generalizing m' V with
  | zero => exact F.enorm_le_orderSize m' f x
  | succ m ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt h)
    exact add_le_add_right (ih (Nat.le_of_succ_le_succ h)) _

/-- The size vanishes outside the support of the section. -/
theorem orderSize_eq_zero_of_notMem_tsupport (m : ℕ) (hx : x ∉ tsupport f) :
    F.orderSize m f x = 0 := by
  induction m generalizing V with
  | zero => rw [orderSize_zero, image_eq_zero_of_notMem_tsupport hx, enorm_zero]
  | succ m ih =>
    rw [orderSize_succ, image_eq_zero_of_notMem_tsupport hx, enorm_zero, zero_add]
    refine ih fun h => hx (closure_minimal (fun y hy => ?_) (isClosed_tsupport f) h)
    by_contra hy'
    exact hy (gradient_eq_zero_of_notMem_tsupport hy')

variable [I.Boundaryless]

/-- **The size of a smooth section** is that on the manifold over the orbifold. -/
theorem IsSmooth.orderSize_proj (hf : F.IsSmooth f) (m : ℕ) (y : Cover I X) :
    F.orderSize m f (proj y) = F.cover.orderSize m (f ∘ proj) y := by
  induction m generalizing V with
  | zero => rfl
  | succ m ih =>
    have h : F.forms.IsSmooth (F.gradient f) := by
      rw [IsSmooth, hf.gradient_comp_proj]
      exact InstantonKnot.MetricBundle.isSmooth_gradient hf
    rw [orderSize_succ, ih h, hf.gradient_comp_proj]
    rfl

theorem IsSmooth.orderSize_eq (hf : F.IsSmooth f) (m : ℕ) (x : X) :
    F.orderSize m f x = F.cover.orderSize m (f ∘ proj) (lift x) := by
  rw [← hf.orderSize_proj, proj_lift]

end FurtherProofs.Orbifold.MetricBundle
