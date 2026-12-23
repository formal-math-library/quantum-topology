/-
Bounded operators which commute with cut-offs on the ends of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Cutoff

/-!
# Operators which commute with cut-offs far out

Let `τ` be a function on an orbifold.  The bounded operators of order zero which occur on orbifolds
with ends commute with the functions of `τ` which vanish below some level.

## Main definition

* `FurtherProofs.Orbifold.IsLayered τ B`: the operator `B` commutes with such functions.

## Main result

* `FurtherProofs.Orbifold.isLayered_fieldMulL`: multiplication by a field.
-/

open scoped ENNReal RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  {T : MetricFrame I X n} {τ : X → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {B B' : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}

/-- The bounded operator commutes with the functions of `τ` which vanish below some level. -/
def IsLayered (τ : X → ℝ) (B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) : Prop :=
  ∃ R : ℝ, ∀ (ψ : ℝ → ℝ) (hψ : T.IsBoundedCutoff fun x => ψ (τ x)), (∀ t ≤ R, ψ t = 0) →
    ∀ f : Lp V 2 T.volume, B (lpSmul V hψ f) = lpSmul W hψ (B f)

/-- Multiplication by a field commutes with functions. -/
theorem isLayered_fieldMulL {A : X → V →L[ℝ] W} (hA : MemLp A ∞ T.volume) (τ : X → ℝ) :
    IsLayered τ (fieldMulL T.volume A hA) := ⟨0, fun ψ hψ _ f => by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldMulL hA (lpSmul V hψ f), coeFn_lpSmul hψ f, coeFn_fieldMulL hA f,
    coeFn_lpSmul hψ (fieldMulL T.volume A hA f)] with x h1 h2 h3 h4
  rw [h1, h2, h4, h3, map_smul]⟩

namespace IsLayered

theorem add (hB : IsLayered τ B) (hB' : IsLayered τ B') : IsLayered τ (B + B') := by
  obtain ⟨R, hR⟩ := hB
  obtain ⟨R', hR'⟩ := hB'
  refine ⟨max R R', fun ψ hψ h0 f => ?_⟩
  rw [_root_.add_apply, _root_.add_apply, hR ψ hψ fun t ht => h0 t (ht.trans (le_max_left _ _)),
    hR' ψ hψ fun t ht => h0 t (ht.trans (le_max_right _ _)), map_add]

theorem neg (hB : IsLayered τ B) : IsLayered τ (-B) := by
  obtain ⟨R, hR⟩ := hB
  exact ⟨R, fun ψ hψ h0 f => by
    rw [_root_.neg_apply, _root_.neg_apply, hR ψ hψ h0, map_neg]⟩

/-- The adjoint commutes far out with functions of `τ`. -/
theorem adjoint [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (hB : IsLayered τ B) :
    IsLayered τ (ContinuousLinearMap.adjoint B) := by
  obtain ⟨R, hR⟩ := hB
  exact ⟨R, fun ψ hψ h0 f => ext_inner_right ℝ fun g => by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_lpSmul, inner_lpSmul,
      ContinuousLinearMap.adjoint_inner_left, hR ψ hψ h0]⟩

end IsLayered

end FurtherProofs.Orbifold
