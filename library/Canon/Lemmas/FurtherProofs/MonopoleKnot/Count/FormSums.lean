/-
Sums and multiples of self-dual forms with compact support.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.AddForm

/-!
# Sums of self-dual forms

The smooth self-dual forms with compact support are a vector space.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.IsForm.const_smul`: multiples.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsForm.add`: sums.
-/

open scoped ContDiff

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {η ζ : M → PairSpace}

theorem isForm_zero : S.IsForm 0 := ⟨MetricBundle.isSmooth_zero, .zero, fun _ => ⟨rfl, rfl⟩⟩

/-- **Multiples** of self-dual forms. -/
theorem IsForm.const_smul (h : S.IsForm η) (a : ℝ) : S.IsForm (a • η) where
  isSmooth := h.isSmooth.const_smul a
  hasCompactSupport := h.hasCompactSupport.smul_left (f := fun _ => a)
  eq_zero x := ⟨(congrArg (a * ·) (h.eq_zero x).1).trans (mul_zero a),
    (congrArg (a • ·) (h.eq_zero x).2).trans (smul_zero a)⟩

/-- **Sums** of self-dual forms. -/
theorem IsForm.add (h : S.IsForm η) (h' : S.IsForm ζ) : S.IsForm (η + ζ) where
  isSmooth := h.isSmooth.add h'.isSmooth
  hasCompactSupport := h.hasCompactSupport.add h'.hasCompactSupport
  eq_zero x := ⟨(congrArg₂ (· + ·) (h.eq_zero x).1 (h'.eq_zero x).1).trans (add_zero 0),
    (congrArg₂ (· + ·) (h.eq_zero x).2 (h'.eq_zero x).2).trans (add_zero 0)⟩

end FurtherProofs.MonopoleKnot.SpincBundle
