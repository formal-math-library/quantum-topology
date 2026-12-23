/-
Sections and one-forms which are smooth off a thin set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gradient

/-!
# Rough one-forms

The one-form of length one which compares the signs of critical connections is smooth only off the
singular set of the slice.  Its derivatives stay bounded there.  The same holds for the self-dual
two-forms over a cobordism.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsRough`: sections which are smooth off a set, with bounded
  derivatives.
* `FurtherProofs.Orbifold.MetricFrame.IsRoughForm`: one-forms with this property.
-/

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Off the set `S` the section `w` is smooth, and `C` bounds it and its covariant derivatives. -/
structure MetricBundle.IsRough (F : MetricBundle T V) (S : Set X) (C : ℝ≥0) (w : X → V) : Prop where
  isSmoothAt {y : Cover I X} : proj y ∉ S → F.cover.IsSmoothAt (w ∘ proj) y
  norm_le {x : X} : x ∉ S → ‖w x‖ ≤ C
  norm_deriv_le {y : Cover I X} (i : Fin n) :
    proj y ∉ S → ‖F.cover.deriv i (w ∘ proj) y‖ ≤ C

theorem MetricBundle.IsRough.norm_gradient_le {F : MetricBundle T V} {S : Set X} {C : ℝ≥0}
    {w : X → V} (hw : F.IsRough S C w) {x : X} (hx : x ∉ S) : ‖F.gradient w x‖ ≤ n * C := by
  have h1 (i : Fin n) : ‖F.gradient w x i‖ ^ 2 ≤ (C : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hw.norm_deriv_le i (by rwa [proj_lift])) 2
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨by positivity,
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => h1 i).trans ?_⟩
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  gcongr
  exact_mod_cast Nat.le_self_pow two_ne_zero n

/-- Off the set `S` the one-form `w` is smooth, and `C` bounds it and its covariant derivatives. -/
abbrev MetricFrame.IsRoughForm (T : MetricFrame I X 3) (S : Set X) (C : ℝ≥0)
    (w : X → PiLp 2 fun _ : Fin 3 => ℝ) : Prop :=
  (MetricBundle.trivial T ℝ).forms.IsRough S C w

end FurtherProofs.Orbifold
