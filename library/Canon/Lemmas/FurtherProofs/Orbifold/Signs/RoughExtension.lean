/-
Rough sections which are given off a closed set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughForms

/-!
# Extensions of rough sections

A rough section is given by its values off a closed set.  Where it has length one there and is near
to a smooth section, it extends to a section of length one which is nowhere opposite to the smooth
one.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_isRough`: smooth sections are rough.
* `FurtherProofs.Orbifold.MetricBundle.IsRough.exists_extension`: extensions.
-/

open scoped Manifold ContDiff NNReal RealInnerProductSpace Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V} {S : Set X}
  {w u : X → V} {C C' : ℝ≥0}

namespace MetricBundle

/-- Roughness depends on the values off the set. -/
theorem IsRough.congr (hw : F.IsRough S C w) (hS : IsClosed S) (h : ∀ x ∉ S, u x = w x) :
    F.IsRough S C u := by
  have h1 {y : Cover I X} (hy : proj y ∉ S) : u ∘ proj =ᶠ[𝓝 y] w ∘ proj := by
    filter_upwards [continuous_proj.continuousAt.eventually (hS.isOpen_compl.mem_nhds hy)]
      with z hz using h _ hz
  refine ⟨fun hy => (hw.isSmoothAt hy).congr_of_eventuallyEq (h1 hy), fun hx =>
    (congrArg norm (h _ hx)).trans_le (hw.norm_le hx), fun i hy => ?_⟩
  exact (congrArg norm (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq (h1 hy) i)).trans_le
    (hw.norm_deriv_le i hy)

theorem IsRough.mono (hw : F.IsRough S C w) (h : C ≤ C') : F.IsRough S C' w :=
  ⟨hw.isSmoothAt, fun hx => (hw.norm_le hx).trans (NNReal.coe_le_coe.2 h), fun i hy =>
    (hw.norm_deriv_le i hy).trans (NNReal.coe_le_coe.2 h)⟩

variable [FiniteDimensional ℝ V]

theorem IsRough.neg (hw : F.IsRough S C w) : F.IsRough S C fun x => -w x :=
  ⟨fun hy => (ContMDiffAt.neg (hw.isSmoothAt hy)).congr_of_eventuallyEq
    (.of_forall fun _ => map_neg _ _), fun hx => (norm_neg _).trans_le (hw.norm_le hx),
    fun i hy => ((congrArg norm (InstantonKnot.MetricBundle.deriv_neg
      (hw.isSmoothAt hy).isDiffAt)).trans (norm_neg _)).trans_le (hw.norm_deriv_le i hy)⟩

variable [I.Boundaryless] [CompactSpace X]

/-- **Smooth sections** are rough. -/
theorem exists_isRough (hw : F.IsSmooth w) (S : Set X) : ∃ C, F.IsRough S C w := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuous_norm.continuousOn
  obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn
    (isSmooth_gradient hw).continuous_norm.continuousOn
  simp only [norm_norm] at hB hB'
  refine ⟨(max B B').toNNReal, fun {y} _ => InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hw y,
    fun {x} _ => (hB x (mem_univ x)).trans ((le_max_left _ _).trans (Real.le_coe_toNNReal _)),
    fun {y} i _ => ?_⟩
  rw [(hw.isDiffAt (proj y)).deriv_proj]
  exact (PiLp.norm_apply_le (F.gradient w (proj y)) i).trans
    ((hB' _ (mem_univ _)).trans ((le_max_right _ _).trans (Real.le_coe_toNNReal _)))

/-- A rough section of length one off the set `S` extends over `S`, and if it is near to a smooth
one, then so is the extension. -/
theorem IsRough.exists_extension (hu : F.IsRough S C u) (hS : IsClosed S)
    (hu1 : ∀ x ∉ S, ‖u x‖ = 1) (hw : F.IsSmooth w) (hw1 : ∀ x, ‖w x‖ = 1)
    (h : ∀ x ∉ S, 0 ≤ ⟪w x, u x⟫) : ∃ (v : X → V) (C : ℝ≥0), F.IsRough S C w ∧ F.IsRough S C v ∧
      (∀ x, ‖v x‖ = 1) ∧ (∀ x ∉ S, v x = u x) ∧ ∀ x, 1 ≤ ‖w x + v x‖ := by
  classical
  obtain ⟨C', hC'⟩ := exists_isRough hw S
  refine ⟨S.piecewise w u, max C C', hC'.mono (le_max_right _ _), (hu.congr hS fun x hx =>
    piecewise_eq_of_notMem _ _ _ hx).mono (le_max_left _ _), fun x => ?_, fun x hx =>
      piecewise_eq_of_notMem _ _ _ hx, fun x => ?_⟩
  all_goals by_cases hx : x ∈ S
  · rw [piecewise_eq_of_mem _ _ _ hx, hw1]
  · rw [piecewise_eq_of_notMem _ _ _ hx, hu1 x hx]
  · rw [piecewise_eq_of_mem _ _ _ hx, ← two_smul ℝ, norm_smul, hw1]
    norm_num
  · rw [piecewise_eq_of_notMem _ _ _ hx]
    have h1 := norm_add_sq_real (w x) (u x)
    rw [hw1, hu1 x hx] at h1
    nlinarith [h x hx, norm_nonneg (w x + u x)]

end MetricBundle

end FurtherProofs.Orbifold
