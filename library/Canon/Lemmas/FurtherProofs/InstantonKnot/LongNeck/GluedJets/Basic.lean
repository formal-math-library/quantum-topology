/-
First lemmas: glued sections of class `L²_1`.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Rellich
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Halves

/-!
# Glued sections of class `L²_1`: first lemmas
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (neckLeft)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {n : ℕ} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u : L → V} {v : R → V}

namespace LongNeck

section Section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M n} {r : ℝ} (X : LongNeck T' s T'' s' T r) {x : L}

/-- Points of the left half, seen on the manifold. -/
theorem left_symm_left (hx : s x < 2 * r) : X.left.symm (X.left x) = x :=
  X.left.left_inv (by rwa [X.isNeckHalf_left.source_eq])

/-- The time of points of the left half, seen on the right half. -/
theorem time_right_symm_left (h0 : 0 < s x) (hx : s x < 2 * r) :
    s' (X.right.symm (X.left x)) = 2 * r - s x := by
  have h1 : X.time (X.left x) = s x - r := X.isNeckHalf_left.apply_eq x hx
  have h2 : X.left x ∈ X.right.target := by
    rw [X.isNeckHalf_right.target_eq]
    show -X.time (X.left x) < r
    exact neg_lt_iff_pos_add.2 (h0.trans_le (sub_le_iff_le_add'.1 h1.ge))
  have h3 := X.right.map_target h2
  rw [X.isNeckHalf_right.source_eq] at h3
  have h4 : -X.time (X.right (X.right.symm (X.left x))) = s' (X.right.symm (X.left x)) - r :=
    X.isNeckHalf_right.apply_eq _ h3
  rw [X.right.right_inv h2, h1] at h4
  linarith

end Section

end LongNeck

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [FiniteDimensional ℝ V] {F' : MetricBundle T' V} {F'' : MetricBundle T'' V} {J : F'.jets}

/-- Bounded linear maps on sections of class `L²_1` tend to zero if they do on sections with compact
support. -/
theorem tendsto_norm_of_compact {ι : Type*} {l : Filter ι} {X : ι → Type*}
    [∀ i, SeminormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] {A : ∀ i, F'.jets →L[ℝ] X i}
    {C : ℝ} (hC : ∀ᶠ i in l, ∀ J, ‖A i J‖ ≤ C * ‖J‖)
    (h : ∀ (J : F'.jets) w, HasCompactSupport w → F'.IsJet J.1 w → ∀ᶠ i in l, A i J = 0)
    (J : F'.jets) : Tendsto (fun i => ‖A i J‖) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (norm_nonneg _),
    fun ε hε => ?_⟩
  obtain ⟨K, ⟨w, hw, hK⟩, hJK⟩ := Metric.mem_closure_iff.1 (F'.dense_isJet J) (ε / (|C| + 1))
    (by positivity)
  filter_upwards [hC, h K w hw hK] with i h2 h3
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hJK
  have h4 := h2 (J - K)
  rw [map_sub, h3, sub_zero] at h4
  nlinarith [norm_nonneg (J - K), le_abs_self C]

end FurtherProofs.InstantonKnot
