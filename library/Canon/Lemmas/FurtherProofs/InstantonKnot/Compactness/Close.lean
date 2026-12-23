/-
Sections which are close to each other in `L²`, in `L⁴` and far out.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume

/-!
# Close connections

Two connections are close if their difference is bounded, small in `L²` and in `L⁴`, and small at
all points off a given set.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.IsClose`: the difference is bounded, and at most `ε`.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsClose.trans`: the triangle inequality.
* `FurtherProofs.InstantonKnot.MetricFrame.IsClose.of_norm_eq`: isometries preserve the distance.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] {W : Type*} [NormedAddCommGroup W]
  {A B C : M → V} {K L : Set M} {ε δ : ℝ≥0∞}

variable (T) in
/-- The difference of the sections is bounded, and at most `ε` in `L²`, in `L⁴` and at all points
off `K`. -/
structure IsClose (K : Set M) (A B : M → V) (ε : ℝ≥0∞) : Prop where
  exists_norm_le : ∃ C : ℝ, ∀ x, ‖A x - B x‖ ≤ C
  eLpNorm_le : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (fun x => A x - B x) p T.volume ≤ ε
  enorm_le : ∀ x ∉ K, ‖A x - B x‖ₑ ≤ ε

namespace IsClose

/-- Every section is close to itself. -/
theorem refl (K : Set M) (A : M → V) (ε : ℝ≥0∞) : T.IsClose K A A ε :=
  ⟨⟨0, by simp⟩, by simp, by simp⟩

/-- Enlarging the set and the bound. -/
theorem mono (h : T.IsClose K A B ε) (hK : K ⊆ L) (hε : ε ≤ δ) : T.IsClose L A B δ :=
  ⟨h.exists_norm_le, fun p hp => (h.eLpNorm_le p hp).trans hε, fun x hx =>
    (h.enorm_le x fun hx' => hx (hK hx')).trans hε⟩

/-- The distance only depends on the norms of the difference. -/
theorem of_norm_eq (h : T.IsClose K A B ε) {A' B' : M → W}
    (h' : ∀ x, ‖A' x - B' x‖ = ‖A x - B x‖) : T.IsClose K A' B' ε :=
  ⟨h.exists_norm_le.imp fun _ hC x => (h' x).trans_le (hC x), fun p hp =>
    (eLpNorm_congr_norm_ae (ae_of_all _ h')).trans_le (h.eLpNorm_le p hp),
    fun x hx => (enorm_eq_iff_norm_eq.2 (h' x)).trans_le (h.enorm_le x hx)⟩

/-- The distance is symmetric. -/
theorem symm (h : T.IsClose K A B ε) : T.IsClose K B A ε := h.of_norm_eq fun _ => norm_sub_rev _ _

/-- **The triangle inequality.** -/
theorem trans (h : T.IsClose K A B ε) (h' : T.IsClose L B C δ)
    (hAB : AEStronglyMeasurable (fun x => A x - B x) T.volume)
    (hBC : AEStronglyMeasurable (fun x => B x - C x) T.volume) :
    T.IsClose (K ∪ L) A C (ε + δ) := by
  have h1 (x : M) : A x - C x = (A x - B x) + (B x - C x) := (sub_add_sub_cancel _ _ _).symm
  obtain ⟨a, ha⟩ := h.exists_norm_le
  obtain ⟨b, hb⟩ := h'.exists_norm_le
  refine ⟨⟨a + b, fun x => ?_⟩, fun p hp => ?_, fun x hx => ?_⟩
  · rw [h1]
    exact norm_add_le_of_le (ha x) (hb x)
  · simp only [h1]
    refine (eLpNorm_add_le hAB hBC ?_).trans (add_le_add (h.eLpNorm_le p hp) (h'.eLpNorm_le p hp))
    rcases hp with rfl | rfl <;> norm_num
  · rw [h1]
    exact (enorm_add_le _ _).trans (add_le_add (h.enorm_le x fun hx' => hx (.inl hx'))
      (h'.enorm_le x fun hx' => hx (.inr hx')))

/-- Sequences whose successive distances decrease geometrically. -/
theorem of_succ {B : ℕ → M → V}
    (hB : ∀ i j, AEStronglyMeasurable (fun x => B i x - B j x) T.volume)
    (h : ∀ i, T.IsClose univ (B (i + 1)) (B i) (2⁻¹ ^ (i + 1))) (d i : ℕ) :
    T.IsClose univ (B (i + d)) (B i) (2⁻¹ ^ i) := by
  induction d generalizing i with
  | zero => exact .refl _ _ _
  | succ d ih =>
    have h1 := ih (i + 1)
    rw [add_assoc, add_comm 1 d] at h1
    refine (h1.trans (h i) (hB _ _) (hB _ _)).mono (subset_univ _) (le_of_eq ?_)
    rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

end IsClose

end FurtherProofs.InstantonKnot.MetricFrame
