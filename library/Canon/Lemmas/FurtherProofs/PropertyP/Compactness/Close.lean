/-
Connections which are close to each other in `L²` and in `L⁴`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class

/-!
# Close connections

Two connections are close if their difference is bounded, small in `L²` and in `L⁴`, and small at
all points off a given set.  Gauge transformations preserve the distance.

## Main definition

* `FurtherProofs.PropertyP.IsClose e K A B ε`: the difference is bounded, and at most `ε`.

## Main results

* `FurtherProofs.PropertyP.IsClose.trans`: the triangle inequality.
* `FurtherProofs.PropertyP.IsClose.gaugeTransform`: gauge transformations preserve the distance.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {A B C : Fin 4 → M → ℍ[ℝ]} {K L : Set M} {ε δ : ℝ≥0∞}

/-- The difference of the forms is bounded, and at most `ε` in `L²`, in `L⁴` and at all points
off `K`. -/
structure IsClose (e : Fin 4 → (x : M) → TangentSpace I x) (K : Set M) (A B : Fin 4 → M → ℍ[ℝ])
    (ε : ℝ≥0∞) : Prop where
  exists_norm_le : ∃ C : ℝ, ∀ x, ‖toForm (A - B) x‖ ≤ C
  eLpNorm_le : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (toForm (A - B)) p (frameVolume e) ≤ ε
  enorm_le : ∀ x ∉ K, ‖toForm (A - B) x‖ₑ ≤ ε

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The difference of connections is continuous. -/
theorem IsConnection.continuous_toForm_sub (hA : IsConnection I q A) (hB : IsConnection I q B) :
    Continuous (toForm (A - B)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (hA i).1.continuous.sub (hB i).1.continuous)

namespace IsClose

theorem refl (K : Set M) (A : Fin 4 → M → ℍ[ℝ]) (ε : ℝ≥0∞) : IsClose e K A A ε := by
  have h : toForm (A - A) = 0 := by rw [toForm_sub, sub_self]
  exact ⟨⟨0, fun x => by rw [h, Pi.zero_apply, norm_zero]⟩, fun p _ => by
    rw [h, eLpNorm_zero]
    exact zero_le, fun x _ => by
    rw [h, Pi.zero_apply, enorm_zero]
    exact zero_le⟩

theorem mono (h : IsClose e K A B ε) (hK : K ⊆ L) (hε : ε ≤ δ) : IsClose e L A B δ :=
  ⟨h.exists_norm_le, fun p hp => (h.eLpNorm_le p hp).trans hε, fun x hx =>
    (h.enorm_le x fun hx' => hx (hK hx')).trans hε⟩

theorem symm (h : IsClose e K A B ε) : IsClose e K B A ε :=
  ⟨h.exists_norm_le.imp fun _ hC x => (norm_toForm_sub_comm B A x).trans_le (hC x), fun p hp =>
    (eLpNorm_congr_norm_ae (ae_of_all _ (norm_toForm_sub_comm B A))).trans_le (h.eLpNorm_le p hp),
    fun x hx => (enorm_eq_iff_norm_eq.2 (norm_toForm_sub_comm B A x)).trans_le (h.enorm_le x hx)⟩

/-- **The triangle inequality.** -/
theorem trans (h : IsClose e K A B ε) (h' : IsClose e L B C δ) (hA : IsConnection I q A)
    (hB : IsConnection I q B) (hC : IsConnection I q C) : IsClose e (K ∪ L) A C (ε + δ) := by
  have h1 : toForm (A - C) = toForm (A - B) + toForm (B - C) := by
    simp only [toForm_sub, sub_add_sub_cancel]
  obtain ⟨a, ha⟩ := h.exists_norm_le
  obtain ⟨b, hb⟩ := h'.exists_norm_le
  refine ⟨⟨a + b, fun x => ?_⟩, fun p hp => ?_, fun x hx => ?_⟩
  · rw [h1]
    exact norm_add_le_of_le (ha x) (hb x)
  · rw [h1]
    refine (eLpNorm_add_le (hA.continuous_toForm_sub hB).aestronglyMeasurable
      (hB.continuous_toForm_sub hC).aestronglyMeasurable ?_).trans
        (add_le_add (h.eLpNorm_le p hp) (h'.eLpNorm_le p hp))
    rcases hp with rfl | rfl <;> norm_num
  · rw [h1]
    exact (enorm_add_le _ _).trans (add_le_add (h.enorm_le x fun hx' => hx (.inl hx'))
      (h'.enorm_le x fun hx' => hx (.inr hx')))

/-- **Gauge transformations preserve the distance.** -/
theorem gaugeTransform (h : IsClose e K A B ε) {u : M → ℍ[ℝ]} (hu : ∀ x, ‖u x‖ = 1) :
    IsClose e K (gaugeTransform e u A) (gaugeTransform e u B) ε :=
  ⟨h.exists_norm_le.imp fun _ hC x => (norm_toForm_gaugeTransform_sub hu x).trans_le (hC x),
    fun p hp => (eLpNorm_congr_norm_ae (ae_of_all _ (norm_toForm_gaugeTransform_sub hu))).trans_le
      (h.eLpNorm_le p hp), fun x hx =>
    (enorm_eq_iff_norm_eq.2 (norm_toForm_gaugeTransform_sub hu x)).trans_le (h.enorm_le x hx)⟩

theorem isNear (h : IsClose e K A B ε) (hε : ε ≠ ⊤) (hA : IsConnection I q A)
    (hB : IsConnection I q B) : IsNear e A B :=
  ⟨⟨(hA.continuous_toForm_sub hB).aestronglyMeasurable,
    (h.eLpNorm_le 2 (by simp)).trans_lt hε.lt_top⟩, h.exists_norm_le⟩

/-- Sequences whose successive distances decrease geometrically. -/
theorem of_succ {B : ℕ → Fin 4 → M → ℍ[ℝ]} (hB : ∀ i, IsConnection I q (B i))
    (h : ∀ i, IsClose e univ (B (i + 1)) (B i) (2⁻¹ ^ (i + 1))) (d i : ℕ) :
    IsClose e univ (B (i + d)) (B i) (2⁻¹ ^ i) := by
  induction d generalizing i with
  | zero => exact .refl _ _ _
  | succ d ih =>
    have h1 := ih (i + 1)
    rw [add_assoc, add_comm 1 d] at h1
    refine (h1.trans (h i) (hB _) (hB _) (hB _)).mono (subset_univ _) (le_of_eq ?_)
    rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

end IsClose

end FurtherProofs.PropertyP
