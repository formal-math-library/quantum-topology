/-
Connections which are near each other on a set, up to gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Defect
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Slab

/-!
# Connections near each other on a set

On a set a transform of one connection may be near another one, where the gauge transformation need
not extend to the manifold.  The distance may depend on the point.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsNearOn F S A B φ`: on `S` a transform of `A` is
  within `φ` of `B`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsNearOn.symm`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.IsNearOn.trans`: the distances add up.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsNearOn.comp`: identifications.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsNearOn.exists_slice`: slices of a cylinder.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsNearOn.isQuiet`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.IsQuiet.isNearOn`: closeness in Lebesgue norms.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A B C : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {S S' : Set M} {φ ψ : M → ℝ}

variable (F) in
/-- On the set `S` a transform of the connection `A` is within `φ` of `B`. -/
def IsNearOn (S : Set M) (A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (φ : M → ℝ) : Prop :=
  ∃ u : M → ℍ[ℝ], ∀ x ∈ S, (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ ‖F.gaugeTransform u A x - B x‖ ≤ φ x

/-- Connections near zero have bounded transforms. -/
theorem isNearOn_zero {K : ℝ} : (F.IsNearOn S A 0 fun _ => K) ↔ F.IsBoundedOn S A K := by
  simp [IsNearOn, IsBoundedOn]

namespace IsNearOn

/-- Smaller sets and larger bounds. -/
theorem mono (h : F.IsNearOn S A B φ) (hS : S' ⊆ S) (hφ : ∀ x ∈ S', φ x ≤ ψ x) :
    F.IsNearOn S' A B ψ :=
  h.imp fun _ hu x hx => (hu x (hS hx)).imp_right fun h => h.trans (hφ x hx)

/-- Connections near a third one are near each other. -/
theorem of_common (h : F.IsNearOn S A C φ) (h' : F.IsNearOn S B C ψ) :
    F.IsNearOn S A B fun x => φ x + ψ x := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  refine ⟨fun x => u x * (v x)⁻¹, fun x hx => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hu x hx
  obtain ⟨⟨h4, h5⟩, h6⟩ := hv x hx
  have h7 : ‖u x * (v x)⁻¹‖ = 1 := by simp [h2, h5]
  refine ⟨⟨isSmoothAt_mul h1 (isSmoothAt_inv h4 (norm_ne_zero_iff.1 (h5.trans_ne one_ne_zero))),
    h7⟩, (norm_gaugeTransform_sub (f := fun x => u x * (v x)⁻¹) h7).trans_le ?_⟩
  rw [norm_defect_mul_inv h1 h2 h4 h5, ← sub_sub_sub_cancel_right _ _ (C x)]
  exact (norm_sub_le _ _).trans (add_le_add h3 h6)

theorem symm (h : F.IsNearOn S A B φ) : F.IsNearOn S B A φ := by
  refine (of_common (φ := 0) ⟨1, fun x _ => ⟨⟨isSmooth_one.isSmoothAt x, norm_one⟩, ?_⟩⟩ h).mono
    subset_rfl fun x _ => (zero_add _).le
  simp [gaugeTransform_one]

theorem trans (h : F.IsNearOn S A B φ) (h' : F.IsNearOn S B C ψ) :
    F.IsNearOn S A C fun x => φ x + ψ x := h.of_common h'.symm

/-- **Identifications** preserve distances. -/
theorem comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
    [ChartedSpace H' L] [IsManifold J ∞ L] {T' : MetricFrame J L n} {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph L M} (h : F.IsNearOn S A B φ)
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) {S' : Set L}
    {A' B' : L → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hS : ∀ x ∈ S', x ∈ j.source ∧ j x ∈ S ∧ A' x = A (j x) ∧ B' x = B (j x)) :
    F'.IsNearOn S' A' B' (φ ∘ j) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u ∘ j, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hS x hx
  obtain ⟨⟨h5, h6⟩, h7⟩ := hu _ h2
  have h8 : F'.gaugeTransform (u ∘ j) A' x = F.gaugeTransform u A (j x) := PiLp.ext fun i => by
    rw [gaugeTransform_apply, gaugeTransform_apply, h3, hj.deriv_comp h1 h5.isDiffAt]
    rfl
  refine ⟨⟨(hj.isSmoothAt_comp_iff h1).2 h5, h6⟩, ?_⟩
  rw [h8, h4]
  exact h7

/-- **Slices of a cylinder.** -/
theorem exists_slice {A B : ℝ × M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} {S : Set (ℝ × M)}
    {φ : ℝ × M → ℝ} (h : F.cylinder.IsNearOn S A B φ) {t : ℝ} (ht : ∀ y, (t, y) ∈ S) :
    ∃ g ∈ F.gaugeGroup, ∀ y,
      ‖F.gaugeTransform g (timeSlice A t) y - timeSlice B t y‖ ≤ φ (t, y) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun y => u (t, y), ⟨MetricBundle.isSmooth_iff.2 fun y => ContMDiffAt.comp
    (f := fun y => (t, y)) y (hu _ (ht y)).1.1 (contMDiffAt_const.prodMk contMDiffAt_id),
      fun y => (hu _ (ht y)).1.2⟩, fun y => ?_⟩
  refine le_trans (le_of_eq (congrArg norm (PiLp.ext fun i => ?_)))
    ((norm_tailForm_le (F.cylinder.gaugeTransform u A (t, y) - B (t, y))).trans (hu _ (ht y)).2)
  exact congrArg (fun d => (u (t, y))⁻¹ * A (t, y) i.succ * u (t, y) + (u (t, y))⁻¹ * d -
    B (t, y) i.succ) (MetricBundle.cylinder_deriv_succ (hu _ (ht y)).1.1.isDiffAt i).symm

end IsNearOn

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B : M → FormSpace} {δ : ℝ≥0}

/-- Connections whose distance is small are close in Lebesgue norms. -/
theorem IsNearOn.isQuiet (h : F.IsNearOn S A B φ) (hS : MeasurableSet S) (hφ : ∀ x ∈ S, φ x ≤ δ)
    (hφ' : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm φ p (T.volume.restrict S) ≤ δ) :
    F.IsQuiet {B} A S δ := by
  obtain ⟨u, hu⟩ := h
  exact ⟨B, rfl, u, fun x hx => ⟨(hu x hx).1.1, (hu x hx).1.2, (hu x hx).2.trans (hφ x hx)⟩,
    fun p hp => (eLpNorm_mono_ae_real ((ae_restrict_mem hS).mono fun x hx => (hu x hx).2)).trans
      (hφ' p hp)⟩

theorem IsQuiet.isNearOn (h : F.IsQuiet {B} A S δ) : F.IsNearOn S A B fun _ => δ := by
  obtain ⟨_, rfl, u, hu, -⟩ := h
  exact ⟨u, fun x hx => ⟨⟨(hu x hx).1, (hu x hx).2.1⟩, (hu x hx).2.2⟩⟩

end FurtherProofs.InstantonKnot.QuaternionBundle
